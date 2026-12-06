//! `-V emit-cnt=<path>`: export the parts of a crate's VIR that the allocation and deallocation
//! counts depend on, in the fixed exchange format `verus-cnt-exchange` (version 1.0).
//!
//! The format is read by an external, specialized inference backend that suggests `allocates` /
//! `deallocates` bounds. The backend is not trusted: whatever it suggests goes back into the
//! source and is checked by Verus as usual. So the export may lose information (an expression it
//! cannot represent becomes an `opaque` term), but it must be deterministic: the same crate
//! always gives the same output.
//!
//! What is exported, for the exec functions and closures of the crate:
//! - per function: its counter bounds as a row (`closed` bounds per label, plus the
//!   `call_allocations(f, args)` / `call_deallocations(f, args)` terms of a bound split off as
//!   coefficients of argument-indexed row variables, or the whole bound as `residual` when it
//!   cannot be split);
//! - per function body: a tree with only the control structure (sequence, branches, loops),
//!   the exec calls, the deallocation charges of implicit drops (`ChargeDeallocations`) and
//!   the closures created. Values, spec and proof code are left out.
//!
//! Exporting does not change what is verified.

use crate::ast::{
    ArithOp, BinaryOp, BuiltinSpecFun, CallTarget, CallTargetKind, Constant, Dt, Expr, ExprX, Fun,
    Function, FunctionKind, GenericBoundX, GenericBounds, Ident, Idents, InequalityOp, IntRange,
    Krate, LogicalOp, Mode, OverflowBehavior, Primitive, TraitId, Typ, TypDecoration, TypX, Typs,
    UnaryOp, UnaryOpr, UnwindSpec, VarIdent,
};
use crate::ast_util::{
    fun_as_friendly_rust_name, path_as_friendly_rust_name, typ_to_diagnostic_str,
};
use crate::visitor::VisitorControlFlow;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub const FORMAT: &str = "verus-cnt-exchange";
pub const VERSION: &str = "2.7";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Exchange {
    pub format: String,
    pub version: String,
    pub producer: Producer,
    #[serde(rename = "crate")]
    pub crate_name: String,
    pub labels: Vec<Label>,
    pub functions: Vec<FunctionRec>,
    /// Functions of other crates (vstd, std specs, ..) that the exported bodies call, with
    /// their bounds only (`body` is always None)
    pub external_functions: Vec<FunctionRec>,
    pub closures: Vec<ClosureRec>,
    pub drop_types: Vec<DropType>,
    /// The definitions of the spec functions that terms apply (`app`), where they have a body
    /// that does not call itself (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spec_functions: Vec<SpecFunRec>,
    /// The definitions whose terms mention the function's type parameters (format 2.2): a
    /// consumer replaces `typ_params` by an application's type arguments in the type arguments
    /// of the body's applications before it uses the body
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub generic_spec_functions: Vec<GenericSpecFunRec>,
    /// Comparisons that broadcast axioms (without `requires`) state for all arguments, about an
    /// application of a spec function that the terms apply (format 2.6):
    /// `spec_vec_capacity(v) >= v@.len()` for every `v`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lin_axioms: Vec<LinAxiomRec>,
}

/// A broadcast axiom `forall typ_params, params. fact`, where `fact` is a comparison and
/// `trigger` an application in it of `params` (each once), with the axiom's type parameters as
/// its type arguments: a consumer instantiates it at an application that matches `trigger`
/// (format 2.6)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinAxiomRec {
    pub id: String,
    pub typ_params: Vec<String>,
    pub params: Vec<String>,
    pub trigger: Term,
    pub fact: Term,
}

/// A generic spec function's definition: `fun<typ_params>(params) = body` (format 2.2)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenericSpecFunRec {
    pub id: String,
    pub typ_params: Vec<String>,
    pub params: Vec<String>,
    pub body: Term,
}

/// A spec function's definition: `fun(params) = body`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecFunRec {
    pub id: String,
    pub params: Vec<String>,
    pub body: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Producer {
    pub tool: String,
    pub flags: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Label {
    pub name: String,
    /// "Nat" or "MaxPlus"
    pub algebra: String,
    /// "additive" or "max"
    pub kind: String,
    /// "allowed" or "forbidden"
    pub lower: String,
    /// "global"; "local" is reserved for the per-parameter labels of call grades
    pub scope: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionRec {
    pub id: String,
    /// rustc's definition path (`<I as core::iter::IntoIterator>::into_iter`), which does not
    /// change when impls are added or moved, unlike the `impl&%n` in `id`; absent when unknown
    /// or when two functions of the export have the same one
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rust_path: Option<String>,
    /// "static", "trait_method_decl", "trait_method_impl" or "foreign_trait_method_impl"
    pub kind: String,
    /// For a trait method impl: the id of the trait method it implements (whose record holds the
    /// trait's own bounds)
    pub trait_method: Option<String>,
    pub mode: String,
    pub attrs: Attrs,
    pub params: Vec<ParamRec>,
    /// The type parameters' names (format 1.1): a call's `typ_args` are given for them
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_params: Vec<String>,
    pub row: Row,
    pub may: May,
    /// The function is checked to terminate (no `exec_allows_no_decreases_clause`, and no
    /// `assume_termination` on it or on a loop in it), so a lower bound holds on every
    /// terminating run that returns normally
    pub terminates: bool,
    /// (format 2.7) The function can be called: each parameter's type is shown to have a value,
    /// and no type parameter has a bound (so that a type argument exists). False where not
    /// shown. (`verus-cnt` refutes a bound only of a function that some run returns from.)
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub inputs_exist: bool,
    /// (format 2.7) Every call whose inputs satisfy the `requires` (and whose return type has
    /// a value) has a run that returns normally, in Verus's model of the functions it calls
    /// (`compute_returns` in vir/src/cnt_export.rs). False where not shown.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub returns: bool,
    pub unwind: Unwind,
    /// The `requires` clauses, over the parameters' entry values (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<Term>,
    /// (format 2.7) The `ensures` conjuncts that mention the return value `ret`, over the
    /// parameters' entry values and `ret` (none that mentions a `&mut` parameter, a counter or
    /// an opaque term): they hold when the function returns normally
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<Term>,
    /// (format 2.7) The name of the return value in `ensures`
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ret: Option<String>,
    /// Bounds that the `requires` give the calls of a function for every argument (format 2.1):
    /// a bound specification `T: Tr with { fn m(..) allocates e; }` is the requires
    /// `forall|self_, ..| call_allocations(<T>::m, (self_, ..)) <= e`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub method_bounds: Vec<MethodBound>,
    pub site: Site,
    /// None: no body to look into (trait method without a default, external, the allocator
    /// runtime's code, `encapsulates`)
    pub body: Option<Body>,
}

/// `forall|params| call_<label>(<fun::<typ_args>>, (params,)) <= hi` (format 2.1)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MethodBound {
    pub fun: String,
    pub typ_args: Vec<String>,
    pub label: String,
    /// The quantified variables, which are the call's arguments in order
    pub params: Vec<String>,
    /// Over `params` and the function's parameters' entry values
    pub hi: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attrs {
    pub fip: bool,
    pub fip_strict: bool,
    pub allocator_runtime: bool,
    pub encapsulates_alloc: bool,
    pub alloc_checked_crate: bool,
    pub alloc_unmodeled_bounds: bool,
    pub trusted_only: bool,
    pub external_body: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamRec {
    pub name: String,
    pub index: usize,
    pub mode: String,
    /// For reading only; the backend must not draw conclusions from it
    pub typ: String,
    /// A function value: called through `exec_nonstatic_call` in the body, or of a function type
    pub callable: bool,
    /// How often the function calls this parameter (always None until the canonical grade
    /// builtins exist)
    pub grade: Option<Interval>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Interval {
    pub lo: Term,
    /// None: no upper bound
    pub hi: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Row {
    /// The intervals of the additive labels, by label (format 2.0). `alloc` and `dealloc` are
    /// always present (no upper bound: `hi` absent); another label is present only where the
    /// function bounds it, and an absent one is `[0, ∞]`
    pub closed: std::collections::BTreeMap<String, Interval>,
    /// `hi` is "const" for `#[verifier::fip(strict)]` (constant stack, checked on the compiled
    /// program) and None otherwise
    pub stack: StackBound,
    pub open_additive: Vec<OpenTerm>,
    pub open_max: Vec<OpenTerm>,
    /// Bounds that were not split into a closed part and row variables, as written
    pub residual: Vec<Residual>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackBound {
    pub hi: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenTerm {
    pub label: String,
    pub var: RowVar,
    pub coeff: Interval,
}

/// An argument-indexed row variable: the counter of a call of the function parameter `param` on
/// the arguments `args` (`call_allocations(param, args)` for the label `alloc`)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RowVar {
    /// The function-typed parameter or local; or (format 2.6) `fn:` and a function's id, for the
    /// counts of calling that function by name (`call_allocations(T::max, (a, b))`)
    pub param: String,
    pub args: Vec<Term>,
    /// (format 2.6) For `fn:`: the function's type arguments, printed
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Residual {
    pub label: String,
    pub hi: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct May {
    pub alloc: Option<Term>,
    pub dealloc: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unwind {
    /// "may", "no_unwind" or "no_unwind_when"
    pub kind: String,
    pub cond: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Site {
    pub file: String,
    pub line: u64,
    pub col: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Body {
    Seq(Vec<Body>),
    If { cond: Term, then: Box<Body>, els: Option<Box<Body>> },
    Match { arms: Vec<Arm> },
    Loop(Box<LoopRec>),
    Call(Box<CallRec>),
    Charge { label: String, amount: Option<Term>, origin: String },
    Closure(String),
    Return,
    Break(Option<String>),
    Continue(Option<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    pub guard: Term,
    pub body: Body,
    /// (format 2.5) A condition that holds exactly when this arm runs (its pattern and guard
    /// match, and those of the arms before it do not). Given where the arms leave a drop flag
    /// with different values, so that the flag's value after the `match` can be stated
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub taken: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoopRec {
    /// "for", "while" or "loop"
    pub source: String,
    pub label: String,
    pub decreases: bool,
    pub iters: Option<Interval>,
    /// Some loop invariant mentions `allocated()` or `deallocated()`
    pub inv_mentions_counter: bool,
    /// Bounds on a counter (`allocated()`, `deallocated()`: the count since the function's entry)
    /// wherever the loop exits, from its `invariant` and `ensures` clauses, which Verus checks
    /// at every exit (format 2.4)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exit_bounds: Vec<ExitBound>,
    pub body: Body,
}

/// `lo <= counter <= hi` where a loop exits (format 2.4)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExitBound {
    /// "alloc" or "dealloc"
    pub label: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lo: Option<Term>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hi: Option<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallRec {
    pub callee: Callee,
    pub args: Vec<Arg>,
    /// The type arguments of the callee's type parameters, printed (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
    /// For a trait method call that resolves to an impl: the type arguments of the impl's
    /// function (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resolved_typ_args: Vec<String>,
    /// Bounds of spec applications in the callee's bounds and `requires` whose type arguments
    /// mention its type parameters, at this call's type arguments (format 1.1)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub app_bounds: Vec<AppBound>,
    /// Bounds on this call's count that vstd's axioms give for its type arguments (format 2.1),
    /// such as `T: FbipClone` making `call_allocations(<T as Clone>::clone, (a,)) == 0`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub call_bounds: Vec<MethodBound>,
    /// For a call of a local function value (`callee` is `local`): the closure (`closures`'
    /// `id`) that the local always holds, where it is an immutable local initialized by that
    /// closure expression (format 2.3)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub closure: Option<String>,
    /// (format 2.5) For each argument (where any is one): the closure expression that it is,
    /// or that the local it reads always holds (`local_closures`), by its id; or the function
    /// item that it is, as `fn:` and the function's id
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arg_closures: Vec<Option<String>>,
    /// (format 2.7) Values of spec applications to arguments, known from how the arguments are
    /// built: `fmt_allocates(a)` of the `Arguments` that `format_args!` builds (as Verus assumes
    /// it at `Arguments::new`, from the template and the arguments' `fmt`)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub arg_apps: Vec<ArgApp>,
    /// (format 2.7) The call's return value, as a term: where the caller binds it to an
    /// immutable local (outside loops and closures) and the next mention of the local mutably
    /// borrows it (`let mut v = Vec::new(); v.push(1)`), the borrow's argument is this term too
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<Term>,
    pub site: Site,
    /// The callee is the allocator runtime's code or `encapsulates` an allocator: each call is
    /// a source of the counted events
    pub is_alloc_source: bool,
}

/// (format 2.7) `fun::<typ_args>(args[index]) == value` at a call: the value of a spec
/// function's application to an argument, over the caller's terms
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArgApp {
    pub index: usize,
    pub fun: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub typ_args: Vec<String>,
    pub value: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Callee {
    /// A function; `resolved` is the impl a trait method call is known to resolve to
    Fun { id: String, resolved: Option<String> },
    /// A call of a function value that is a parameter
    Param(String),
    /// A call of a function value that is a local variable
    Local(String),
    /// A call of a function value computed by an expression
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Arg {
    /// A function value (parameter or local) passed on as it is
    Graded(String),
    Term(Term),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureRec {
    /// `<enclosing function id>@<file>:<line>:<col>`
    pub id: String,
    pub params: Vec<ParamRec>,
    pub captures: Vec<Capture>,
    pub row: Row,
    pub site: Site,
    pub body: Body,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Capture {
    pub name: String,
    pub callable: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DropType {
    pub datatype: String,
    /// The types whose drops make up the drop glue (None: has a `Drop` impl, or not known)
    pub drop_glue: Option<Vec<String>>,
}

/// Spec-level integer and boolean terms. Only a linear fragment is spelled out; anything else
/// is `opaque` (an uninterpreted value of its free variables) or `app` (an uninterpreted
/// function applied to terms).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Term {
    Int(String),
    Bool(bool),
    Var(String),
    Add(Vec<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Ite(Box<Term>, Box<Term>, Box<Term>),
    Not(Box<Term>),
    And(Vec<Term>),
    Or(Vec<Term>),
    Implies(Box<Term>, Box<Term>),
    Eq(Box<Term>, Box<Term>),
    Le(Box<Term>, Box<Term>),
    Lt(Box<Term>, Box<Term>),
    /// What the call of a row variable counts for a label (`call_allocations(f, args)` for
    /// `alloc`)
    CallCount {
        label: String,
        row: RowVar,
    },
    /// The bound that the call of a row variable states for a label (`call_allocates(f, args)`
    /// for `alloc`)
    CallBound {
        label: String,
        row: RowVar,
    },
    /// A spec function applied to terms. `bound`: an interval that the value is known to lie in,
    /// from vstd's axioms on the types of the arguments (only for `drop_deallocations` for now;
    /// format 1.1)
    App {
        fun: String,
        args: Vec<Term>,
        /// The type arguments, printed (for reading, and so that `f::<A>()` and `f::<B>()` are
        /// different terms; format 1.1)
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        typ_args: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        bound: Option<ValueBound>,
    },
    Opaque {
        id: u64,
        free_vars: Vec<String>,
        site: Site,
    },
}

/// Integer bounds on a value (integers as strings, like `int`); None: no bound on that side
/// A bound on the applications of the spec function `fun` at the type arguments `typ_args`,
/// whatever their arguments (format 1.1)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AppBound {
    pub fun: String,
    pub typ_args: Vec<String>,
    pub bound: ValueBound,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValueBound {
    pub lo: Option<String>,
    pub hi: Option<String>,
}

fn zero() -> Term {
    Term::Int("0".to_string())
}

fn site_of(span: &crate::messages::Span) -> Site {
    // `as_string` is `<file>:<line>:<col>: <line>:<col> (#n)`
    let s: &str = &span.as_string;
    let head = s.split(": ").next().unwrap_or(s);
    let mut parts = head.rsplitn(3, ':');
    let col = parts.next().and_then(|c| c.trim().parse::<u64>().ok());
    let line = parts.next().and_then(|l| l.trim().parse::<u64>().ok());
    let file = parts.next();
    match (file, line, col) {
        (Some(file), Some(line), Some(col)) => Site { file: file.to_string(), line, col },
        _ => Site { file: s.to_string(), line: 0, col: 0 },
    }
}

fn mode_str(mode: Mode) -> String {
    match mode {
        Mode::Spec => "spec",
        Mode::Proof => "proof",
        Mode::Exec => "exec",
    }
    .to_string()
}

fn is_function_typ(typ: &Typ) -> bool {
    match &**typ {
        TypX::FnDef(..) | TypX::AnonymousClosure(..) => true,
        TypX::Dyn(path, _, _) => {
            let name = path_as_friendly_rust_name(path);
            name.ends_with("::Fn") || name.ends_with("::FnMut") || name.ends_with("::FnOnce")
        }
        TypX::Decorate(_, _, t) | TypX::Boxed(t) => is_function_typ(t),
        _ => false,
    }
}

fn is_nonstatic_call(fun: &Fun) -> bool {
    *fun.path == *crate::def::nonstatic_call_path(false)
}

/// The local variable a place is rooted at, if the place is that variable itself (seen through
/// `Ghost`/`Tracked` unwrapping)
fn place_var(place: &crate::ast::Place) -> Option<String> {
    use crate::ast::PlaceX;
    match &place.x {
        PlaceX::Local(x) => Some(x.0.to_string()),
        PlaceX::ModeUnwrap(p, _) | PlaceX::UserDefinedTypInvariantObligation(p, _) => place_var(p),
        // `&x` in spec code is a read of a temporary holding a read of `x`: in spec code a shared
        // reference is its referent (`typ` is only decorated with `Ref`)
        PlaceX::Temporary(e) => var_name(e),
        _ => None,
    }
}

/// The local variable a place is rooted at
fn place_root(place: &crate::ast::Place) -> Option<String> {
    use crate::ast::PlaceX;
    match &place.x {
        PlaceX::Local(x) => Some(x.0.to_string()),
        PlaceX::Field(_, p)
        | PlaceX::DerefMut(p)
        | PlaceX::ModeUnwrap(p, _)
        | PlaceX::Index(p, ..)
        | PlaceX::WithExpr(_, p)
        | PlaceX::UserDefinedTypInvariantObligation(p, _) => place_root(p),
        PlaceX::Temporary(_) => None,
    }
}

fn expr_place(e: &Expr) -> Option<&crate::ast::Place> {
    match &e.x {
        ExprX::ReadPlace(p, _)
        | ExprX::ImplicitReborrowOrSpecRead(p, _, _)
        | ExprX::BorrowMut(p)
        | ExprX::TwoPhaseBorrowMut(p)
        | ExprX::BorrowMutTracked(p) => Some(p),
        _ => None,
    }
}

/// The locals that `e` reads (with their disambiguators)
fn var_idents_of(e: &Expr) -> Vec<VarIdent> {
    let mut out: Vec<VarIdent> = Vec::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
        if let Some(x) = var_ident(e) {
            if !out.contains(x) {
                out.push(x.clone());
            }
        }
        VisitorControlFlow::Recurse
    });
    out
}

fn is_int_typ(t: &Typ) -> bool {
    match &**t {
        TypX::Int(_) => true,
        TypX::Decorate(_, _, t) => is_int_typ(t),
        _ => false,
    }
}

fn var_name(e: &Expr) -> Option<String> {
    if let Some(p) = expr_place(e) {
        return place_var(p);
    }
    match &e.x {
        ExprX::Var(x) | ExprX::VarAt(x, _) => Some(x.0.to_string()),
        ExprX::Unary(UnaryOp::CoerceMode { .. }, e1)
        | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => var_name(e1),
        _ => None,
    }
}

/// The variable that `e` reads, as `var_name` finds it
fn var_ident(e: &Expr) -> Option<&VarIdent> {
    fn place_ident(place: &crate::ast::Place) -> Option<&VarIdent> {
        use crate::ast::PlaceX;
        match &place.x {
            PlaceX::Local(x) => Some(x),
            PlaceX::ModeUnwrap(p, _) | PlaceX::UserDefinedTypInvariantObligation(p, _) => {
                place_ident(p)
            }
            PlaceX::Temporary(e) => var_ident(e),
            _ => None,
        }
    }
    if let Some(p) = expr_place(e) {
        return place_ident(p);
    }
    match &e.x {
        ExprX::Var(x) | ExprX::VarAt(x, _) => Some(x),
        ExprX::Unary(UnaryOp::CoerceMode { .. }, e1)
        | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => var_ident(e1),
        _ => None,
    }
}

/// The `&mut` parameter `x` of `*x` (or `*old(x)`, or a shared reference to either) in spec code
/// about the entry state (`requires`, and the bounds, which are evaluated in the pre-state: in
/// both `*x` is the referent's entry value, and `old` has no meaning, ast.rs `ExprX::Old`)
fn entry_pointee(e: &Expr) -> Option<&VarIdent> {
    use crate::ast::PlaceX;
    let ExprX::ReadPlace(p, _) = &e.x else { return None };
    match &p.x {
        // (a shared reference in spec code is its referent)
        PlaceX::Temporary(ie) => entry_pointee(ie),
        PlaceX::DerefMut(q) => {
            let mut q = q;
            loop {
                match &q.x {
                    PlaceX::Local(x) => return Some(x),
                    PlaceX::Temporary(qe) => {
                        let qe = match &qe.x {
                            ExprX::Old(inner) => inner,
                            _ => qe,
                        };
                        match &qe.x {
                            ExprX::ReadPlace(r, _) => q = r,
                            _ => return None,
                        }
                    }
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

/// The borrows `&mut *x` of the `&mut` parameter `x` in `e` (by address) that are, on some path
/// through `e` in evaluation order, the first mention of `x`, outside loops and closures: at each
/// of them `*x` still holds its entry value. A path whose first mention of `x` is anything else
/// contributes nothing.
///
/// With `local`, `x` is a local (not a reference) and the borrows are `&mut x`.
fn first_mut_borrows(e: &Expr, x: &VarIdent, needle: &str, local: bool, out: &mut Vec<usize>) {
    use crate::ast::PlaceX;
    let first_mut_borrows =
        |e: &Expr, out: &mut Vec<usize>| first_mut_borrows(e, x, needle, local, out);
    let mentions = |e: &Expr| format!("{:?}", e).contains(needle);
    if !mentions(e) {
        return;
    }
    match &e.x {
        // `&mut x` of a local
        ExprX::TwoPhaseBorrowMut(p) | ExprX::BorrowMut(p) if local => {
            if matches!(&p.x, PlaceX::Local(y) if y == x) {
                out.push(Arc::as_ptr(e) as usize);
            }
        }
        // `&mut *x` (a reborrow), and `x` itself (a move of the reference, or its implicit
        // reborrow): each gives the callee the referent as it is now
        ExprX::TwoPhaseBorrowMut(p) | ExprX::BorrowMut(p) => {
            if let PlaceX::DerefMut(q) = &p.x {
                if matches!(&q.x, PlaceX::Local(y) if y == x) {
                    out.push(Arc::as_ptr(e) as usize);
                }
            }
        }
        ExprX::ReadPlace(p, _) | ExprX::ImplicitReborrowOrSpecRead(p, _, _)
            if !local
                && matches!(&p.x, PlaceX::Local(y) if y == x)
                && is_mut_ref_typ(&crate::ast_util::undecorate_typ(&e.typ)) =>
        {
            out.push(Arc::as_ptr(e) as usize);
        }
        ExprX::Block(stmts, tail) => first_in_stmts(stmts, tail.as_ref(), x, needle, local, out),
        ExprX::Call { args, .. } => {
            if let Some(a) = args.iter().find(|a| mentions(a)) {
                first_mut_borrows(a, out);
            }
        }
        ExprX::Ctor(_, _, binders, None) => {
            if let Some(b) = binders.iter().find(|b| mentions(&b.a)) {
                first_mut_borrows(&b.a, out);
            }
        }
        ExprX::If(c, t, el) => {
            if mentions(c) {
                first_mut_borrows(c, out);
            } else {
                first_mut_borrows(t, out);
                if let Some(el) = el {
                    first_mut_borrows(el, out);
                }
            }
        }
        ExprX::Unary(_, e1) | ExprX::UnaryOpr(_, e1) => first_mut_borrows(e1, out),
        _ => {}
    }
}

fn is_mut_ref_typ(t: &Typ) -> bool {
    match &**t {
        TypX::MutRef(_) => true,
        TypX::Decorate(_, _, t) => is_mut_ref_typ(t),
        _ => false,
    }
}

/// Names of the variables (free or not: an over-approximation is fine) in `e`
fn vars_of(e: &Expr) -> Vec<String> {
    let mut vars: Vec<String> = Vec::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
        if let ExprX::Var(x) | ExprX::VarAt(x, _) = &e.x {
            vars.push(x.0.to_string());
        }
        if let Some(x) = expr_place(e).and_then(place_root) {
            vars.push(x);
        }
        if let ExprX::Match(p, ..) = &e.x {
            vars.extend(place_root(p));
        }
        VisitorControlFlow::Recurse
    });
    vars.sort();
    vars.dedup();
    vars
}

/// The variables that a body calls through `exec_nonstatic_call`
fn called_vars(e: &Expr) -> HashSet<String> {
    let mut called = HashSet::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
        if let ExprX::Call { target: CallTarget::Fun(_, fun, ..), args, .. } = &e.x {
            if is_nonstatic_call(fun) {
                if let Some(x) = args.first().and_then(var_name) {
                    called.insert(x);
                }
            }
        }
        VisitorControlFlow::Recurse
    });
    called
}

fn mentions_counter(e: &Expr) -> bool {
    let mut found = false;
    crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
        if let ExprX::Call {
            target:
                CallTarget::BuiltinSpecFun(BuiltinSpecFun::Allocated | BuiltinSpecFun::Deallocated, ..),
            ..
        } = &e.x
        {
            found = true;
        }
        VisitorControlFlow::Recurse
    });
    found
}

const DROP_DEALLOCATIONS: &str = "vstd::alloc_check::drop_deallocations";
const DROP_MAY_DEALLOCATE: &str = "vstd::alloc_check::drop_may_deallocate";

/// A fact that a broadcast axiom states about a spec function, for type arguments: an integer
/// `g::<..>(x1, .., xn) == c` (or `<=`, `>=`) for an axiom whose parameters are those
/// arguments, or a boolean `g::<..>()` (or its negation) for one without parameters. Only axioms
/// whose `requires` are such booleans.
struct AxiomFact {
    name: Fun,
    typ_params: Idents,
    typ_bounds: GenericBounds,
    /// `(g, type arguments, holds)` that the axiom requires
    requires: Vec<(Fun, Typs, bool)>,
    kind: FactKind,
}

enum FactKind {
    /// `g::<typ_args>(x1, .., xn)` lies in `[lo, hi]` for all arguments
    Value { fun: Fun, typ_args: Typs, lo: Option<i128>, hi: Option<i128> },
    /// `g::<typ_args>()` is `holds`
    Prop { fun: Fun, typ_args: Typs, holds: bool },
}

/// The integer range of a type (through decorations and boxes)
fn int_range(t: &Typ) -> Option<IntRange> {
    match &**t {
        TypX::Int(r) => Some(*r),
        TypX::Decorate(_, _, t) | TypX::Boxed(t) => int_range(t),
        _ => None,
    }
}

/// The values of a range as `[lo, hi]` (None: unbounded), with `usize` and `isize` of
/// `word_bits` bits
fn range_bounds(r: IntRange, word_bits: u32) -> (Option<BigInt>, Option<BigInt>) {
    let two = |n: u32| BigInt::from(1) << (n as usize);
    match r {
        IntRange::Int => (None, None),
        IntRange::Nat => (Some(BigInt::from(0)), None),
        IntRange::U(n) => (Some(BigInt::from(0)), Some(two(n) - 1)),
        IntRange::I(n) => (Some(-two(n - 1)), Some(two(n - 1) - 1)),
        IntRange::USize => range_bounds(IntRange::U(word_bits), word_bits),
        IntRange::ISize => range_bounds(IntRange::I(word_bits), word_bits),
        // (a Unicode scalar value)
        IntRange::Char => (Some(BigInt::from(0)), Some(BigInt::from(0x10FFFF))),
    }
}

/// Whether the integer cast `e1 as <to>` (`UnaryOp::Clip { range: to, .. }`) keeps every value
/// of `e1`'s type, so that it is the identity. A cast that does not wraps (Rust's `as` keeps the
/// low bits): it is not the identity. `word_bits` is the crate's `usize` width, if it is fixed;
/// otherwise a cast must keep every value for 32 bits and for 64 bits.
fn clip_lossless(to: IntRange, e1: &Expr, word_bits: Option<u32>) -> bool {
    // (`as nat` of a value that is never negative: `1 + 2 * call_allocations(..)`)
    if to == IntRange::Nat && nonneg_expr(e1) {
        return true;
    }
    let Some(from) = int_range(&e1.typ) else { return false };
    let widths: &[u32] = match word_bits {
        Some(32) => &[32],
        Some(64) => &[64],
        _ => &[32, 64],
    };
    widths.iter().all(|w| {
        let (flo, fhi) = range_bounds(from, *w);
        let (tlo, thi) = range_bounds(to, *w);
        let lo_ok = match (tlo, flo) {
            (None, _) => true,
            (Some(t), Some(f)) => t <= f,
            (Some(_), None) => false,
        };
        let hi_ok = match (thi, fhi) {
            (None, _) => true,
            (Some(t), Some(f)) => f <= t,
            (Some(_), None) => false,
        };
        lo_ok && hi_ok
    })
}

/// Whether the integer `e` is never negative: of a type without negative values, a constant
/// `>= 0`, or a sum or product (of the integers) of such values
fn nonneg_expr(e: &Expr) -> bool {
    if let Some(r) = int_range(&e.typ) {
        if matches!(r, IntRange::Nat | IntRange::U(_) | IntRange::USize | IntRange::Char) {
            return true;
        }
    }
    match &e.x {
        ExprX::Const(Constant::Int(i)) => *i >= BigInt::from(0),
        ExprX::Binary(BinaryOp::Arith(op @ (ArithOp::Add(_) | ArithOp::Mul(_))), a, b) => {
            arith_exact(op, e) && nonneg_expr(a) && nonneg_expr(b)
        }
        ExprX::Unary(UnaryOp::Trigger(_) | UnaryOp::CoerceMode { .. }, e1)
        | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => nonneg_expr(e1),
        _ => false,
    }
}

/// Whether `e`, an arithmetic operation `op`, is the integers' operation: it does not wrap
/// (`OverflowBehavior::Truncate` to a range other than `int` wraps, but for `nat + nat` and
/// `nat * nat`; `Error` makes a value out of the range an error that Verus reports)
fn arith_exact(op: &ArithOp, e: &Expr) -> bool {
    let (ArithOp::Add(ob) | ArithOp::Sub(ob) | ArithOp::Mul(ob)) = op else { return true };
    match ob {
        OverflowBehavior::Allow | OverflowBehavior::Error(_) => true,
        OverflowBehavior::Truncate(IntRange::Int) => true,
        OverflowBehavior::Truncate(IntRange::Nat) => match (op, &e.x) {
            (ArithOp::Add(_) | ArithOp::Mul(_), ExprX::Binary(_, a, b)) => {
                nonneg_expr(a) && nonneg_expr(b)
            }
            _ => false,
        },
        OverflowBehavior::Truncate(_) => false,
    }
}

/// `e` without triggers, mode coercions, boxes, and casts that keep every value
/// (`clip_lossless`, for either width of `usize`)
fn strip_wrappers(e: &Expr) -> &Expr {
    match &e.x {
        ExprX::Unary(UnaryOp::Clip { range, .. }, e1) if clip_lossless(*range, e1, None) => {
            strip_wrappers(e1)
        }
        ExprX::Unary(UnaryOp::Trigger(_) | UnaryOp::CoerceMode { .. }, e1)
        | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => strip_wrappers(e1),
        _ => e,
    }
}

/// `g::<typs>()` or `!g::<typs>()`
fn nullary_prop(e: &Expr) -> Option<(Fun, Typs, bool)> {
    match &strip_wrappers(e).x {
        ExprX::Unary(UnaryOp::Not, e1) => nullary_prop(e1).map(|(f, t, b)| (f, t, !b)),
        ExprX::Call { target: CallTarget::Fun(_, fun, typs, ..), args, .. } if args.is_empty() => {
            Some((fun.clone(), typs.clone(), true))
        }
        _ => None,
    }
}

fn const_int_expr(e: &Expr) -> Option<i128> {
    match &strip_wrappers(e).x {
        ExprX::Const(Constant::Int(i)) => i.to_string().parse().ok(),
        _ => None,
    }
}

/// The facts of a vstd broadcast axiom: one for each conjunct of its `ensures` that has a form
/// below. For an axiom without parameters, also `g::<..>() == c` (an integer value), and
/// `g::<A>() == h::<B>()` passes such a value on (`size_of::<u8>() == size_of::<i8>() == 1`).
fn axiom_facts(f: &Function) -> Vec<AxiomFact> {
    let x = &f.x;
    if !x.attrs.broadcast_forall || x.mode != Mode::Proof {
        return vec![];
    }
    let Some(requires) = x.require.iter().map(nullary_prop).collect::<Option<Vec<_>>>() else {
        return vec![];
    };
    let mut cs: Vec<&Expr> = Vec::new();
    for e in x.ensure.0.iter() {
        // (the body of `#![trigger ..]`)
        let e = match &strip_wrappers(e).x {
            ExprX::WithTriggers { body, .. } => body,
            _ => e,
        };
        conjuncts(e, &mut cs);
    }
    // `g::<typs>()`, a call without arguments
    fn nullary_app(e: &Expr) -> Option<(Fun, Typs)> {
        match &strip_wrappers(e).x {
            ExprX::Call { target: CallTarget::Fun(_, fun, typs, ..), args, .. }
                if args.is_empty() =>
            {
                Some((fun.clone(), typs.clone()))
            }
            _ => None,
        }
    }
    fn bounds_of(op: &BinaryOp, c: i128) -> Option<(Option<i128>, Option<i128>)> {
        Some(match op {
            BinaryOp::Eq(_) => (Some(c), Some(c)),
            BinaryOp::Inequality(InequalityOp::Le) => (None, Some(c)),
            BinaryOp::Inequality(InequalityOp::Lt) => (None, Some(c - 1)),
            BinaryOp::Inequality(InequalityOp::Ge) => (Some(c), None),
            BinaryOp::Inequality(InequalityOp::Gt) => (Some(c + 1), None),
            _ => return None,
        })
    }
    let mut kinds: Vec<FactKind> = Vec::new();
    let mut eqs: Vec<((Fun, Typs), (Fun, Typs))> = Vec::new();
    for ens in cs {
        let ens = strip_wrappers(ens);
        if x.params.is_empty() {
            if let Some((fun, typ_args, holds)) = nullary_prop(ens) {
                kinds.push(FactKind::Prop { fun, typ_args, holds });
                continue;
            }
            // `a == b == .. == c` (chained equalities): each application is the constant, or
            // they are all equal
            if let ExprX::Multi(crate::ast::MultiOp::Chained(ops), es) = &ens.x {
                if ops.iter().all(|o| matches!(o, crate::ast::ChainedOp::MultiEq)) {
                    let c = es.iter().find_map(|e| const_int_expr(e));
                    let apps: Vec<(Fun, Typs)> = es.iter().filter_map(|e| nullary_app(e)).collect();
                    match c {
                        Some(c) => {
                            for (fun, typ_args) in apps {
                                kinds.push(FactKind::Value {
                                    fun,
                                    typ_args,
                                    lo: Some(c),
                                    hi: Some(c),
                                });
                            }
                        }
                        None => {
                            for w in apps.windows(2) {
                                eqs.push((w[0].clone(), w[1].clone()));
                            }
                        }
                    }
                }
                continue;
            }
            let ExprX::Binary(op, lhs, rhs) = &ens.x else { continue };
            match (nullary_app(lhs), const_int_expr(rhs), nullary_app(rhs)) {
                (Some((fun, typ_args)), Some(c), _) => {
                    if let Some((lo, hi)) = bounds_of(op, c) {
                        kinds.push(FactKind::Value { fun, typ_args, lo, hi });
                    }
                }
                (Some(a), None, Some(b)) if matches!(op, BinaryOp::Eq(_)) => eqs.push((a, b)),
                _ => {}
            }
            continue;
        }
        let ExprX::Binary(op, lhs, rhs) = &ens.x else { continue };
        let ExprX::Call { target: CallTarget::Fun(_, fun, typ_args, ..), args, .. } =
            &strip_wrappers(lhs).x
        else {
            continue;
        };
        // the arguments are the axiom's parameters, each once (also as a place read:
        // `ReadPlace(Local(i))`), so the fact holds for all argument values
        let mut names: Vec<&VarIdent> = Vec::new();
        let mut ok = true;
        for a in args.iter() {
            match var_ident(strip_wrappers(a)) {
                Some(v) if !names.contains(&v) => names.push(v),
                _ => ok = false,
            }
        }
        if !ok
            || names.len() != x.params.len()
            || !x.params.iter().all(|p| names.contains(&&p.x.name))
        {
            continue;
        }
        let Some(c) = const_int_expr(rhs) else { continue };
        let Some((lo, hi)) = bounds_of(op, c) else { continue };
        kinds.push(FactKind::Value { fun: fun.clone(), typ_args: typ_args.clone(), lo, hi });
    }
    // (an exact value passes along the equalities between applications without arguments)
    let same = |(f1, t1): &(Fun, Typs), f2: &Fun, t2: &Typs| {
        f1 == f2
            && t1.len() == t2.len()
            && t1.iter().zip(t2.iter()).all(|(a, b)| crate::ast_util::types_equal(a, b))
    };
    loop {
        let mut added = Vec::new();
        for (a, b) in eqs.iter() {
            for (from, to) in [(a, b), (b, a)] {
                let value = kinds.iter().find_map(|k| match k {
                    FactKind::Value { fun, typ_args, lo: Some(l), hi: Some(h) }
                        if l == h && same(from, fun, typ_args) =>
                    {
                        Some(*l)
                    }
                    _ => None,
                });
                let known = kinds
                    .iter()
                    .chain(added.iter())
                    .any(|k| matches!(k, FactKind::Value { fun, typ_args, .. } if same(to, fun, typ_args)));
                if let (Some(v), false) = (value, known) {
                    added.push(FactKind::Value {
                        fun: to.0.clone(),
                        typ_args: to.1.clone(),
                        lo: Some(v),
                        hi: Some(v),
                    });
                }
            }
        }
        if added.is_empty() {
            break;
        }
        kinds.extend(added);
    }
    kinds
        .into_iter()
        .map(|kind| AxiomFact {
            name: x.name.clone(),
            typ_params: x.typ_params.clone(),
            typ_bounds: x.typ_bounds.clone(),
            requires: requires.clone(),
            kind,
        })
        .collect()
}

/// Match the type `pat` (whose type parameters are `params`) against `t`, binding the parameters
fn match_typ(pat: &Typ, t: &Typ, params: &Idents, map: &mut HashMap<Ident, Typ>) -> bool {
    match (&**pat, &**t) {
        (TypX::TypParam(x), _) if params.contains(x) => match map.get(x) {
            Some(b) => crate::ast_util::types_equal(b, t),
            None => {
                map.insert(x.clone(), t.clone());
                true
            }
        },
        (TypX::Datatype(d1, a1, _), TypX::Datatype(d2, a2, _)) => {
            d1 == d2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(p, t)| match_typ(p, t, params, map))
        }
        (TypX::Decorate(d1, x1, t1), TypX::Decorate(d2, x2, t2)) => {
            d1 == d2
                && match (x1, x2) {
                    (Some(a1), Some(a2)) => {
                        match_typ(&a1.allocator_typ, &a2.allocator_typ, params, map)
                    }
                    (None, None) => true,
                    _ => false,
                }
                && match_typ(t1, t2, params, map)
        }
        (TypX::Primitive(p1, a1), TypX::Primitive(p2, a2)) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(p, t)| match_typ(p, t, params, map))
        }
        // (elsewhere, `pat`'s parameters, inside a projection `<A as Tr>::X` say, stand for what
        // `map` binds them to, not for the caller's type parameters of the same name: compared
        // after replacing them, and not matched where one is not bound yet)
        _ => {
            let mentioned = typ_params_mentioned(pat, params);
            if mentioned.is_empty() {
                crate::ast_util::types_equal(pat, t)
            } else if mentioned.iter().all(|x| map.contains_key(x)) {
                crate::ast_util::types_equal(&subst_typ(pat, map), t)
            } else {
                false
            }
        }
    }
}

/// Whether `pat` may match `t`, whatever binding its parameters `params` take (`match_typ`
/// where that is decided; where `pat` or `t` has a projection or `pat` has a parameter not
/// bound yet, it may)
fn may_match_typ(pat: &Typ, t: &Typ, params: &Idents, map: &mut HashMap<Ident, Typ>) -> bool {
    let has_proj = |t: &Typ| {
        crate::ast_visitor::typ_visitor_check(t, &mut |t: &Typ| match &**t {
            TypX::Projection { .. } | TypX::PointeeMetadata(_) => Err(()),
            _ => Ok(()),
        })
        .is_err()
    };
    if has_proj(pat) || has_proj(t) {
        return true;
    }
    match (&**pat, &**t) {
        (TypX::Datatype(d1, a1, _), TypX::Datatype(d2, a2, _)) => {
            d1 == d2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(p, t)| may_match_typ(p, t, params, map))
        }
        (TypX::Primitive(p1, a1), TypX::Primitive(p2, a2)) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(p, t)| may_match_typ(p, t, params, map))
        }
        (TypX::TypParam(_), _) | (TypX::Decorate(..), _) => match_typ(pat, t, params, map),
        // (different kinds of type never match)
        _ if std::mem::discriminant(&**pat) != std::mem::discriminant(&**t) => false,
        _ => {
            let mentioned = typ_params_mentioned(pat, params);
            if mentioned.iter().any(|x| !map.contains_key(x)) {
                true
            } else {
                match_typ(pat, t, params, map)
            }
        }
    }
}

/// The parameters of `params` that `t` mentions
fn typ_params_mentioned(t: &Typ, params: &Idents) -> Vec<Ident> {
    let mut out: Vec<Ident> = Vec::new();
    let _ = crate::ast_visitor::typ_visitor_check(t, &mut |t: &Typ| {
        if let TypX::TypParam(x) = &**t {
            if params.contains(x) && !out.contains(x) {
                out.push(x.clone());
            }
        }
        Ok::<(), ()>(())
    });
    out
}

/// `t` with its type parameters replaced at once by `map` (everywhere, also in projections and
/// function types; a replacement is not replaced again)
fn subst_typ(t: &Typ, map: &HashMap<Ident, Typ>) -> Typ {
    crate::sst_util::subst_typ(map, t)
}

/// A type as text (`typ_to_diagnostic_str`), with a closure type named by its identity
/// (the datatype that stands for it, `def::prefix_closure_type`): two closures with the same signature are different types, and only some
/// are `Copy`
fn typ_str(t: &Typ) -> String {
    let t = crate::ast_visitor::map_typ_visitor(t, &|t: &Typ| match &**t {
        TypX::AnonymousClosure(_, _, _, id) => Ok(Arc::new(TypX::Datatype(
            Dt::Path(crate::def::prefix_closure_type(*id)),
            Arc::new(vec![]),
            Arc::new(vec![]),
        ))),
        _ => Ok(t.clone()),
    })
    .expect("the type map does not fail");
    typ_to_diagnostic_str(&t)
}

/// A trait impl, for deciding trait bounds
struct ImplRec {
    /// the trait (`path_as_friendly_rust_name`)
    trait_name: String,
    typ_params: Idents,
    typ_bounds: GenericBounds,
    /// the trait's type arguments, the first being the Self type
    trait_typ_args: Typs,
}

const COPY: &str = "core::marker::Copy";
const CLONE_CLONE: &str = "core::clone::Clone::clone";
const PARTIAL_EQ_EQ: &str = "core::cmp::PartialEq::eq";
const PARTIAL_EQ_NE: &str = "core::cmp::PartialEq::ne";
const NO_DEALLOC_DROP: &str = "vstd::alloc_check::NoDeallocDrop";

fn has_typ_param(t: &Typ) -> bool {
    match &**t {
        TypX::TypParam(_) | TypX::Projection { .. } => true,
        TypX::Datatype(_, args, _) | TypX::Primitive(_, args) => args.iter().any(has_typ_param),
        TypX::Decorate(_, a, inner) => {
            has_typ_param(inner) || a.as_ref().is_some_and(|a| has_typ_param(&a.allocator_typ))
        }
        _ => false,
    }
}

/// The labels that `vstd::cnt` names (format 1.2): (the `RcLabel` variant, the label, counts
/// `Arc` rather than `Rc`, counts increments rather than decrements)
const RC_LABELS: [(&str, &str, bool, bool); 4] = [
    ("RcDup", "rc_dup", false, true),
    ("RcDrop", "rc_drop", false, false),
    ("ArcDup", "arc_dup", true, true),
    ("ArcDrop", "arc_drop", true, false),
];

/// `vstd::cnt::counts(label, lo, hi)` (or `counts_at_most`, `counts_at_least`) in an `ensures`
/// conjunct: (label, lo, hi), where a None side is unbounded
fn counts_marker(e: &Expr) -> Option<(&'static str, Option<&Expr>, Option<&Expr>)> {
    let ExprX::Call { target: CallTarget::Fun(_, fun, ..), args, .. } = &strip_wrappers(e).x else {
        return None;
    };
    let name = fun_as_friendly_rust_name(fun);
    let label = match args.first().map(|a| &strip_wrappers(a).x) {
        Some(ExprX::Ctor(Dt::Path(p), variant, _, None))
            if path_as_friendly_rust_name(p) == "vstd::cnt::RcLabel" =>
        {
            RC_LABELS.iter().find(|l| l.0 == &***variant)?.1
        }
        _ => return None,
    };
    match (name.as_str(), args.len()) {
        ("vstd::cnt::counts", 3) => Some((label, Some(&args[1]), Some(&args[2]))),
        ("vstd::cnt::counts_at_most", 2) => Some((label, None, Some(&args[1]))),
        ("vstd::cnt::counts_at_least", 2) => Some((label, Some(&args[1]), None)),
        _ => None,
    }
}

/// Whether a function's `ensures` has a `vstd::cnt` marker (with -V emit-cnt, its implicit
/// drops are charged so that the export shows them, even without a `deallocates` bound)
pub fn has_counts_markers(f: &Function) -> bool {
    let mut cs = Vec::new();
    for e in f.x.ensure.0.iter() {
        conjuncts(e, &mut cs);
    }
    cs.iter().any(|c| counts_marker(c).is_some())
}

/// The conjuncts of `e` (`a && b`)
fn conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &strip_wrappers(e).x {
        ExprX::Logical(LogicalOp::And, a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(e),
    }
}

/// A vstd broadcast axiom `ensures call_<label>(<fun::<typs>>, (params,)) == hi` (or `<=`), for
/// type parameters `typ_params` with `bounds` (`Exporter::axiom_call_bounds`)
struct AxiomCallBound<'a> {
    fun: Fun,
    typs: Typs,
    typ_params: Idents,
    bounds: GenericBounds,
    params: Vec<String>,
    /// (the parameters, as `term` reads them in `hi`)
    param_idents: HashSet<VarIdent>,
    label: &'static str,
    hi: &'a Expr,
}

/// The `AxiomCallBound`s of the broadcast axioms among `functions`
/// `seq_clone_allocates` and `seq_clone_deallocations` (vstd/std_specs/clone.rs): their label
/// vstd's sums over a sequence of the counts of one trait method's calls, as `(label, method)`:
/// each is 0 when every call of the method counts 0 (vstd/std_specs/clone.rs,
/// `lemma_seq_clone_allocates_zero`, `lemma_seq_clone_deallocations_zero`;
/// vstd/std_specs/slice.rs, `lemma_seq_contains_allocates_zero`,
/// `lemma_seq_contains_deallocations_zero`, `lemma_seq_ne_deallocations_zero`, and
/// `seq_eq_deallocations`, which is `seq_ne_deallocations` or 0)
fn seq_sum_label(f: &Fun) -> Option<(&'static str, &'static str)> {
    match fun_as_friendly_rust_name(f).as_str() {
        "vstd::std_specs::clone::seq_clone_allocates" => Some(("alloc", CLONE_CLONE)),
        "vstd::std_specs::clone::seq_clone_deallocations" => Some(("dealloc", CLONE_CLONE)),
        "vstd::std_specs::slice::seq_contains_allocates" => Some(("alloc", PARTIAL_EQ_EQ)),
        "vstd::std_specs::slice::seq_contains_deallocations" => Some(("dealloc", PARTIAL_EQ_EQ)),
        "vstd::std_specs::slice::seq_ne_deallocations"
        | "vstd::std_specs::slice::seq_eq_deallocations" => Some(("dealloc", PARTIAL_EQ_NE)),
        // (`lemma_seq_ne_allocates_zero`; `seq_eq_allocates` is `seq_ne_allocates` or 0)
        "vstd::std_specs::slice::seq_ne_allocates" | "vstd::std_specs::slice::seq_eq_allocates" => {
            Some(("alloc", PARTIAL_EQ_NE))
        }
        _ => None,
    }
}

/// The trait arguments (`Self` first) of the method that a sum (`seq_sum_label`) with type
/// arguments `typs` counts: `T: Clone`; `T: PartialEq<T>` for `seq_contains_*::<T>`;
/// `T: PartialEq<U>` for `seq_ne_deallocations::<T, U>`
fn seq_sum_trait_typs(method: &str, typs: &Typs) -> Typs {
    if method != CLONE_CLONE && typs.len() == 1 {
        Arc::new(vec![typs[0].clone(), typs[0].clone()])
    } else {
        typs.clone()
    }
}

fn nonneg_typ(t: &Typ) -> bool {
    use crate::ast::IntRange;
    match &**t {
        TypX::Int(IntRange::Nat | IntRange::U(_) | IntRange::USize | IntRange::Char) => true,
        TypX::Decorate(_, _, t) => nonneg_typ(t),
        _ => false,
    }
}

fn axiom_call_bounds<'a>(functions: &'a [Function]) -> Vec<AxiomCallBound<'a>> {
    let mut out = Vec::new();
    for f in functions.iter() {
        let x = &f.x;
        if !x.attrs.broadcast_forall || x.mode != Mode::Proof || !x.require.is_empty() {
            continue;
        }
        let params: Vec<String> = x.params.iter().map(|p| p.x.name.0.to_string()).collect();
        let mut cs = Vec::new();
        for e in x.ensure.0.iter() {
            conjuncts(e, &mut cs);
        }
        for c in cs {
            let (lhs, hi) = match &strip_wrappers(c).x {
                ExprX::Binary(BinaryOp::Eq(_), a, b)
                | ExprX::Binary(BinaryOp::Inequality(InequalityOp::Le), a, b) => (a, b),
                _ => continue,
            };
            let ExprX::Call { target: CallTarget::BuiltinSpecFun(bf, _, _), args, .. } =
                &strip_wrappers(lhs).x
            else {
                continue;
            };
            let label = match bf {
                BuiltinSpecFun::ClosureAlloc => "alloc",
                BuiltinSpecFun::ClosureDeallocations => "dealloc",
                _ => continue,
            };
            let [g, tuple] = &args[..] else { continue };
            let TypX::FnDef(fun, typs, _) = &*crate::ast_util::undecorate_typ(&g.typ) else {
                continue;
            };
            let ExprX::Ctor(Dt::Tuple(_), _, fields, None) = &strip_wrappers(tuple).x else {
                continue;
            };
            let names: Vec<Option<String>> = fields.iter().map(|b| var_name(&b.a)).collect();
            if names.len() != params.len()
                || names.iter().zip(params.iter()).any(|(a, p)| a.as_ref() != Some(p))
            {
                continue;
            }
            out.push(AxiomCallBound {
                fun: fun.clone(),
                typs: typs.clone(),
                typ_params: x.typ_params.clone(),
                bounds: x.typ_bounds.clone(),
                params: params.clone(),
                param_idents: x.params.iter().map(|p| p.x.name.clone()).collect(),
                label,
                hi,
            });
        }
    }
    out
}

struct Exporter<'a> {
    /// The immutable locals that a closure expression initializes, with the closure's id
    local_closures: HashMap<VarIdent, String>,
    /// The crate's `usize` width in bits, when it is fixed (`global size_of usize`)
    word_bits: Option<u32>,
    /// vstd's axioms on the counts of calls (`axiom_call_bounds`)
    axioms: Vec<AxiomCallBound<'a>>,
    /// The traits, by friendly name (for their supertraits)
    traits: HashMap<String, &'a crate::ast::Trait>,
    funs: HashMap<Fun, &'a Function>,
    /// the datatypes (for their drop glue)
    dts: HashMap<Dt, &'a crate::ast::Datatype>,
    /// the closures (by `TypX::AnonymousClosure`'s id) whose types rustc found `Copy`
    copy_closures: HashSet<usize>,
    /// the trait bounds of the function being exported: (trait name, type arguments)
    cur_bounds: Vec<(String, Typs)>,
    /// The parameters of the function being exported
    cur_param_idents: HashSet<VarIdent>,
    /// The operator markers of the closed types (`closed_op_marker_impls`)
    closed_markers: crate::alloc_check::ClosedOpMarkers,
    /// The operator markers that hold in the function being exported: its bounds' and the
    /// closed types' (as `ast_to_sst_func` gives the alloc check)
    cur_markers: Vec<(Typs, &'static str, crate::alloc_check::OpLevel)>,
    /// the types `T` whose drops the function being exported requires not to deallocate
    /// (`!drop_may_deallocate::<T>()`)
    cur_no_dealloc: Vec<Typ>,
    /// the type parameters of the function being exported that are `Sized`
    cur_sized: HashSet<Ident>,
    /// every trait impl of the crate and the crates it imports, also those with auto-trait
    /// bounds and those without a function for a method (`impl_call_bounds`)
    all_impls: Vec<ImplRec>,
    /// The `Drop::drop` impls, by the datatype that they are for (from their `&mut self`, as
    /// `alloc_check::drop_impl_table`)
    drop_fns: HashMap<Dt, Vec<Fun>>,
    /// `for` loops over integer ranges in the current body: the iterator variable
    /// (`VERUS_iter`, which the loop's `match` scrutinizes) to the range's (start, end)
    for_ranges: HashMap<VarIdent, ForRange>,
    /// The value at entry of a loop's `decreases` (by the loop expression's address), where it
    /// is one integer expression whose locals are known there (`find_decreases_at_entry`)
    decreases_at_entry: HashMap<usize, Term>,
    /// The borrows `&mut *x` of `&mut` parameters `x` (by address) at which `*x` holds its entry
    /// value (`first_mut_borrows`): exported as `var x`, the referent's entry value
    mut_entry: HashMap<usize, String>,
    /// (format 2.7) The calls (by address) whose return value an immutable local holds until
    /// its first mention, a mutable borrow (`find_call_results`): the value as a fresh opaque
    call_results: HashMap<usize, Term>,
    /// (format 2.7) Those mutable borrows (by address), with the value that they borrow
    local_value: HashMap<usize, Term>,
    /// The range of the `for` loop whose `match` is being exported, for its `loop`
    next_for_range: Option<ForRange>,
    /// While the exit bounds of a `for` loop are read (`exit_bounds`): the variable that its
    /// invariants bind to the iterator's `peek` (the loop's pattern), mapped to the range's end
    exit_subst: HashMap<VarIdent, Term>,
    /// the spec functions that terms apply, by id
    apps: HashMap<String, Fun>,
    /// the facts of broadcast axioms (see `AxiomFact`)
    facts: Vec<AxiomFact>,
    /// the trait impls (those whose `typ_bounds` state where they apply)
    impls: Vec<ImplRec>,
    ids: HashMap<Fun, String>,
    next_opaque: u64,
    /// The drop flags (`resolution_inference`'s `drop_flag` locals) whose value at the current
    /// point of the body being exported is known, as a boolean term
    flags: HashMap<VarIdent, Term>,
    /// The flag assignments (by address) that run only if a short-circuit operand runs: they
    /// make the flag unknown
    cond_assigns: HashSet<usize>,
    /// What the `match`es passed so far tell about the variant of a local (by the local and
    /// `Dt::variant`): `IsVariant` as a boolean term, where known
    vfacts: HashMap<(VarIdent, String), Term>,
    /// The locals whose variant is not tracked: those that a closure mentions (a call of the
    /// closure may change them)
    no_vfacts: HashSet<VarIdent>,
    closures: Vec<ClosureRec>,
    /// id of the function whose body is being exported
    cur: String,
    /// callable parameters and locals in scope (an over-approximation by name)
    callable: HashSet<String>,
    params: HashSet<String>,
    /// While exporting a body: the parameters that hold their entry value everywhere in it (not
    /// `mut`, not `&mut`). Any other variable in a body term is exported as `opaque`, because a
    /// `var` stands for a parameter's entry value (schema §9).
    stable: Option<HashSet<VarIdent>>,
    /// functions called from exported bodies
    called: HashSet<Fun>,
    /// (format 2.7) `compute_returns`
    returns_of: HashMap<Fun, bool>,
}

impl<'a> Exporter<'a> {
    fn fun_id(&self, fun: &Fun) -> String {
        match self.ids.get(fun) {
            Some(id) => id.clone(),
            None => fun_as_friendly_rust_name(fun),
        }
    }

    /// The `for` loops over integer ranges in `body`. The macro desugars
    /// `for x in e { .. }` into `let VERUS_iter_init = e; let VERUS_iter = ..(VERUS_iter_init);
    /// .. match VERUS_iter { mut y => loop { .. } }` (builtin_macros/src/syntax.rs,
    /// `desugar_for_loop`): when `e` is `start..end` of integers, map `VERUS_iter` to the range.
    fn find_for_ranges(&mut self, body: &Expr) -> HashMap<VarIdent, ForRange> {
        let mut decls: Vec<(VarIdent, Expr)> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
            if let ExprX::Block(stmts, _) = &e.x {
                for st in stmts.iter() {
                    if let crate::ast::StmtX::Decl { pattern, init: Some(init), .. } = &st.x {
                        if let crate::ast::PatternX::Var(b) = &pattern.x {
                            if let crate::ast::PlaceX::Temporary(ie) = &init.x {
                                decls.push((b.name.clone(), ie.clone()));
                            }
                        }
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        let mut inits: HashMap<VarIdent, (Expr, Expr)> = HashMap::new();
        for (x, ie) in decls.iter() {
            if &*x.0 != "VERUS_iter_init" {
                continue;
            }
            if let ExprX::Ctor(Dt::Path(p), _, binders, None) = &strip_wrappers(ie).x {
                let is_range = path_as_friendly_rust_name(p) == "core::ops::range::Range";
                let int_typ = matches!(&*ie.typ, TypX::Datatype(_, args, _)
                    if args.len() == 1 && matches!(&*args[0], TypX::Int(_)));
                let field = |n: &str| binders.iter().find(|b| &*b.name == n).map(|b| b.a.clone());
                if let (true, true, Some(s), Some(e)) =
                    (is_range, int_typ, field("start"), field("end"))
                {
                    inits.insert(x.clone(), (s, e));
                }
            }
        }
        // `VERUS_exec_iter = into_iter(VERUS_iter_init)`, `VERUS_iter = new(VERUS_exec_iter)`:
        // a generated local whose initializer reads exactly one ranged local is ranged too
        let mut ranged: HashMap<VarIdent, (Expr, Expr)> = inits;
        for (x, ie) in decls.iter() {
            if !matches!(x.0.as_str(), "VERUS_exec_iter" | "VERUS_iter") {
                continue;
            }
            let mut found: Vec<VarIdent> = Vec::new();
            crate::ast_visitor::expr_visitor_walk(ie, &mut |e: &Expr| {
                if let ExprX::Var(v) = &e.x {
                    if ranged.contains_key(v) {
                        found.push(v.clone());
                    }
                }
                if let Some(crate::ast::PlaceX::Local(v)) = expr_place(e).map(|p| &p.x) {
                    if ranged.contains_key(v) {
                        found.push(v.clone());
                    }
                }
                VisitorControlFlow::Recurse
            });
            found.dedup();
            if let [v] = &found[..] {
                let r = ranged[v].clone();
                ranged.insert(x.clone(), r);
            }
        }
        let mut out = HashMap::new();
        for (x, (s, e)) in ranged.iter() {
            if &*x.0 == "VERUS_iter" {
                let (start, end) = (self.term(s), self.term(e));
                let int = |t: &Term| match t {
                    Term::Int(n) => n.parse::<BigInt>().ok(),
                    _ => None,
                };
                // `start <= end` (the range yields `end - start` values, and its iterator's
                // `peek` at exhaustion is `end`): two constants, or a constant start of at most
                // 0 and an unsigned end
                let unsigned = matches!(
                    int_range(&e.typ),
                    Some(IntRange::U(_) | IntRange::USize | IntRange::Nat)
                );
                let start_le_end = match (int(&start), int(&end)) {
                    (Some(a), Some(b)) => a <= b,
                    (Some(a), None) => a <= BigInt::from(0) && unsigned,
                    _ => false,
                };
                out.insert(x.clone(), ForRange { start, end, start_le_end, iter: None });
            }
        }
        out
    }

    /// Whether the trait bounds of an axiom hold for its type parameters as bound in `map`: each is
    /// `Sized`, or has a non-generic impl for exactly these types
    fn bounds_hold(&self, bounds: &GenericBounds, map: &HashMap<Ident, Typ>) -> bool {
        self.bounds_hold_fuel(bounds, map, 8)
    }

    fn bounds_hold_fuel(
        &self,
        bounds: &GenericBounds,
        map: &HashMap<Ident, Typ>,
        fuel: u32,
    ) -> bool {
        bounds.iter().all(|b| match &**b {
            // (`Sized` holds for the types `typ_sized` shows; every type is `MetaSized` or
            // `PointeeSized`, as far as these bounds go)
            GenericBoundX::Trait(TraitId::Sizedness(crate::ast::Sizedness::Sized), typs) => {
                typs.len() == 1 && self.typ_sized(&subst_typ(&typs[0], map), 4)
            }
            GenericBoundX::Trait(TraitId::Sizedness(_), _) => true,
            GenericBoundX::Trait(TraitId::Path(tr), typs) => {
                let typs: Typs = Arc::new(typs.iter().map(|t| subst_typ(t, map)).collect());
                self.trait_holds(&path_as_friendly_rust_name(tr), &typs, fuel)
            }
            _ => false,
        })
    }

    /// Whether `t: Sized` is shown: a type of a fixed size (integers, references, pointers,
    /// `Box`, arrays, ..), a tuple of such, a datatype without a `sized_constraint` (or whose
    /// constraint is shown), or a type parameter of the current function that is `Sized`; not a
    /// slice, `str`, `dyn`, a projection or what is not known
    fn typ_sized(&self, t: &Typ, depth: u32) -> bool {
        if depth == 0 {
            return false;
        }
        match &**t {
            TypX::Bool
            | TypX::Int(_)
            | TypX::Real
            | TypX::Float(_)
            | TypX::SpecFn(..)
            | TypX::AnonymousClosure(..)
            | TypX::FnDef(..)
            | TypX::MutRef(_) => true,
            TypX::Decorate(
                TypDecoration::Ref
                | TypDecoration::Box
                | TypDecoration::Rc
                | TypDecoration::Arc
                | TypDecoration::ConstPtr
                | TypDecoration::Ghost,
                _,
                _,
            ) => true,
            TypX::Decorate(_, _, inner) | TypX::Boxed(inner) => self.typ_sized(inner, depth - 1),
            TypX::Primitive(Primitive::Array | Primitive::Ptr | Primitive::Global, _) => true,
            TypX::Datatype(Dt::Tuple(_), ts, _) => ts.iter().all(|t| self.typ_sized(t, depth - 1)),
            TypX::Datatype(dt, args, _) => match self.dts.get(dt) {
                Some(d) => match &d.x.sized_constraint {
                    None => true,
                    Some(c) => {
                        d.x.typ_params.len() == args.len() && {
                            let map: HashMap<Ident, Typ> =
                                d.x.typ_params
                                    .iter()
                                    .map(|(p, _)| p.clone())
                                    .zip(args.iter().cloned())
                                    .collect();
                            self.typ_sized(&subst_typ(c, &map), depth - 1)
                        }
                    }
                },
                None => false,
            },
            TypX::TypParam(p) => self.cur_sized.contains(p),
            _ => false,
        }
    }

    /// Whether `typs[0]: tr<typs[1..]>` holds: by a bound of the current function, by the
    /// language (`Copy` of primitive types, shared references, raw pointers, function items,
    /// tuples and arrays of `Copy` types, and closures that rustc found `Copy`), or by an impl
    /// whose bounds hold in turn
    fn trait_holds(&self, tr: &str, typs: &Typs, fuel: u32) -> bool {
        if fuel == 0 {
            return false;
        }
        let eq = |a: &Typs, b: &Typs| {
            a.len() == b.len()
                && a.iter().zip(b.iter()).all(|(x, y)| crate::ast_util::types_equal(x, y))
        };
        if self.cur_bounds.iter().any(|(p, args)| p == tr && eq(args, typs)) {
            return true;
        }
        if tr == COPY && typs.len() == 1 {
            let copy = |t: &Typ| self.trait_holds(tr, &Arc::new(vec![t.clone()]), fuel - 1);
            let builtin = match &*typs[0] {
                TypX::Bool | TypX::Int(_) | TypX::Float(_) | TypX::FnDef(..) => true,
                TypX::Decorate(TypDecoration::Ref | TypDecoration::ConstPtr, _, _) => true,
                TypX::Primitive(Primitive::Ptr | Primitive::Global, _) => true,
                TypX::Primitive(Primitive::Array, ts) => ts.first().is_some_and(|t| copy(t)),
                TypX::Datatype(Dt::Tuple(_), ts, _) => ts.iter().all(|t| copy(t)),
                TypX::AnonymousClosure(_, _, _, id) => self.copy_closures.contains(id),
                _ => false,
            };
            if builtin {
                return true;
            }
        }
        // a trait with an `external_trait_extension(TSpec via ..)`: vstd declares `trait TSpec: T`
        // (builtin_macros/src/syntax_trait.rs, `expand_extension_trait`), so an impl of `TSpec`
        // shows `T` (vstd states `impl StepSpec for u8`, ..; not through the blanket
        // `impl<A: T> TSpec for A`, which would need `T` itself)
        if let Some(t) = self.traits.get(tr) {
            let exts: Vec<String> =
                t.x.external_trait_extension
                    .iter()
                    .map(|(tspec, _)| path_as_friendly_rust_name(tspec))
                    .collect();
            if exts.iter().any(|ts| self.trait_holds(ts, typs, fuel - 1)) {
                return true;
            }
        }
        self.impls.iter().any(|i| {
            if i.trait_name != tr || i.trait_typ_args.len() != typs.len() {
                return false;
            }
            let mut map = HashMap::new();
            i.trait_typ_args
                .iter()
                .zip(typs.iter())
                .all(|(p, t)| match_typ(p, t, &i.typ_params, &mut map))
                && i.typ_params.iter().all(|p| map.contains_key(p))
                && self.bounds_hold_fuel(&i.typ_bounds, &map, fuel - 1)
        })
    }

    /// Whether the axioms show `g::<typs>()` to be `holds` (by an axiom with no requires)
    fn prop_holds(&self, g: &Fun, typs: &Typs, holds: bool) -> bool {
        self.facts.iter().any(|f| match &f.kind {
            FactKind::Prop { fun, typ_args, holds: h }
                if fun == g && *h == holds && f.requires.is_empty() =>
            {
                let mut map = HashMap::new();
                typ_args.len() == typs.len()
                    && typ_args
                        .iter()
                        .zip(typs.iter())
                        .all(|(p, t)| match_typ(p, t, &f.typ_params, &mut map))
                    && self.bounds_hold(&f.typ_bounds, &map)
            }
            _ => false,
        })
    }

    /// Bounds on `g::<typs>(..)` that the broadcast axioms state: the intersection of the facts
    /// whose type arguments match `typs`, whose trait bounds hold and whose requires the axioms
    /// show
    fn axiom_bound(&self, g: &Fun, typs: &Typs) -> (Option<i128>, Option<i128>) {
        let (mut lo, mut hi): (Option<i128>, Option<i128>) = (None, None);
        for f in self.facts.iter() {
            let FactKind::Value { fun, typ_args, lo: l, hi: h } = &f.kind else { continue };
            if fun != g || typ_args.len() != typs.len() {
                continue;
            }
            let mut map = HashMap::new();
            if !typ_args
                .iter()
                .zip(typs.iter())
                .all(|(p, t)| match_typ(p, t, &f.typ_params, &mut map))
                || !f.typ_params.iter().all(|p| map.contains_key(p))
                || !self.bounds_hold(&f.typ_bounds, &map)
            {
                continue;
            }
            let reqs_ok = f.requires.iter().all(|(r, typs, holds)| {
                let typs: Typs = Arc::new(typs.iter().map(|t| subst_typ(t, &map)).collect());
                self.prop_holds(r, &typs, *holds)
            });
            if !reqs_ok {
                continue;
            }
            let _ = &f.name;
            if let Some(l) = l {
                lo = Some(lo.map_or(*l, |x| x.max(*l)));
            }
            if let Some(h) = h {
                hi = Some(hi.map_or(*h, |x| x.min(*h)));
            }
        }
        (lo, hi)
    }

    /// Whether dropping a value of type `t` cannot deallocate: `!drop_may_deallocate::<t>()` by
    /// vstd's `axiom_copy_no_dealloc_drop` (a `Copy` type) or `axiom_no_dealloc_drop` (a
    /// `NoDeallocDrop` type), vstd/alloc_check.rs
    fn no_dealloc(&self, t: &Typ) -> bool {
        match &**t {
            // primitive integers, bool, char and floats are `Copy`; so are shared references and
            // raw pointers
            TypX::Int(_) | TypX::Bool | TypX::Float(_) => true,
            // the function requires `!drop_may_deallocate::<T>()`
            _ if self.cur_no_dealloc.iter().any(|u| crate::ast_util::types_equal(u, t)) => true,
            TypX::Decorate(TypDecoration::Ref | TypDecoration::ConstPtr, _, _) => true,
            TypX::Primitive(Primitive::Ptr | Primitive::Global, _) => true,
            // `()` is `NoDeallocDrop` (vstd/alloc_check.rs)
            TypX::Datatype(Dt::Tuple(0), _, _) => true,
            // `#[derive(Copy, ..)] pub struct Global;` (library/alloc/src/alloc.rs)
            TypX::Datatype(Dt::Path(p), _, _)
                if path_as_friendly_rust_name(p) == "alloc::alloc::Global" =>
            {
                true
            }
            _ => {
                let typs: Typs = Arc::new(vec![t.clone()]);
                self.trait_holds(COPY, &typs, 8) || self.trait_holds(NO_DEALLOC_DROP, &typs, 8)
            }
        }
    }

    /// Bounds `[lo, hi]` (hi None: none) on `drop_deallocations(v)` for a `v` of type `t`, from
    /// vstd's axioms (vstd/alloc_check.rs, `group_alloc_check_axioms`); None when they say
    /// nothing
    fn drop_bound(&self, t: &Typ) -> Option<(i128, Option<i128>)> {
        let add = |a: Option<i128>, b: Option<i128>| Some(a?.checked_add(b?)?);
        if self.no_dealloc(t) {
            // axiom_drop_deallocations_no_dealloc
            return Some((0, Some(0)));
        }
        match &**t {
            TypX::Decorate(TypDecoration::Box, alloc, inner) => {
                // axiom_drop_deallocations_box: drop_deallocations(*b) + box_block_deallocations
                // (1 when size_of::<T>() > 0), for an allocator whose drop cannot deallocate
                if let Some(a) = alloc {
                    if !self.no_dealloc(&a.allocator_typ) {
                        return None;
                    }
                }
                let (lo, hi) = self.drop_bound(inner)?;
                let nonzero = matches!(
                    &**inner,
                    TypX::Int(_)
                        | TypX::Bool
                        | TypX::Float(_)
                        | TypX::Decorate(TypDecoration::Box, ..)
                );
                let block_lo = if nonzero { 1 } else { 0 };
                Some((lo.checked_add(block_lo)?, add(hi, Some(1))))
            }
            TypX::Decorate(TypDecoration::Rc | TypDecoration::Arc, alloc, inner) => {
                // axiom_drop_deallocations_rc / _arc: <= 1 + drop_deallocations(*r)
                if let Some(a) = alloc {
                    if !self.no_dealloc(&a.allocator_typ) {
                        return None;
                    }
                }
                let (_, hi) = self.drop_bound(inner)?;
                Some((0, add(hi, Some(1))))
            }
            TypX::Datatype(Dt::Tuple(n @ (2 | 3)), args, _) if args.len() == *n => {
                // axiom_drop_deallocations_tuple2 / _tuple3
                let mut lo = 0i128;
                let mut hi = Some(0i128);
                for a in args.iter() {
                    let (l, h) = self.drop_bound(a)?;
                    lo = lo.checked_add(l)?;
                    hi = add(hi, h);
                }
                Some((lo, hi))
            }
            TypX::Datatype(Dt::Path(p), args, _) => {
                match (path_as_friendly_rust_name(p).as_str(), args.len()) {
                    // axiom_drop_deallocations_option: the contents' or 0
                    ("core::option::Option", 1) => Some((0, self.drop_bound(&args[0])?.1)),
                    // axiom_drop_deallocations_result: the contents' of either side
                    ("core::result::Result", 2) => {
                        let (l1, h1) = self.drop_bound(&args[0])?;
                        let (l2, h2) = self.drop_bound(&args[1])?;
                        let hi = match (h1, h2) {
                            (Some(a), Some(b)) => Some(a.max(b)),
                            _ => None,
                        };
                        Some((l1.min(l2), hi))
                    }
                    // axiom_drop_deallocations_string: <= 1
                    ("alloc::string::String", 0) => Some((0, Some(1))),
                    // axiom_drop_deallocations_vec (vstd/std_specs/vec.rs): for an allocator whose
                    // drop cannot deallocate, seq_drop_deallocations(v@) + (1 if it has a
                    // buffer, else 0); lemma_seq_drop_deallocations_no_dealloc: the first is 0 for
                    // elements whose drop cannot deallocate
                    ("alloc::vec::Vec", 2)
                        if self.no_dealloc(&args[1]) && self.no_dealloc(&args[0]) =>
                    {
                        Some((0, Some(1)))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether every call of the trait method `method` (friendly name) for the trait arguments
    /// `trait_typs` (`Self` first) counts 0 for `label` ("alloc" or "dealloc"): the impl for
    /// them (an impl whose bounds hold, without `requires`) states `allocates 0`
    /// (`deallocates 0`), or a vstd axiom bounds the call by 0 (`axiom_fbip_clone`, ..)
    fn method_counts_zero(&mut self, method_name: &str, trait_typs: &Typs, label: &str) -> bool {
        let funs: Vec<&'a Function> = self.funs.values().copied().collect();
        // an operator marker of the function being exported (`T: FipPartialEq`): the method's
        // calls at its type arguments allocate (deallocate) nothing, as the marker's
        // `call_allocates` bound states
        {
            use crate::alloc_check::{OpLevel, op_marker_covers_call};
            let level = if label == "alloc" { OpLevel::Fbip } else { OpLevel::Fip };
            for f in funs.iter() {
                if let FunctionKind::TraitMethodDecl { trait_path, .. } = &f.x.kind {
                    if fun_as_friendly_rust_name(&f.x.name) == method_name
                        && op_marker_covers_call(&self.cur_markers, trait_path, trait_typs, level)
                    {
                        return true;
                    }
                }
            }
        }
        for f in funs {
            let FunctionKind::TraitMethodImpl { method, trait_typ_args, .. } = &f.x.kind else {
                continue;
            };
            if fun_as_friendly_rust_name(method) != method_name
                || trait_typ_args.len() != trait_typs.len()
            {
                continue;
            }
            let mut map = HashMap::new();
            if !trait_typ_args
                .iter()
                .zip(trait_typs.iter())
                .all(|(p, t)| match_typ(p, t, &f.x.typ_params, &mut map))
                || !f.x.typ_params.iter().all(|p| map.contains_key(p))
                || !self.bounds_hold(&f.x.typ_bounds, &map)
                || !f.x.require.is_empty()
            {
                continue;
            }
            let spec = if label == "alloc" { &f.x.allocates } else { &f.x.deallocations };
            if spec.as_ref().and_then(const_int_expr) == Some(0) {
                return true;
            }
        }
        let m = self.axioms.iter().find_map(|a| {
            (fun_as_friendly_rust_name(&a.fun) == method_name).then(|| a.fun.clone())
        });
        if let Some(m) = m {
            return self
                .axiom_call_bounds(&m, trait_typs)
                .iter()
                .any(|b| b.label == label && b.hi == zero());
        }
        false
    }

    /// Bounds on the spec function `g(v)` for a `v` of type `t`
    fn value_bound(&self, g: &Fun, typs: &Typs) -> Option<ValueBound> {
        let (mut lo, mut hi) = self.axiom_bound(g, typs);
        // `drop_deallocations::<T>(v: T)`
        if fun_as_friendly_rust_name(g) == DROP_DEALLOCATIONS && typs.len() == 1 {
            if let Some((l, h)) = self.drop_bound(&typs[0]) {
                lo = Some(lo.map_or(l, |x| x.max(l)));
                hi = match (hi, h) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                };
            }
        }
        match (lo, hi) {
            (None, None) => None,
            (lo, hi) => {
                Some(ValueBound { lo: lo.map(|l| l.to_string()), hi: hi.map(|h| h.to_string()) })
            }
        }
    }

    /// The bounds of the spec applications (with arguments) in `callee`'s bounds and `requires`
    /// whose type arguments mention its type parameters, at a call with the type arguments
    /// `typs` (the application's identity is its function and type arguments, as text)
    /// (and, with `ensures`, in its `ensures`: where the call has a `result`, the caller reads
    /// them)
    fn instance_bounds(&mut self, callee: &Function, typs: &Typs, ensures: bool) -> Vec<AppBound> {
        let x = &callee.x;

        if typs.is_empty() || x.typ_params.len() != typs.len() {
            return vec![];
        }
        let map: HashMap<Ident, Typ> =
            x.typ_params.iter().cloned().zip(typs.iter().cloned()).collect();
        let mut out: Vec<AppBound> = Vec::new();
        // (the applications first: the bounds need `&mut self`)
        let mut apps: Vec<(Fun, Typs, bool)> = Vec::new();
        let ens: &[Expr] = if ensures { &x.ensure.0 } else { &[] };
        let exprs = x
            .allocates
            .iter()
            .chain(x.deallocations.iter())
            .chain(x.require.iter())
            .chain(ens.iter());
        for e in exprs {
            crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
                if let ExprX::Call { target: CallTarget::Fun(_, g, gtyps, ..), args, .. } = &e.x {
                    let spec = self.funs.get(g).is_some_and(|f| f.x.mode == Mode::Spec);

                    if spec && gtyps.iter().any(has_typ_param) {
                        let gtyps: Typs =
                            Arc::new(gtyps.iter().map(|t| subst_typ(t, &map)).collect());
                        apps.push((g.clone(), gtyps, !args.is_empty()));
                    }
                }
                VisitorControlFlow::Recurse
            });
        }
        for (g, gtyps, has_args) in apps {
            let bound = match (seq_sum_label(&g), has_args) {
                (Some((label, method)), _) => {
                    let tt = seq_sum_trait_typs(method, &gtyps);
                    self.method_counts_zero(method, &tt, label)
                        .then(|| ValueBound { lo: Some("0".into()), hi: Some("0".into()) })
                }
                (_, true) => self.value_bound(&g, &gtyps),
                // a boolean `g::<..>()` that the axioms decide (`ord_is_fbip::<T>()` for
                // `T: FbipOrd`): 1 for true, 0 for false
                (_, false) => {
                    if self.prop_holds(&g, &gtyps, true) {
                        Some(ValueBound { lo: Some("1".into()), hi: Some("1".into()) })
                    } else if self.prop_holds(&g, &gtyps, false) {
                        Some(ValueBound { lo: Some("0".into()), hi: Some("0".into()) })
                    } else {
                        // (an integer `g::<..>()` that the axioms give a value: `size_of`)
                        self.value_bound(&g, &gtyps)
                    }
                }
            };
            if let Some(bound) = bound {
                let b = AppBound {
                    fun: self.fun_id(&g),
                    typ_args: gtyps.iter().map(typ_str).collect(),
                    bound,
                };
                if !out.contains(&b) {
                    out.push(b);
                }
            }
        }
        out
    }

    /// Bounds `[lo, hi]` (hi None: none) on the reference count decrements of `Arc`s (`arc`) or
    /// of `Rc`s that dropping a value of type `t` performs: 1 for an `Rc` itself and, when it
    /// was the last reference, its contents' (so at most 1 + the contents'); the contents' for a
    /// `Box`, `Option`, `Result`, tuple or a datatype with known drop glue; 0 for a type whose
    /// drop cannot deallocate (an `Rc`'s drop can). None when unknown.
    fn rc_drop_bound(&self, arc: bool, t: &Typ, fuel: u32) -> Option<(i128, Option<i128>)> {
        if fuel == 0 {
            return None;
        }
        let add = |a: Option<i128>, b: Option<i128>| Some(a?.checked_add(b?)?);
        // (an allocator whose code is not std's runs in the drop: what it does is not known)
        if mentions_user_allocator(t, 8) {
            return None;
        }
        // (a drop that cannot deallocate may still drop an `Rc` that is not the last one, in a
        // `Drop::drop` that clones it first: only a drop that runs no such code is 0)
        if self.no_dealloc(t) && !self.drop_runs_code(t, 8) {
            return Some((0, Some(0)));
        }
        let rec = |t: &Typ| self.rc_drop_bound(arc, t, fuel - 1);
        match &**t {
            TypX::Decorate(
                d @ (TypDecoration::Rc | TypDecoration::Arc | TypDecoration::Box),
                a,
                inner,
            ) => {
                if let Some(a) = a {
                    if rec(&a.allocator_typ) != Some((0, Some(0))) {
                        return None;
                    }
                }
                let (lo, hi) = rec(inner)?;
                match d {
                    TypDecoration::Box => Some((lo, hi)),
                    // this pointer's own decrement, and the contents' when it was the last
                    _ if (*d == TypDecoration::Arc) == arc => Some((1, add(hi, Some(1)))),
                    _ => Some((0, hi)),
                }
            }
            // (no value at run time)
            TypX::Decorate(TypDecoration::Ghost | TypDecoration::Tracked, _, _) => {
                Some((0, Some(0)))
            }
            TypX::Decorate(TypDecoration::Ref | TypDecoration::ConstPtr, _, _) => {
                Some((0, Some(0)))
            }
            TypX::Datatype(Dt::Tuple(_), args, _) => {
                let mut lo = 0i128;
                let mut hi = Some(0i128);
                for a in args.iter() {
                    let (l, h) = rec(a)?;
                    lo = lo.checked_add(l)?;
                    hi = add(hi, h);
                }
                Some((lo, hi))
            }
            TypX::Datatype(dt @ Dt::Path(p), args, _) => {
                match (path_as_friendly_rust_name(p).as_str(), args.len()) {
                    ("core::option::Option", 1) => Some((0, rec(&args[0])?.1)),
                    ("core::result::Result", 2) => {
                        let (l1, h1) = rec(&args[0])?;
                        let (l2, h2) = rec(&args[1])?;
                        let hi = match (h1, h2) {
                            (Some(a), Some(b)) => Some(a.max(b)),
                            _ => None,
                        };
                        Some((l1.min(l2), hi))
                    }
                    // (a `String` is a `Vec<u8>`; library/alloc/src/string.rs)
                    ("alloc::string::String", 0) => Some((0, Some(0))),
                    // a vector drops its elements, as many as it holds
                    ("alloc::vec::Vec", 2) | ("alloc::collections::vec_deque::VecDeque", 2) => {
                        let elem = rec(&args[0])?;
                        let alloc = rec(&args[1])?;
                        if elem == (0, Some(0)) && alloc == (0, Some(0)) {
                            Some((0, Some(0)))
                        } else {
                            Some((0, None))
                        }
                    }
                    _ => {
                        // a datatype without a `Drop` impl: its fields' drops, those of the
                        // variant it holds (the least and the most over the variants)
                        let d = self.dts.get(dt)?;
                        // (an external or `external_body` datatype has no fields here, although
                        // its value has some that its drop drops)
                        if d.x.destructor
                            || d.x.typ_params.len() != args.len()
                            || matches!(d.x.transparency, crate::ast::DatatypeTransparency::Never)
                        {
                            return None;
                        }
                        let map: HashMap<Ident, Typ> =
                            d.x.typ_params
                                .iter()
                                .map(|(x, _)| x.clone())
                                .zip(args.iter().cloned())
                                .collect();
                        let mut out: Option<(i128, Option<i128>)> = None;
                        for v in d.x.variants.iter() {
                            let mut lo = 0i128;
                            let mut hi = Some(0i128);
                            for f in v.fields.iter() {
                                let (l, h) = rec(&subst_typ(&f.a.0, &map))?;
                                lo = lo.checked_add(l)?;
                                hi = add(hi, h);
                            }
                            out = Some(match out {
                                None => (lo, hi),
                                Some((l0, h0)) => (
                                    l0.min(lo),
                                    match (h0, hi) {
                                        (Some(a), Some(b)) => Some(a.max(b)),
                                        _ => None,
                                    },
                                ),
                            });
                        }
                        Some(out.unwrap_or((0, Some(0))))
                    }
                }
            }
            _ => None,
        }
    }

    /// The increments of the `Rc` and `Arc` clones that `vstd::cnt::clone_event` marks in a proof
    /// block (-V emit-cnt puts them there; format 1.2)
    fn clone_events(&mut self, e: &Expr, out: &mut Vec<Body>) {
        let event = crate::def::fn_cnt_clone_event();
        let mut found: Vec<bool> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
            if let ExprX::Call { target: CallTarget::Fun(_, fun, typs, ..), .. } = &e.x {
                if *fun == event {
                    match typs.first().map(|t| &**t) {
                        Some(TypX::Decorate(TypDecoration::Rc, ..)) => found.push(false),
                        Some(TypX::Decorate(TypDecoration::Arc, ..)) => found.push(true),
                        _ => {}
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        for arc in found {
            let label = if arc { "arc_dup" } else { "rc_dup" };
            out.push(Body::Charge {
                label: label.to_string(),
                amount: Some(Term::Int("1".to_string())),
                origin: "clone".to_string(),
            });
        }
    }

    /// The RC drop charges for the values whose `drop_deallocations` a deallocation charge
    /// sums (format 1.2)
    fn rc_drop_charges(&mut self, amount: &Expr, origin: &str, out: &mut Vec<Body>) {
        // (`if conds { drop_deallocations(v) } else { 0 }`, `mk_drop_charge`: the value is
        // dropped only where the conditions hold, a drop flag or the variant it is in)
        if let ExprX::If(cond, then, els) = &strip_wrappers(amount).x {
            let mut t = Vec::new();
            self.rc_drop_charges(then, origin, &mut t);
            let mut f = Vec::new();
            if let Some(els) = els {
                self.rc_drop_charges(els, origin, &mut f);
            }
            if !t.is_empty() || !f.is_empty() {
                let cond = self.term(cond);
                let els = if f.is_empty() { None } else { Some(Box::new(Self::seq(f))) };
                out.push(Body::If { cond, then: Box::new(Self::seq(t)), els });
            }
            return;
        }
        let mut dropped: Vec<Expr> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(amount, &mut |e: &Expr| {
            if let ExprX::Call { target: CallTarget::Fun(_, fun, ..), args, .. } = &e.x {
                if fun_as_friendly_rust_name(fun) == DROP_DEALLOCATIONS && args.len() == 1 {
                    dropped.push(args[0].clone());
                }
            }
            VisitorControlFlow::Recurse
        });
        for v in dropped.iter() {
            self.rc_drop_charge(&v.typ, Some(v), origin, out);
        }
    }

    /// Whether dropping a value of type `t` may run code other than std's and vstd's (whose drops
    /// only drop what the value holds): a `Drop::drop` of the crate or of another one, or one
    /// that is not seen (a type parameter, a `dyn` or opaque type, an external datatype's hidden
    /// fields, a closure's captures)
    fn drop_runs_code(&self, t: &Typ, fuel: u32) -> bool {
        if fuel == 0 {
            return true;
        }
        let rec = |t: &Typ| self.drop_runs_code(t, fuel - 1);
        let std_or_vstd = |k: &crate::ast::CrateId| match k {
            crate::ast::CrateId::Core | crate::ast::CrateId::Alloc | crate::ast::CrateId::Vstd => {
                true
            }
            crate::ast::CrateId::Id(n, _) => n.as_str() == "std",
            crate::ast::CrateId::Internal => false,
        };
        match &**t {
            TypX::Bool
            | TypX::Int(_)
            | TypX::Real
            | TypX::Float(_)
            | TypX::SpecFn(..)
            | TypX::FnDef(..)
            | TypX::ConstInt(_)
            | TypX::ConstBool(_)
            | TypX::TypeId
            | TypX::Air(_)
            | TypX::MutRef(_) => false,
            TypX::Decorate(
                TypDecoration::Ref | TypDecoration::ConstPtr | TypDecoration::Ghost,
                _,
                _,
            ) => false,
            // (the drop of a `Box`, `Rc` or `Arc` calls its allocator's `deallocate`: code that is
            // not std's where the allocator is not std's)
            TypX::Decorate(_, a, inner) => {
                a.as_ref()
                    .is_some_and(|a| !std_only_typ(&a.allocator_typ, 8) || rec(&a.allocator_typ))
                    || rec(inner)
            }
            TypX::Boxed(inner) => rec(inner),
            TypX::Primitive(Primitive::Ptr | Primitive::Global, _) => false,
            TypX::Primitive(_, args) => args.iter().any(|a| rec(a)),
            TypX::Datatype(Dt::Tuple(_), args, _) => args.iter().any(|a| rec(a)),
            TypX::Datatype(dt @ Dt::Path(p), args, _) => {
                if p.krate == crate::ast::CrateId::Vstd {
                    // (vstd's drops drop what the value holds: its type arguments)
                    return args.iter().any(|a| rec(a));
                }
                if std_or_vstd(&p.krate) {
                    // std's listed drops drop what the value holds (and call its allocator's
                    // `deallocate`); the others may call code of their type arguments
                    let name = path_as_friendly_rust_name(p);
                    return match std_drop_allocators(&name, args.len()) {
                        Some(pos) => {
                            pos.iter().any(|i| !std_only_typ(&args[*i], 8))
                                || args.iter().any(|a| rec(a))
                        }
                        None => args.iter().any(|a| !std_only_typ(a, 8)),
                    };
                }
                let Some(d) = self.dts.get(dt) else { return true };
                if d.x.destructor
                    || matches!(d.x.transparency, crate::ast::DatatypeTransparency::Never)
                    || d.x.typ_params.len() != args.len()
                {
                    return true;
                }
                let map: HashMap<Ident, Typ> =
                    d.x.typ_params
                        .iter()
                        .map(|(x, _)| x.clone())
                        .zip(args.iter().cloned())
                        .collect();
                // (every field: one with a `ghost` or `tracked` qualifier is there at run time too)
                d.x.variants.iter().any(|v| v.fields.iter().any(|f| rec(&subst_typ(&f.a.0, &map))))
            }
            // (a `Copy` type has no drop glue)
            TypX::TypParam(_) | TypX::Projection { .. } | TypX::PointeeMetadata(_) => {
                let typs: Typs = Arc::new(vec![t.clone()]);
                !self.trait_holds(COPY, &typs, 8)
            }
            TypX::AnonymousClosure(_, _, _, id) => !self.copy_closures.contains(id),
            TypX::Dyn(..) | TypX::Opaque { .. } => true,
        }
    }

    /// The RC drop charges for dropping a value of type `t` (`v`: its expression, if any)
    fn rc_drop_charge(&mut self, t: &Typ, v: Option<&Expr>, origin: &str, out: &mut Vec<Body>) {
        for (_, label, arc, dup) in RC_LABELS.iter() {
            if *dup {
                // (a `Drop::drop` may clone an `Rc` or an `Arc`: how often is not known)
                if self.drop_runs_code(t, 8) {
                    out.push(Body::Charge {
                        label: label.to_string(),
                        amount: None,
                        origin: origin.to_string(),
                    });
                }
                continue;
            }
            let bound = self.rc_drop_bound(*arc, t, 8);
            let amount = match bound {
                Some((0, Some(0))) => continue,
                Some((l, Some(h))) if l == h => Some(Term::Int(l.to_string())),
                _ => {
                    let arg = match v {
                        Some(v) => self.term(v),
                        None => Term::Opaque {
                            id: {
                                self.next_opaque += 1;
                                self.next_opaque - 1
                            },
                            free_vars: vec![],
                            site: Site { file: String::new(), line: 0, col: 0 },
                        },
                    };
                    let fun =
                        if *arc { "vstd::cnt::drop_arc_drops" } else { "vstd::cnt::drop_rc_drops" };
                    Some(Term::App {
                        fun: fun.to_string(),
                        args: vec![arg],
                        typ_args: vec![typ_str(t)],
                        bound: bound.map(|(l, h)| ValueBound {
                            lo: Some(l.to_string()),
                            hi: h.map(|h| h.to_string()),
                        }),
                    })
                }
            };
            out.push(Body::Charge { label: label.to_string(), amount, origin: origin.to_string() });
        }
    }

    /// The RC bounds of a function (format 1.2): the `vstd::cnt` markers in its `ensures`; for
    /// an external function without them, only `Rc`'s and `Arc`'s `clone`, which increments the
    /// count once (rust 1.100.0 library/alloc/src/rc.rs:2624-2627, `inc_strong`;
    /// library/alloc/src/sync.rs:2520-2532, `strong.fetch_add(1, ..)`). Verus does not check
    /// these counts; `verus-cnt` trusts them
    fn rc_rows(
        &mut self,
        f: &Function,
        external: bool,
    ) -> std::collections::BTreeMap<String, Interval> {
        let x = &f.x;
        let mut out = std::collections::BTreeMap::new();
        let mut cs = Vec::new();
        for e in x.ensure.0.iter() {
            conjuncts(e, &mut cs);
        }
        for c in cs {
            if let Some((label, lo, hi)) = counts_marker(c) {
                let lo = lo.map_or(zero(), |e| self.term(e));
                let hi = hi.map(|e| self.term(e));
                // (several markers of one label each hold: the row is their intersection)
                let i = match out.remove(label) {
                    None => Interval { lo, hi },
                    Some(Interval { lo: l0, hi: h0 }) => {
                        let le = |a: &Term, b: &Term| {
                            Box::new(Term::Le(Box::new(a.clone()), Box::new(b.clone())))
                        };
                        let lo =
                            Term::Ite(le(&l0, &lo), Box::new(lo.clone()), Box::new(l0.clone()));
                        let hi = match (h0, hi) {
                            (None, h) | (h, None) => h,
                            (Some(a), Some(b)) => Some(Term::Ite(
                                le(&a, &b),
                                Box::new(a.clone()),
                                Box::new(b.clone()),
                            )),
                        };
                        Interval { lo, hi }
                    }
                };
                out.insert(label.to_string(), i);
            }
        }
        if !out.is_empty() || !external {
            return out;
        }
        let exact =
            |n: i128| Interval { lo: Term::Int(n.to_string()), hi: Some(Term::Int(n.to_string())) };
        let clone_of = match &x.kind {
            FunctionKind::TraitMethodImpl { method, trait_typ_args, .. }
            | FunctionKind::ForeignTraitMethodImpl { method, trait_typ_args, .. }
                if fun_as_friendly_rust_name(method) == "core::clone::Clone::clone" =>
            {
                match trait_typ_args.first().map(|t| &**t) {
                    Some(TypX::Decorate(TypDecoration::Rc, ..)) => Some(false),
                    Some(TypX::Decorate(TypDecoration::Arc, ..)) => Some(true),
                    _ => None,
                }
            }
            _ => None,
        };
        // the other external functions state nothing: the backend takes their bounds from
        // declarations (trusted, outside this export) or takes them as unbounded
        if let Some(arc) = clone_of {
            for (_, label, a, dup) in RC_LABELS.iter() {
                out.insert(label.to_string(), exact(if *a == arc && *dup { 1 } else { 0 }));
            }
        }
        out
    }

    fn opaque(&mut self, e: &Expr) -> Term {
        let id = self.next_opaque;
        self.next_opaque += 1;
        Term::Opaque { id, free_vars: vars_of(e), site: site_of(&e.span) }
    }

    /// The `requires` conjuncts `forall|xs| call_<label>(<g::<typs>>, (xs,)) <= e` (a bound
    /// specification on a type parameter, `builtin_macros/src/bound_spec.rs`)
    fn method_bounds(&mut self, require: &[Expr]) -> Vec<MethodBound> {
        let mut cs = Vec::new();
        for e in require.iter() {
            conjuncts(e, &mut cs);
        }
        let mut out = Vec::new();
        for c in cs {
            let ExprX::Quant(q, binders, body) = &strip_wrappers(c).x else { continue };
            if q.quant != air::ast::Quant::Forall {
                continue;
            }
            // `call_<label>(g, (xs,)) <= e`, `call_<label>(g, (xs,)) == e` (or `e == ..`), and
            // `!g.allocates(xs)` / `!g.deallocates(xs)` (the call counts nothing: 0)
            let counter = |e: &Expr| match &strip_wrappers(e).x {
                ExprX::Call { target: CallTarget::BuiltinSpecFun(f, _, _), args, .. } => match f {
                    BuiltinSpecFun::ClosureAlloc => Some(("alloc", args.clone())),
                    BuiltinSpecFun::ClosureDeallocations => Some(("dealloc", args.clone())),
                    _ => None,
                },
                _ => None,
            };
            let (label, args, hi): (&str, Arc<Vec<Expr>>, Option<&Expr>) =
                match &strip_wrappers(body).x {
                    ExprX::Binary(BinaryOp::Inequality(InequalityOp::Le), lhs, rhs) => {
                        let Some((l, a)) = counter(lhs) else { continue };
                        (l, a, Some(rhs))
                    }
                    ExprX::Binary(BinaryOp::Eq(_), lhs, rhs) => {
                        match (counter(lhs), counter(rhs)) {
                            (Some((l, a)), None) => (l, a, Some(rhs)),
                            (None, Some((l, a))) => (l, a, Some(lhs)),
                            _ => continue,
                        }
                    }
                    ExprX::Unary(UnaryOp::Not, e1) => match &strip_wrappers(e1).x {
                        ExprX::Call {
                            target: CallTarget::BuiltinSpecFun(f, _, _), args, ..
                        } => match f {
                            BuiltinSpecFun::ClosureAllocates => ("alloc", args.clone(), None),
                            BuiltinSpecFun::ClosureDealloc => ("dealloc", args.clone(), None),
                            _ => continue,
                        },
                        _ => continue,
                    },
                    _ => continue,
                };
            let [g, tuple] = &args[..] else { continue };
            // a function by name (`T::clone`), or (format 2.6) a function-typed parameter, as
            // `param:` and its name
            let (fun_id, typ_args) = match &*crate::ast_util::undecorate_typ(&g.typ) {
                TypX::FnDef(fun, typs, _) => (self.fun_id(fun), typs.iter().map(typ_str).collect()),
                _ => match var_name(g) {
                    Some(x) if self.params.contains(&x) => (format!("param:{x}"), vec![]),
                    _ => continue,
                },
            };
            // the arguments are the quantified variables, in order
            let ExprX::Ctor(Dt::Tuple(_), _, fields, None) = &strip_wrappers(tuple).x else {
                continue;
            };
            let names: Vec<String> = binders.iter().map(|b| b.name.0.to_string()).collect();
            let arg_names: Vec<Option<String>> = fields.iter().map(|b| var_name(&b.a)).collect();
            if arg_names.len() != names.len()
                || arg_names.iter().zip(names.iter()).any(|(a, n)| a.as_ref() != Some(n))
            {
                continue;
            }
            out.push(MethodBound {
                fun: fun_id,
                typ_args,
                label: label.to_string(),
                params: names,
                hi: match hi {
                    Some(rhs) => self.term(rhs),
                    None => zero(),
                },
            });
        }
        out
    }

    /// Add to `cur_bounds` the supertrait bounds that its bounds imply (`T: FipClone` gives
    /// `T: FbipClone` and `T: Clone`)
    fn close_bounds_under_supertraits(&mut self) {
        let mut i = 0;
        while i < self.cur_bounds.len() && self.cur_bounds.len() < 256 {
            let (tr, args) = self.cur_bounds[i].clone();
            i += 1;
            let Some(t) = self.traits.get(&tr) else { continue };
            let mut names = vec![crate::def::trait_self_type_param()];
            names.extend(t.x.typ_params.iter().map(|(p, _)| p.clone()));
            if names.len() != args.len() {
                continue;
            }
            let map: HashMap<Ident, Typ> = names.into_iter().zip(args.iter().cloned()).collect();
            for b in t.x.typ_bounds.iter() {
                if let GenericBoundX::Trait(TraitId::Path(sup), typs) = &**b {
                    let typs: Typs = Arc::new(typs.iter().map(|t| subst_typ(t, &map)).collect());
                    let sup = path_as_friendly_rust_name(sup);
                    let known = self.cur_bounds.iter().any(|(p, a)| {
                        p == &sup
                            && a.len() == typs.len()
                            && a.iter()
                                .zip(typs.iter())
                                .all(|(x, y)| crate::ast_util::types_equal(x, y))
                    });
                    if !known {
                        self.cur_bounds.push((sup, typs));
                    }
                }
            }
        }
    }

    /// The bounds that the markers and vstd's axioms give the functions that the bounds of
    /// `callee::<typs>` count by name (`allocates call_allocations(T::max, (v1, v2))`), at the
    /// type arguments of this instance
    fn named_fn_bounds(&mut self, callee: &Fun, typs: &Typs) -> Vec<MethodBound> {
        let Some(f) = self.funs.get(callee).copied() else { return vec![] };
        if f.x.typ_params.len() != typs.len() {
            return vec![];
        }
        let map: HashMap<Ident, Typ> =
            f.x.typ_params.iter().cloned().zip(typs.iter().cloned()).collect();
        let mut found: Vec<(Fun, Typs, usize)> = Vec::new();
        for e in [&f.x.allocates, &f.x.deallocations, &f.x.deallocates].into_iter().flatten() {
            crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
                if let ExprX::Call { target: CallTarget::BuiltinSpecFun(b, _, _), args, .. } = &e.x
                {
                    if matches!(
                        b,
                        BuiltinSpecFun::ClosureAlloc
                            | BuiltinSpecFun::ClosureDeallocations
                            | BuiltinSpecFun::ClosureAllocates
                            | BuiltinSpecFun::ClosureDealloc
                    ) {
                        if let Some(TypX::FnDef(g, ts, _)) = args.first().map(|a| &*a.typ) {
                            let n = match args.get(1).map(|a| &a.x) {
                                Some(ExprX::Ctor(Dt::Tuple(_), _, binders, None)) => binders.len(),
                                _ => args.len() - 1,
                            };
                            let ts: Typs = Arc::new(
                                ts.iter().map(|t| crate::sst_util::subst_typ(&map, t)).collect(),
                            );
                            if !found.iter().any(|(g2, ts2, _)| {
                                g2 == g
                                    && ts2.len() == ts.len()
                                    && ts2
                                        .iter()
                                        .zip(ts.iter())
                                        .all(|(a, b)| crate::ast_util::types_equal(a, b))
                            }) {
                                found.push((g.clone(), ts, n));
                            }
                        }
                    }
                }
                VisitorControlFlow::Recurse
            });
        }
        let mut out = Vec::new();
        for (g, ts, n) in found {
            out.extend(self.marker_call_bounds(&g, &ts, n));
            out.extend(self.axiom_call_bounds(&g, &ts));
            out.extend(self.impl_call_bounds(&g, &ts, n));
        }
        out
    }

    /// The bounds that an operator marker gives a call of the trait method `fun::<typs>` with
    /// `n` arguments, as the alloc check counts it (`alloc_count_after_call`,
    /// `dealloc_count_after_call`): `T: FbipOp` makes its allocations 0, and `T: FipOp` also its
    /// deallocations
    fn marker_call_bounds(&mut self, fun: &Fun, typs: &Typs, n: usize) -> Vec<MethodBound> {
        use crate::alloc_check::{OpLevel, op_marker_covers_call};
        let Some(f) = self.funs.get(fun).copied() else { return vec![] };
        let crate::ast::FunctionKind::TraitMethodDecl { trait_path, .. } = &f.x.kind else {
            return vec![];
        };
        let mut out = Vec::new();
        for (label, level) in [("alloc", OpLevel::Fbip), ("dealloc", OpLevel::Fip)] {
            if op_marker_covers_call(&self.cur_markers, trait_path, typs, level) {
                out.push(MethodBound {
                    fun: self.fun_id(fun),
                    typ_args: typs.iter().map(typ_str).collect(),
                    label: label.to_string(),
                    params: (0..n).map(|i| format!("a{i}")).collect(),
                    hi: zero(),
                });
            }
        }
        out
    }

    /// The bounds that `self.axioms` give a call of `fun::<typs>`: those whose type parameters'
    /// bounds hold for the type arguments
    fn axiom_call_bounds(&mut self, fun: &Fun, typs: &Typs) -> Vec<MethodBound> {
        let mut found = Vec::new();
        for (i, ax) in self.axioms.iter().enumerate() {
            if &ax.fun != fun || ax.typs.len() != typs.len() {
                continue;
            }
            // the axiom's type arguments are its type parameters or types without them
            let mut map: HashMap<Ident, Typ> = HashMap::new();
            let mut ok = true;
            for (a, t) in ax.typs.iter().zip(typs.iter()) {
                match &**a {
                    TypX::TypParam(p) if ax.typ_params.contains(p) => match map.get(p) {
                        Some(prev) if !crate::ast_util::types_equal(prev, t) => ok = false,
                        _ => {
                            map.insert(p.clone(), t.clone());
                        }
                    },
                    _ if !has_typ_param(a) && crate::ast_util::types_equal(a, t) => {}
                    _ => ok = false,
                }
            }
            if ok
                && ax.typ_params.iter().all(|p| map.contains_key(p))
                && self.bounds_hold_fuel(&ax.bounds, &map, 8)
            {
                found.push((i, map));
            }
        }
        found
            .into_iter()
            .map(|(i, map)| {
                let (label, params, hi, fun, idents) = {
                    let ax = &self.axioms[i];
                    (ax.label, ax.params.clone(), ax.hi, ax.fun.clone(), ax.param_idents.clone())
                };
                // (the bound is the axiom's at this instance: its type parameters are this
                // call's type arguments; its terms in its own scope, as `impl_call_bounds`)
                let hi = subst_expr_typs(hi, &map);
                let saved = self.enter_scope(idents);
                let hi = self.term(&hi);
                self.leave_scope(saved);
                MethodBound {
                    fun: self.fun_id(&fun),
                    typ_args: typs.iter().map(typ_str).collect(),
                    label: label.to_string(),
                    params,
                    hi,
                }
            })
            .collect()
    }

    /// Verus's equation for the calls of a trait method impl (ast_simplify.rs, the FnDef
    /// `call_allocations` / `call_deallocations` axioms of a trait method impl; emitted, or
    /// omitted, as ast_to_sst_func.rs decides): `call_allocations(m::<τ>, args) == max(0,
    /// allocates)` (dealloc: `deallocations`, 0 for `fip`), unguarded by `requires`, at the
    /// type arguments `typs` of a call of the trait method `fun` with `n` arguments. Only where
    /// exactly one impl applies (its bounds shown by `bounds_hold`), and not for
    /// `alloc_unmodeled_bounds`, a bound on a trait unknown to Verus, or a `&mut` parameter.
    fn impl_call_bounds(&mut self, fun: &Fun, typs: &Typs, n: usize) -> Vec<MethodBound> {
        let Some(decl) = self.funs.get(fun).copied() else { return vec![] };
        if !matches!(decl.x.kind, FunctionKind::TraitMethodDecl { .. }) {
            return vec![];
        }
        let funs: Vec<&'a Function> = self.funs.values().copied().collect();
        let mut found: Vec<(&'a Function, HashMap<Ident, Typ>)> = Vec::new();
        for f in funs {
            let FunctionKind::TraitMethodImpl { method, trait_typ_args, .. } = &f.x.kind else {
                continue;
            };
            if method != fun || f.x.attrs.alloc_unmodeled_bounds {
                continue;
            }
            let declared = f.x.typ_bounds.iter().all(|b| match &**b {
                GenericBoundX::Trait(TraitId::Path(p), _) => {
                    self.traits.contains_key(&path_as_friendly_rust_name(p))
                }
                _ => true,
            });
            if !declared || f.x.params.iter().any(|p| is_mut_ref_typ(&p.x.typ)) {
                continue;
            }
            let pat =
                crate::traits::trait_method_impl_typ_args(decl, trait_typ_args, &f.x.typ_params);
            let mut map = HashMap::new();
            if pat.len() == typs.len()
                && pat
                    .iter()
                    .zip(typs.iter())
                    .all(|(p, t)| match_typ(p, t, &f.x.typ_params, &mut map))
                && f.x.typ_params.iter().all(|p| map.contains_key(p))
                && self.bounds_hold(&f.x.typ_bounds, &map)
            {
                found.push((f, map));
            }
        }
        let [(f, map)] = found.as_slice() else { return vec![] };
        let (f, map) = (*f, map.clone());
        // and no other impl of the trait matches these type arguments, whatever its bounds (an
        // impl without a function for the method, one outside `verus!` or `external`, one
        // skipped above): the one found is the one that runs only when it is the only candidate
        let FunctionKind::TraitMethodDecl { trait_path, .. } = &decl.x.kind else {
            return vec![];
        };
        let tr = path_as_friendly_rust_name(trait_path);
        let candidates = self
            .all_impls
            .iter()
            .filter(|i| {
                let mut m = HashMap::new();
                i.trait_name == tr
                    && i.trait_typ_args.len() <= typs.len()
                    && i.trait_typ_args
                        .iter()
                        .zip(typs.iter())
                        .all(|(p, t)| may_match_typ(p, t, &i.typ_params, &mut m))
            })
            .count();
        if candidates > 1 {
            return vec![];
        }
        let params: Vec<VarIdent> =
            f.x.params
                .iter()
                .filter(|p| !crate::def::is_dummy_param_name(&p.x.name))
                .map(|p| p.x.name.clone())
                .collect();
        if params.len() != n {
            return vec![];
        }
        let names: Vec<String> = params.iter().map(|x| x.0.to_string()).collect();
        // the impl's terms are read in their own scope: no flags, variant facts or stable set of
        // the caller, and its own parameters (not the caller's) are the `var`s that a `match`
        // keeps (`term`)
        let saved = self.enter_scope(params.into_iter().collect());
        // (the type map replaces a node that is itself a type parameter: the replacement is not
        // replaced again)
        let ft = |_: &mut (), t: &Typ| -> Result<Typ, crate::ast::VirErr> {
            Ok(match &**t {
                TypX::TypParam(x) => map.get(x).cloned().unwrap_or_else(|| t.clone()),
                _ => t.clone(),
            })
        };
        let mut out = Vec::new();
        for label in ["alloc", "dealloc"] {
            let e = if label == "alloc" {
                f.x.allocates.clone()
            } else if f.x.attrs.fip {
                None
            } else {
                f.x.deallocations.clone()
            };
            let hi = match e {
                None if label == "dealloc" && f.x.attrs.fip => zero(),
                None => continue,
                Some(e) => {
                    let e = crate::ast_visitor::map_expr_visitor_env(
                        &e,
                        &mut air::scope_map::ScopeMap::new(),
                        &mut (),
                        &|_, _, e| Ok(e.clone()),
                        &|_, _, s| Ok(vec![s.clone()]),
                        &ft,
                        &|_, _, p| Ok(p.clone()),
                        &|_, _, p| Ok(p.clone()),
                    )
                    .expect("map_expr_visitor_env");
                    match const_int_expr(&e) {
                        Some(k) => Term::Int(k.max(0).to_string()),
                        None => {
                            let t = self.term(&e);
                            Term::Ite(
                                Box::new(Term::Le(Box::new(zero()), Box::new(t.clone()))),
                                Box::new(t),
                                Box::new(zero()),
                            )
                        }
                    }
                }
            };
            out.push(MethodBound {
                fun: self.fun_id(fun),
                typ_args: typs.iter().map(typ_str).collect(),
                label: label.into(),
                params: names.clone(),
                hi,
            });
        }
        self.leave_scope(saved);
        out
    }

    /// Enter the scope of another function's terms (a callee's bounds, an axiom's): no flags,
    /// variant facts or stable set of the function being exported, and `params` its parameters
    fn enter_scope(&mut self, params: HashSet<VarIdent>) -> SavedScope {
        SavedScope {
            stable: self.stable.take(),
            flags: std::mem::take(&mut self.flags),
            vfacts: std::mem::take(&mut self.vfacts),
            params: std::mem::replace(&mut self.cur_param_idents, params),
        }
    }

    fn leave_scope(&mut self, s: SavedScope) {
        self.stable = s.stable;
        self.flags = s.flags;
        self.vfacts = s.vfacts;
        self.cur_param_idents = s.params;
    }

    /// (format 2.7) `arg_apps` of a call: for each argument that is a `core::fmt::Arguments`
    /// whose value `fmt_args_value` knows, `fmt_allocates(arg) == value`
    fn fmt_arg_apps(&mut self, args: &crate::ast::Exprs) -> Vec<ArgApp> {
        let fa = self.funs.keys().find(|k| {
            k.path.is_vstd_path()
                && fun_as_friendly_rust_name(k).ends_with("::std_specs::fmt::fmt_allocates")
        });
        let Some(fa) = fa.cloned() else { return vec![] };
        let mut out = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let is_arguments = match &*crate::ast_util::undecorate_typ(&a.typ) {
                TypX::Datatype(Dt::Path(p), _, _) => {
                    path_as_friendly_rust_name(p) == "core::fmt::Arguments"
                }
                _ => false,
            };
            if !is_arguments {
                continue;
            }
            if let Some(value) = self.fmt_args_value(a, &fa) {
                out.push(ArgApp { index: i, fun: self.fun_id(&fa), typ_args: vec![], value });
            }
        }
        out
    }

    /// The value of `fmt_allocates(a)` for the `Arguments` `a` that `format_args!` builds (seen
    /// through the `let`s of immutable locals that it binds, `resolve_value`):
    /// - `Arguments::from_str(..)` (`write!(f, "literal")`): its `ensures` give 0;
    /// - `Arguments::new(template, &args)` with a literal template and an array of
    ///   `rt::Argument::new_*(x)`: Verus assumes `fmt_allocates == sum_i count_i *
    ///   fmt_arg_allocates(args[i])` (`count_i` how often the template formats argument `i`,
    ///   ast_to_sst.rs `fmt_arguments_allocates_assume`), and each `new_*`'s `ensures` gives
    ///   `fmt_arg_allocates(arg)`: 0, or `call_allocations(<T as Tr>::fmt, (x, w))`, which is a
    ///   constant where the impl for `T` states one (`method_const_count`), else that count of
    ///   calls (with an opaque formatter `w`, as vstd's witness formatter).
    /// None where anything has another shape.
    fn fmt_args_value(&mut self, a: &Expr, fa: &Fun) -> Option<Term> {
        let mut env = HashMap::new();
        let v = resolve_value(a, &mut env, 32)?;
        let ExprX::Call { target: CallTarget::Fun(_, f, typs, ..), args: cargs, .. } = &v.x else {
            return None;
        };
        let callee = self.funs.get(f).copied()?;
        // (a) an `ensures fmt_allocates(ret) == 0`
        if ensures_app_of_ret(callee, fa).is_some_and(|r| const_int_expr(r) == Some(0)) {
            return Some(zero());
        }
        // (b) `Arguments::new`
        if !crate::alloc_check::is_fmt_arguments_new(f, callee, cargs.len(), typs.len()) {
            return None;
        }
        let ExprX::Const(Constant::ByteStr(bytes)) = &resolve_value(&cargs[0], &mut env, 32)?.x
        else {
            return None;
        };
        let m = match &*typs[1] {
            TypX::ConstInt(m) => usize::try_from(m).ok()?,
            _ => return None,
        };
        let counts = crate::alloc_check::fmt_template_counts(&bytes[..], m)?;
        let ExprX::ArrayLiteral(elems) = &resolve_value(&cargs[1], &mut env, 32)?.x else {
            return None;
        };
        if elems.len() != m || counts.len() != m {
            return None;
        }
        let faa = self
            .funs
            .keys()
            .find(|k| {
                k.path.is_vstd_path()
                    && fun_as_friendly_rust_name(k).ends_with("::std_specs::fmt::fmt_arg_allocates")
            })?
            .clone();
        let mut sum: Vec<Term> = Vec::new();
        for (el, count) in elems.iter().zip(counts.iter()) {
            if *count == 0 {
                continue;
            }
            let el = resolve_value(el, &mut HashMap::new(), 32)?;
            let ExprX::Call { target: CallTarget::Fun(_, g, gt, ..), args: gargs, .. } = &el.x
            else {
                return None;
            };
            let gf = self.funs.get(g).copied()?;
            if gf.x.typ_params.len() != gt.len() {
                return None;
            }
            let r = ensures_app_of_ret(gf, &faa)?;
            let c = if const_int_expr(r) == Some(0) {
                zero()
            } else {
                // `call_allocations(<T as Tr>::fmt, (x, w))`, `x` the parameter
                let ExprX::Call {
                    target: CallTarget::BuiltinSpecFun(BuiltinSpecFun::ClosureAlloc, _, _),
                    args: rargs,
                    ..
                } = &strip_wrappers(r).x
                else {
                    return None;
                };
                let [fnexpr, tuple] = &rargs[..] else { return None };
                let TypX::FnDef(method, ts, _) = &*crate::ast_util::undecorate_typ(&fnexpr.typ)
                else {
                    return None;
                };
                let ExprX::Ctor(Dt::Tuple(_), _, fields, None) = &strip_wrappers(tuple).x else {
                    return None;
                };
                let (Some(p0), [_, _], [x]) = (gf.x.params.first(), &fields[..], &gargs[..]) else {
                    return None;
                };
                if var_ident(&fields[0].a) != Some(&p0.x.name) {
                    return None;
                }
                let map: HashMap<Ident, Typ> =
                    gf.x.typ_params.iter().cloned().zip(gt.iter().cloned()).collect();
                let tt: Typs =
                    Arc::new(ts.iter().map(|t| crate::sst_util::subst_typ(&map, t)).collect());
                let name = fun_as_friendly_rust_name(method);
                match self.method_const_count(&name, &tt, "alloc") {
                    Some(k) => Term::Int(k.to_string()),
                    None => Term::CallCount {
                        label: "alloc".into(),
                        row: RowVar {
                            param: format!("fn:{}", self.fun_id(method)),
                            args: vec![
                                self.term(x),
                                Term::Opaque {
                                    id: {
                                        self.next_opaque += 1;
                                        self.next_opaque - 1
                                    },
                                    free_vars: vec![],
                                    site: site_of(&el.span),
                                },
                            ],
                            typ_args: tt.iter().map(typ_str).collect(),
                        },
                    },
                }
            };
            if c != zero() {
                sum.push(if *count == 1 {
                    c
                } else {
                    Term::Mul(Box::new(Term::Int(count.to_string())), Box::new(c))
                });
            }
        }
        Some(match sum.len() {
            0 => zero(),
            1 => sum.pop().unwrap(),
            _ => Term::Add(sum),
        })
    }

    /// The constant that every call of the trait method `method_name` (friendly name) for the
    /// trait arguments `trait_typs` counts for `label`: 0 where `method_counts_zero` shows it,
    /// or `max(0, c)` where the impl for them (bounds holding, no `requires`) states the constant
    /// `allocates c` (`deallocations c`): Verus's equation for the impl's calls is unguarded
    /// (ast_simplify.rs, the trait method impl's `call_allocations` axiom)
    fn method_const_count(
        &mut self,
        method_name: &str,
        trait_typs: &Typs,
        label: &str,
    ) -> Option<i128> {
        if self.method_counts_zero(method_name, trait_typs, label) {
            return Some(0);
        }
        let funs: Vec<&'a Function> = self.funs.values().copied().collect();
        let mut found: Vec<i128> = Vec::new();
        for f in funs {
            let FunctionKind::TraitMethodImpl { method, trait_typ_args, .. } = &f.x.kind else {
                continue;
            };
            if fun_as_friendly_rust_name(method) != method_name
                || trait_typ_args.len() != trait_typs.len()
                || f.x.attrs.alloc_unmodeled_bounds
            {
                continue;
            }
            let mut map = HashMap::new();
            if !trait_typ_args
                .iter()
                .zip(trait_typs.iter())
                .all(|(p, t)| match_typ(p, t, &f.x.typ_params, &mut map))
                || !f.x.typ_params.iter().all(|p| map.contains_key(p))
                || !self.bounds_hold(&f.x.typ_bounds, &map)
                || !f.x.require.is_empty()
            {
                continue;
            }
            let spec = if label == "alloc" { &f.x.allocates } else { &f.x.deallocations };
            match spec.as_ref().and_then(const_int_expr) {
                Some(c) => found.push(c.max(0)),
                None => return None,
            }
        }
        // (one impl applies to the types: coherence)
        match &found[..] {
            [c] => Some(*c),
            _ => None,
        }
    }

    fn row_var(&mut self, args: &[Expr]) -> Option<RowVar> {
        // `call_allocations(f, args)`: the args are one tuple expression, or several terms
        let first = args.first()?;
        let (f, typ_args) = match (&first.x, &*first.typ) {
            // a function by name: `fn:` and its id, with its type arguments
            (ExprX::ExecFnByName(_), TypX::FnDef(fun, typs, _)) => {
                (format!("fn:{}", self.fun_id(fun)), typs.iter().map(typ_str).collect())
            }
            _ => (var_name(first)?, vec![]),
        };
        let mut targs = Vec::new();
        for a in args.iter().skip(1) {
            match &a.x {
                ExprX::Ctor(Dt::Tuple(_), _, binders, None) => {
                    for b in binders.iter() {
                        targs.push(self.term(&b.a));
                    }
                }
                _ => targs.push(self.term(a)),
            }
        }
        Some(RowVar { param: f, args: targs, typ_args })
    }

    fn term(&mut self, e: &Expr) -> Term {
        if let Some(v) = var_ident(e).and_then(|x| self.exit_subst.get(x)) {
            return v.clone();
        }
        if let Some(v) = var_ident(e).and_then(|x| self.flags.get(x)) {
            return v.clone();
        }
        if let ExprX::UnaryOpr(UnaryOpr::IsVariant { datatype, variant }, e0) = &e.x {
            if let Some(v) = var_ident(e0)
                .and_then(|x| self.vfacts.get(&(x.clone(), variant_key(datatype, variant))))
            {
                return v.clone();
            }
            // `e0 is V`: the application `is_variant::<Dt::V>(e0)`, so that two tests of the same
            // value agree; of a datatype with two variants, the second is the negation of the
            // first (`is_some(o)` and `is_none(o)` are each other's negation)
            let variants = self.dts.get(datatype).map(|d| d.x.variants.clone());
            let (v, negate) = match variants.as_deref().map(|v| v.as_slice()) {
                Some([v0, v1]) if &v1.name == variant => (v0.name.clone(), true),
                _ => (variant.clone(), false),
            };
            let app = Term::App {
                fun: IS_VARIANT.to_string(),
                args: vec![self.term(e0)],
                typ_args: vec![variant_key(datatype, &v)],
                bound: None,
            };
            return if negate { Term::Not(Box::new(app)) } else { app };
        }
        match &e.x {
            ExprX::Const(Constant::Int(i)) => Term::Int(i.to_string()),
            ExprX::Const(Constant::Bool(b)) => Term::Bool(*b),
            // `old(x)` is the entry value
            ExprX::VarAt(x, _) => Term::Var(x.0.to_string()),
            // the referent of a `&mut` parameter at entry is `var x` (a `&mut` reference itself is
            // `opaque`, below): `*x` in `requires` and bounds, and a borrow `&mut *x` in a body
            // that is the first mention of `x`
            _ if self.stable.is_none() && entry_pointee(e).is_some() => {
                Term::Var(entry_pointee(e).unwrap().0.to_string())
            }
            _ if self.mut_entry.contains_key(&(Arc::as_ptr(e) as usize)) => {
                Term::Var(self.mut_entry[&(Arc::as_ptr(e) as usize)].clone())
            }
            _ if self.local_value.contains_key(&(Arc::as_ptr(e) as usize)) => {
                self.local_value[&(Arc::as_ptr(e) as usize)].clone()
            }
            _ if is_mut_ref_typ(&crate::ast_util::undecorate_typ(&e.typ))
                && var_name(e).is_some() =>
            {
                self.opaque(e)
            }
            _ if self
                .stable
                .as_ref()
                .is_some_and(|s| var_ident(e).is_none_or(|x| !s.contains(x)))
                && var_name(e).is_some() =>
            {
                self.opaque(e)
            }
            ExprX::Var(x) => Term::Var(x.0.to_string()),
            _ if var_name(e).is_some() => Term::Var(var_name(e).unwrap()),
            // a cast is the identity only when it keeps every value; otherwise it wraps
            ExprX::Unary(UnaryOp::Clip { range, .. }, e1) => {
                if clip_lossless(*range, e1, self.word_bits) {
                    self.term(e1)
                } else {
                    self.opaque(e)
                }
            }
            ExprX::Unary(UnaryOp::CoerceMode { .. } | UnaryOp::Trigger(_), e1)
            | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => self.term(e1),
            // wrapping arithmetic (spec `add(a, b)` and the like) is not the integers', unless
            // the result is in the range (`nat + nat`)
            ExprX::Binary(BinaryOp::Arith(op), _, _) if !arith_exact(op, e) => self.opaque(e),
            ExprX::Unary(UnaryOp::Not, e1) => Term::Not(Box::new(self.term(e1))),
            ExprX::Binary(op, e1, e2) => {
                let bin = |t1: Term, t2: Term| (Box::new(t1), Box::new(t2));
                match op {
                    BinaryOp::Arith(ArithOp::Add(_)) => {
                        let mut ts = Vec::new();
                        for t in [self.term(e1), self.term(e2)] {
                            match t {
                                Term::Add(more) => ts.extend(more),
                                t => ts.push(t),
                            }
                        }
                        Term::Add(ts)
                    }
                    BinaryOp::Arith(ArithOp::Sub(_)) => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Sub(a, b)
                    }
                    BinaryOp::Arith(ArithOp::Mul(_)) => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Mul(a, b)
                    }
                    BinaryOp::Eq(_) => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Eq(a, b)
                    }
                    BinaryOp::Ne => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Not(Box::new(Term::Eq(a, b)))
                    }
                    BinaryOp::Inequality(InequalityOp::Le) => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Le(a, b)
                    }
                    BinaryOp::Inequality(InequalityOp::Lt) => {
                        let (a, b) = bin(self.term(e1), self.term(e2));
                        Term::Lt(a, b)
                    }
                    BinaryOp::Inequality(InequalityOp::Ge) => {
                        let (a, b) = bin(self.term(e2), self.term(e1));
                        Term::Le(a, b)
                    }
                    BinaryOp::Inequality(InequalityOp::Gt) => {
                        let (a, b) = bin(self.term(e2), self.term(e1));
                        Term::Lt(a, b)
                    }
                    _ => self.opaque(e),
                }
            }
            ExprX::Logical(op, e1, e2) => {
                let (t1, t2) = (self.term(e1), self.term(e2));
                match op {
                    LogicalOp::And => Term::And(vec![t1, t2]),
                    LogicalOp::Or => Term::Or(vec![t1, t2]),
                    LogicalOp::Implies => Term::Implies(Box::new(t1), Box::new(t2)),
                }
            }
            ExprX::If(c, t, Some(f)) => {
                Term::Ite(Box::new(self.term(c)), Box::new(self.term(t)), Box::new(self.term(f)))
            }
            ExprX::Block(stmts, Some(tail)) if stmts.is_empty() => self.term(tail),
            // a `match`: one of its arms' values, each arm taken on a fresh opaque condition
            // (in order: `if c1 { a1 } else if c2 { a2 } else { an }`). The variables that the
            // patterns bind are `opaque` (only the parameters, and in a body the stable ones,
            // are `var`).
            ExprX::Match(_, arms, _) if !arms.is_empty() => {
                let saved = self.stable.clone();
                let only: HashSet<VarIdent> = match &self.stable {
                    Some(st) => st.clone(),
                    None => self.cur_param_idents.clone(),
                };
                self.stable = Some(only);
                let mut acc = self.term(&arms[arms.len() - 1].x.body);
                for arm in arms.iter().rev().skip(1) {
                    let c = self.opaque(e);
                    let t = self.term(&arm.x.body);
                    acc = Term::Ite(Box::new(c), Box::new(t), Box::new(acc));
                }
                self.stable = saved;
                acc
            }
            ExprX::Call { target: CallTarget::BuiltinSpecFun(f, _, _), args, .. } => {
                let rv = match f {
                    BuiltinSpecFun::ClosureAlloc
                    | BuiltinSpecFun::ClosureDeallocations
                    | BuiltinSpecFun::ClosureAllocates
                    | BuiltinSpecFun::ClosureDealloc => self.row_var(args),
                    _ => None,
                };
                match (f, rv) {
                    (BuiltinSpecFun::ClosureAlloc, Some(rv)) => {
                        Term::CallCount { label: "alloc".into(), row: rv }
                    }
                    (BuiltinSpecFun::ClosureDeallocations, Some(rv)) => {
                        Term::CallCount { label: "dealloc".into(), row: rv }
                    }
                    (BuiltinSpecFun::ClosureAllocates, Some(rv)) => {
                        Term::CallBound { label: "alloc".into(), row: rv }
                    }
                    (BuiltinSpecFun::ClosureDealloc, Some(rv)) => {
                        Term::CallBound { label: "dealloc".into(), row: rv }
                    }
                    _ => self.opaque(e),
                }
            }
            ExprX::Call { target: CallTarget::Fun(_, fun, typs, ..), args, .. }
                if self.funs.get(fun).map_or(false, |f| f.x.mode == Mode::Spec) =>
            {
                let typ_args = typs.iter().map(typ_str).collect();
                let fun_id = self.fun_id(fun);
                self.apps.insert(fun_id.clone(), fun.clone());
                let mut bound = if args.is_empty() && matches!(&*e.typ, TypX::Bool) {
                    None
                } else {
                    self.value_bound(fun, typs)
                };
                // (`seq_sum_label`: 0 when every call of the method counts 0)
                if let Some((label, method)) = seq_sum_label(fun) {
                    let tt = seq_sum_trait_typs(method, typs);
                    if self.method_counts_zero(method, &tt, label) {
                        bound = Some(ValueBound { lo: Some("0".into()), hi: Some("0".into()) });
                    }
                }
                // a value of an unsigned type (`nat`, `u64`, ..) is never negative
                if nonneg_typ(&e.typ) {
                    match &mut bound {
                        Some(b) => {
                            if b.lo.as_ref().map_or(true, |l| l.starts_with('-')) {
                                b.lo = Some("0".into());
                            }
                        }
                        None => bound = Some(ValueBound { lo: Some("0".into()), hi: None }),
                    }
                }
                let args = args.iter().map(|a| self.term(a)).collect();
                Term::App { fun: fun_id, args, typ_args, bound }
            }
            _ => self.opaque(e),
        }
    }

    /// Split an upper bound into a closed part and coefficients of row variables:
    /// `c0 + Σ ci * call_<label>(fi, argsi)` with no `call_*` term inside c0 or ci.
    fn split_bound(&self, label: &str, t: Term) -> (Term, Vec<OpenTerm>, Vec<Residual>) {
        fn has_call(t: &Term) -> bool {
            match t {
                Term::CallCount { .. } | Term::CallBound { .. } => true,
                Term::Int(_) | Term::Bool(_) | Term::Var(_) | Term::Opaque { .. } => false,
                Term::Add(ts) | Term::And(ts) | Term::Or(ts) => ts.iter().any(has_call),
                Term::Sub(a, b)
                | Term::Mul(a, b)
                | Term::Implies(a, b)
                | Term::Eq(a, b)
                | Term::Le(a, b)
                | Term::Lt(a, b) => has_call(a) || has_call(b),
                Term::Ite(a, b, c) => has_call(a) || has_call(b) || has_call(c),
                Term::Not(a) => has_call(a),
                Term::App { args, .. } => args.iter().any(has_call),
            }
        }
        if !has_call(&t) {
            return (t, vec![], vec![]);
        }
        let summands = match &t {
            Term::Add(ts) => ts.clone(),
            t => vec![t.clone()],
        };
        let mut closed = Vec::new();
        let mut open = Vec::new();
        for s in summands {
            let (coeff, var) = match &s {
                Term::CallCount { label: l, row: rv } if l == label => (Term::Int("1".into()), rv),
                Term::Mul(a, b) => match (&**a, &**b) {
                    (k, Term::CallCount { label: l, row: rv })
                    | (Term::CallCount { label: l, row: rv }, k)
                        if l == label && !has_call(k) =>
                    {
                        (k.clone(), rv)
                    }
                    _ if !has_call(&s) => {
                        closed.push(s.clone());
                        continue;
                    }
                    _ => return (t.clone(), vec![], vec![Residual { label: label.into(), hi: t }]),
                },
                s if !has_call(s) => {
                    closed.push(s.clone());
                    continue;
                }
                _ => return (t.clone(), vec![], vec![Residual { label: label.into(), hi: t }]),
            };
            open.push(OpenTerm {
                label: label.to_string(),
                var: var.clone(),
                coeff: Interval { lo: zero(), hi: Some(coeff) },
            });
        }
        let closed = match closed.len() {
            0 => zero(),
            1 => closed.pop().unwrap(),
            _ => Term::Add(closed),
        };
        (closed, open, vec![])
    }

    fn row(
        &mut self,
        allocates: &Option<Expr>,
        deallocations: &Option<Expr>,
        fip: bool,
        fip_strict: bool,
    ) -> Row {
        let mut open_additive = Vec::new();
        let mut residual = Vec::new();
        let mut hi_of = |this: &mut Self, label: &str, bound: &Option<Expr>| match bound {
            None => None,
            Some(e) => {
                let t = this.term(e);
                let (closed, open, res) = this.split_bound(label, t);
                open_additive.extend(open);
                residual.extend(res);
                Some(closed)
            }
        };
        let alloc_hi = hi_of(self, "alloc", allocates);
        let mut dealloc_hi = hi_of(self, "dealloc", deallocations);
        if fip {
            dealloc_hi = Some(zero());
        }
        Row {
            closed: [
                ("alloc".to_string(), Interval { lo: zero(), hi: alloc_hi }),
                ("dealloc".to_string(), Interval { lo: zero(), hi: dealloc_hi }),
            ]
            .into_iter()
            .collect(),
            stack: StackBound { hi: if fip_strict { Some("const".to_string()) } else { None } },
            open_additive,
            open_max: vec![],
            residual,
        }
    }

    /// The effects of the subexpressions of `e` (not `e` itself), in the order the visitor
    /// meets them, skipping the subexpressions in `skip` and spec/proof code
    fn children(&mut self, e: &Expr, skip: &[&Expr], out: &mut Vec<Body>) {
        let mut found: Vec<Expr> = Vec::new();
        let root = e.clone();
        // the `else` blocks of `let .. else` (which diverge): they run only where the pattern
        // does not match
        let mut let_elses: HashSet<usize> = HashSet::new();
        crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
            if let ExprX::Block(stmts, _) = &sub.x {
                for st in stmts.iter() {
                    if let crate::ast::StmtX::Decl { els: Some(els), .. } = &st.x {
                        let_elses.insert(Arc::as_ptr(els) as usize);
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
            if Arc::ptr_eq(sub, &root) {
                return VisitorControlFlow::Recurse;
            }
            if skip.iter().any(|s| Arc::ptr_eq(sub, s)) {
                return VisitorControlFlow::Return;
            }
            if let_elses.contains(&(Arc::as_ptr(sub) as usize)) {
                found.push(sub.clone());
                return VisitorControlFlow::Return;
            }
            if is_ghost(sub) {
                // (a proof block may mark a clone, `clone_events`)
                if matches!(&sub.x, ExprX::Ghost { .. }) {
                    found.push(sub.clone());
                }
                return VisitorControlFlow::Return;
            }
            if is_structured(sub) {
                found.push(sub.clone());
                return VisitorControlFlow::Return;
            }
            VisitorControlFlow::Recurse
        });
        for sub in found {
            if let_elses.contains(&(Arc::as_ptr(&sub) as usize)) {
                let before = (self.flags.clone(), self.vfacts.clone());
                let b = self.body(&sub);
                let after = self.take_known(before.clone());
                let cond = self.opaque(&sub);
                let known = if diverges(&b) {
                    before
                } else {
                    self.merge_known(&[(cond.clone(), after)], before)
                };
                (self.flags, self.vfacts) = known;
                out.push(Body::If { cond, then: Box::new(b), els: None });
            } else {
                self.effects(&sub, out);
            }
        }
    }

    fn seq(mut bodies: Vec<Body>) -> Body {
        if bodies.len() == 1 { bodies.pop().unwrap() } else { Body::Seq(bodies) }
    }

    fn body(&mut self, e: &Expr) -> Body {
        let mut out = Vec::new();
        self.effects(e, &mut out);
        Self::seq(out)
    }

    /// Append the effects of evaluating `e`
    fn effects(&mut self, e: &Expr, out: &mut Vec<Body>) {
        if let ExprX::Ghost { expr, .. } = &e.x {
            self.clone_events(expr, out);
        }
        if is_ghost(e) {
            return;
        }
        match &e.x {
            // (the right operand of `&&` and `||` runs only where the left one does not decide)
            ExprX::Logical(op, lhs, rhs) => {
                let c = |b: bool| e.new_x(ExprX::Const(Constant::Bool(b)));
                let as_if = match op {
                    crate::ast::LogicalOp::And => {
                        e.new_x(ExprX::If(lhs.clone(), rhs.clone(), Some(c(false))))
                    }
                    crate::ast::LogicalOp::Or => {
                        e.new_x(ExprX::If(lhs.clone(), c(true), Some(rhs.clone())))
                    }
                    crate::ast::LogicalOp::Implies => {
                        e.new_x(ExprX::If(lhs.clone(), rhs.clone(), Some(c(true))))
                    }
                };
                self.effects(&as_if, out);
            }
            ExprX::If(cond, then, els) => {
                let mut skip: Vec<&Expr> = vec![then];
                if let Some(els) = els {
                    skip.push(els);
                }
                self.children(e, &skip, out);
                let cond = self.term(cond);
                let before = (self.flags.clone(), self.vfacts.clone());
                let then = Box::new(self.body(then));
                let after_then = self.take_known(before);
                let els = els.as_ref().map(|els| Box::new(self.body(els)));
                let after_els = self.take_known((HashMap::new(), HashMap::new()));
                let known = match (diverges(&then), els.as_ref().is_some_and(|b| diverges(b))) {
                    (true, false) => after_els,
                    (false, true) => after_then,
                    _ => self.merge_known(&[(cond.clone(), after_then)], after_els),
                };
                (self.flags, self.vfacts) = known;
                out.push(Body::If { cond, then, els });
            }
            ExprX::Match(place, arms, _) => {
                let range = match &place.x {
                    crate::ast::PlaceX::Local(x) => self.for_ranges.get(x).cloned(),
                    _ => None,
                };
                if let Some(mut range) = range {
                    // (the `mut y` that the desugaring binds the iterator to)
                    if let Some(crate::ast::PatternX::Var(b)) = arms.first().map(|a| &a.x.pattern.x)
                    {
                        range.iter = Some(b.name.clone());
                    }
                    self.next_for_range = Some(range);
                }
                let skip: Vec<&Expr> = arms.iter().flat_map(|a| [&a.x.guard, &a.x.body]).collect();
                self.children(e, &skip, out);
                // a guard runs (at most once) where its arm's pattern matches and no earlier arm
                // is taken: its effects, under a condition that is not known
                for a in arms.iter() {
                    let before = (self.flags.clone(), self.vfacts.clone());
                    let g = self.body(&a.x.guard);
                    if matches!(&g, Body::Seq(v) if v.is_empty()) {
                        (self.flags, self.vfacts) = before;
                        continue;
                    }
                    let after = self.take_known(before.clone());
                    let cond = self.opaque(&a.x.guard);
                    let known = self.merge_known(&[(cond.clone(), after)], before);
                    (self.flags, self.vfacts) = known;
                    out.push(Body::If { cond, then: Box::new(g), els: None });
                }
                let before = (self.flags.clone(), self.vfacts.clone());
                let root = place_local(place).filter(|x| !self.no_vfacts.contains(*x)).cloned();
                // (the variants that an earlier arm without a guard takes whole)
                let mut excluded: HashSet<String> = HashSet::new();
                let mut done: Vec<(Arm, Known)> = Vec::new();
                for a in arms.iter() {
                    (self.flags, self.vfacts) = before.clone();
                    let pv = pat_variants(&a.x.pattern);
                    if let Some(x) = &root {
                        self.arm_vfacts(x, pv.as_ref(), &excluded);
                    }
                    if let Some((dt, vs, true)) = &pv {
                        if matches!(&a.x.guard.x, ExprX::Const(Constant::Bool(true))) {
                            excluded.extend(vs.iter().map(|v| variant_key(dt, v)));
                        }
                    }
                    let guard = self.term(&a.x.guard);
                    let body = self.body(&a.x.body);
                    let known = self.take_known((HashMap::new(), HashMap::new()));
                    done.push((Arm { guard, body, taken: None }, known));
                }
                // where the arms that fall through leave some flag differently, its value
                // after the `match` depends on the arm: the arms get conditions (`taken`), the
                // first `n - 1` of them fresh ones that exclude each other in order
                let live: Vec<usize> =
                    (0..done.len()).filter(|i| !diverges(&done[*i].0.body)).collect();
                let differ = live.windows(2).any(|w| done[w[0]].1 != done[w[1]].1);
                if differ && done.len() > 1 {
                    let mut earlier: Vec<Term> = Vec::new();
                    let n = done.len();
                    for (i, a) in arms.iter().enumerate() {
                        let mut cs: Vec<Term> =
                            earlier.iter().map(|t| Term::Not(Box::new(t.clone()))).collect();
                        if i + 1 < n {
                            let t = Term::Opaque {
                                id: {
                                    self.next_opaque += 1;
                                    self.next_opaque - 1
                                },
                                free_vars: vec!["match_arm".to_string()],
                                site: site_of(&a.x.body.span),
                            };
                            cs.push(t.clone());
                            earlier.push(t);
                        }
                        done[i].0.taken =
                            Some(if cs.len() == 1 { cs.pop().unwrap() } else { Term::And(cs) });
                    }
                }
                let known = match live.split_last() {
                    None => before,
                    Some((last, rest)) => {
                        let cases: Vec<(Term, Known)> = rest
                            .iter()
                            .map(|i| {
                                (
                                    done[*i].0.taken.clone().unwrap_or(Term::Bool(true)),
                                    done[*i].1.clone(),
                                )
                            })
                            .collect();
                        if differ {
                            self.merge_known(&cases, done[*last].1.clone())
                        } else {
                            done[*last].1.clone()
                        }
                    }
                };
                (self.flags, self.vfacts) = known;
                let arms = done.into_iter().map(|(a, _)| a).collect();
                out.push(Body::Match { arms });
            }
            ExprX::Loop {
                is_for_loop, label, cond, body, invs, decrease, loop_isolation, ..
            } => {
                // a `for` loop over `start..end` completes at most `end - start` iterations (if
                // `start <= end`, else none); the one that finds the iterator empty breaks
                let for_range = if *is_for_loop { self.next_for_range.take() } else { None };
                let mut iters = match for_range.clone() {
                    Some(ForRange { start, end, .. }) => Some(Interval {
                        lo: zero(),
                        hi: Some(Term::Ite(
                            Box::new(Term::Le(Box::new(start.clone()), Box::new(end.clone()))),
                            Box::new(Term::Sub(Box::new(end), Box::new(start))),
                            Box::new(zero()),
                        )),
                    }),
                    _ => None,
                };
                // a flag that the loop assigns has no known value in it (from the second
                // iteration on) or after it
                let assigned = flags_assigned_in(e);
                for x in assigned.iter() {
                    self.flags.remove(x);
                }
                self.vfacts.clear();
                // the bounds where the loop exits, read with what holds at every exit (a break,
                // or the condition): the facts at the top of an iteration, before the condition
                // and the body add their own. A `for` loop over `start..end` with
                // `start <= end` whose one exit is the `break` that finds the iterator empty:
                // there its pattern's variable (`peek(index)`) is `end`. (Without loop
                // isolation, Verus does not check the invariants at a `break`: sst_to_air.rs,
                // `is_air_break`; no bounds then.)
                let exit_bounds = if *loop_isolation {
                    let at_exit = for_range.as_ref().filter(|r| {
                        r.start_le_end
                            && r.iter.is_some()
                            && count_breaks_to(body, &label_str(label)) == 1
                            && !has_return(body)
                    });
                    self.exit_bounds(invs, at_exit)
                } else {
                    Vec::new()
                };
                // the condition is evaluated on every iteration
                let mut inner = Vec::new();
                if let Some(cond) = cond {
                    self.effects(cond, &mut inner);
                }
                // (the invariants hold before the condition is evaluated, so a bound read from
                // them does not count what the condition does: no bounds then)
                let exit_bounds =
                    if inner.iter().any(counts_something) { Vec::new() } else { exit_bounds };
                // `decreases d`, one integer: every iteration that completes (or continues)
                // checks `0 <= d < d at its start` (recursion.rs, `check_decrease`), so at most
                // `d0` complete (`d0` its value at entry). The evaluation of the condition that
                // ends the loop is one more start; it costs something only if the condition does.
                if iters.is_none() {
                    if let Some(d0) = self.decreases_at_entry.get(&(Arc::as_ptr(e) as usize)) {
                        let extra = if inner.is_empty() { 0 } else { 1 };
                        let k = |n: i64| Term::Int(n.to_string());
                        let d0 = d0.clone();
                        iters = Some(Interval {
                            lo: zero(),
                            hi: Some(Term::Ite(
                                Box::new(Term::Le(Box::new(zero()), Box::new(d0.clone()))),
                                Box::new(if extra == 0 {
                                    d0
                                } else {
                                    Term::Add(vec![d0, k(extra)])
                                }),
                                Box::new(k(extra)),
                            )),
                        });
                    }
                }
                self.effects(body, &mut inner);
                let source = if *is_for_loop {
                    "for"
                } else if cond.is_some() {
                    "while"
                } else {
                    "loop"
                };
                out.push(Body::Loop(Box::new(LoopRec {
                    source: source.to_string(),
                    label: label_str(label),
                    decreases: !decrease.is_empty(),
                    iters,
                    inv_mentions_counter: invs.iter().any(|inv| mentions_counter(&inv.inv)),
                    exit_bounds,
                    body: Self::seq(inner),
                })));
                for x in assigned.iter() {
                    self.flags.remove(x);
                }
                self.vfacts.clear();
            }
            ExprX::Call { target, args, .. } => {
                self.children(e, &[], out);
                match target {
                    CallTarget::Fun(kind, fun, typs, ..) => {
                        let mode = self.funs.get(fun).map(|f| f.x.mode);
                        let typ_args: Vec<String> = typs.iter().map(typ_str).collect();
                        let resolved_typ_args: Vec<String> = match kind {
                            CallTargetKind::DynamicResolved { typs, .. } => {
                                typs.iter().map(typ_str).collect()
                            }
                            _ => vec![],
                        };
                        if is_nonstatic_call(fun) {
                            let callee = match args.first().and_then(var_name) {
                                Some(x) if self.params.contains(&x) => Callee::Param(x),
                                Some(x) => Callee::Local(x),
                                None => Callee::Unknown,
                            };
                            let closure = match &callee {
                                Callee::Local(_) => args
                                    .first()
                                    .and_then(var_ident)
                                    .and_then(|x| self.local_closures.get(x).cloned()),
                                _ => None,
                            };
                            // the arguments as a row variable's (`row_var`): a tuple is its
                            // fields, so that `f(x)` matches `call_allocations(f, (x,))`
                            let mut call_args = Vec::new();
                            for a in args.iter().skip(1) {
                                match &a.x {
                                    ExprX::Ctor(Dt::Tuple(_), _, binders, None) => {
                                        for b in binders.iter() {
                                            call_args.push(self.arg(&b.a));
                                        }
                                    }
                                    _ => call_args.push(self.arg(a)),
                                }
                            }
                            let args = call_args;
                            out.push(Body::Call(Box::new(CallRec {
                                callee,
                                args,
                                typ_args: vec![],
                                resolved_typ_args: vec![],
                                app_bounds: vec![],
                                call_bounds: vec![],
                                closure,
                                arg_closures: vec![],
                                arg_apps: vec![],
                                result: None,
                                site: site_of(&e.span),
                                is_alloc_source: false,
                            })));
                        } else if mode == Some(Mode::Exec) || mode.is_none() {
                            let resolved = match kind {
                                CallTargetKind::DynamicResolved { resolved, .. } => {
                                    Some(self.fun_id(resolved))
                                }
                                _ => None,
                            };
                            let is_alloc_source = self.funs.get(fun).map_or(false, |f| {
                                f.x.attrs.allocator_runtime || f.x.attrs.encapsulates_alloc
                            });
                            self.called.insert(fun.clone());
                            if let CallTargetKind::DynamicResolved { resolved, .. } = kind {
                                self.called.insert(resolved.clone());
                            }
                            let result = self.call_results.get(&(Arc::as_ptr(e) as usize)).cloned();
                            let arg_apps = self.fmt_arg_apps(args);
                            let mut app_bounds = match self.funs.get(fun) {
                                Some(f) => self.instance_bounds(f, typs, result.is_some()),
                                None => vec![],
                            };
                            if let CallTargetKind::DynamicResolved { resolved, typs, .. } = kind {
                                if let Some(f) = self.funs.get(resolved) {
                                    for b in self.instance_bounds(f, typs, result.is_some()) {
                                        if !app_bounds.contains(&b) {
                                            app_bounds.push(b);
                                        }
                                    }
                                }
                            }
                            let mut call_bounds = self.axiom_call_bounds(fun, typs);
                            call_bounds.extend(self.marker_call_bounds(fun, typs, args.len()));
                            // (and those of the functions that the callee's bounds count by
                            // name, at this call's type arguments)
                            let mut named = vec![(fun.clone(), typs.clone())];
                            if let CallTargetKind::DynamicResolved { resolved, typs, .. } = kind {
                                named.push((resolved.clone(), typs.clone()));
                            }
                            for (g, ts) in named {
                                for b in self.named_fn_bounds(&g, &ts) {
                                    if !call_bounds.contains(&b) {
                                        call_bounds.push(b);
                                    }
                                }
                            }
                            let mut arg_closures: Vec<Option<String>> =
                                args.iter().map(|a| self.closure_arg(a)).collect();
                            if arg_closures.iter().all(|c| c.is_none()) {
                                arg_closures.clear();
                            }
                            let args = args.iter().map(|a| self.arg(a)).collect();
                            let call = Body::Call(Box::new(CallRec {
                                callee: Callee::Fun { id: self.fun_id(fun), resolved },
                                args,
                                typ_args,
                                resolved_typ_args,
                                app_bounds,
                                call_bounds,
                                closure: None,
                                arg_closures,
                                arg_apps,
                                result,
                                site: site_of(&e.span),
                                is_alloc_source,
                            }));
                            // calling an `async fn` makes a future and runs none of its body,
                            // which runs (once) where the future is awaited, perhaps elsewhere:
                            // here, at most the body's cost
                            let is_async =
                                |g: &Fun| self.funs.get(g).is_some_and(|f| f.x.attrs.is_async);
                            let async_callee = is_async(fun)
                                || matches!(kind, CallTargetKind::DynamicResolved { resolved, .. }
                                    if is_async(resolved));
                            if async_callee {
                                let cond = self.opaque(e);
                                out.push(Body::If { cond, then: Box::new(call), els: None });
                            } else {
                                out.push(call);
                            }
                            // (a std function at an allocator that is not std's runs its code:
                            // `Rc::<T, A>::clone` calls `A::clone`, library/alloc/src/rc.rs)
                            let user_alloc = typs.iter().any(|t| mentions_user_allocator(t, 8))
                                || matches!(kind, CallTargetKind::DynamicResolved { typs, .. }
                                    if typs.iter().any(|t| mentions_user_allocator(t, 8)));
                            if user_alloc && mode != Some(Mode::Spec) && mode != Some(Mode::Proof) {
                                for (_, label, _, _) in RC_LABELS.iter() {
                                    out.push(Body::Charge {
                                        label: label.to_string(),
                                        amount: None,
                                        origin: "allocator".to_string(),
                                    });
                                }
                            }
                        }
                    }
                    CallTarget::FnSpec(_)
                    | CallTarget::BuiltinSpecFun(..)
                    | CallTarget::AssumeExternal => {}
                }
            }
            // (awaiting a future runs what is left of it, not known here)
            ExprX::Await(_) => {
                self.children(e, &[], out);
                for label in ["alloc", "dealloc"].into_iter().chain(RC_LABELS.iter().map(|l| l.1)) {
                    out.push(Body::Charge {
                        label: label.to_string(),
                        amount: None,
                        origin: "await".to_string(),
                    });
                }
            }
            ExprX::ChargeDeallocations(amount) => {
                let t = Some(self.term(amount));
                out.push(Body::Charge {
                    label: "dealloc".to_string(),
                    amount: t,
                    origin: "implicit_drop".to_string(),
                });
                self.rc_drop_charges(amount, "implicit_drop", out);
            }
            _ if flag_assign(e).is_some() => {
                let (x, b) = flag_assign(e).unwrap();
                if self.cond_assigns.contains(&(Arc::as_ptr(e) as usize)) {
                    self.flags.remove(x);
                } else {
                    self.flags.insert(x.clone(), Term::Bool(b));
                }
            }
            ExprX::Assign { charge_drop, typ, place, .. } => {
                self.children(e, &[], out);
                self.forget_variants(place);
                if *charge_drop {
                    // (Verus charges `drop_deallocations::<typ>(old value)`: its bound for the
                    // type, of a value that is not named otherwise)
                    let drop_fun = crate::def::fn_drop_deallocations();
                    let typs: Typs = Arc::new(vec![typ.clone()]);
                    let bound = self.value_bound(&drop_fun, &typs);
                    let amount = match &bound {
                        Some(ValueBound { lo: Some(l), hi: Some(h) }) if l == h => {
                            Term::Int(l.clone())
                        }
                        _ => {
                            let fun_id = self.fun_id(&drop_fun);
                            self.apps.insert(fun_id.clone(), drop_fun.clone());
                            let id = self.next_opaque;
                            self.next_opaque += 1;
                            let old =
                                Term::Opaque { id, free_vars: vec![], site: site_of(&e.span) };
                            Term::App {
                                fun: fun_id,
                                args: vec![old],
                                typ_args: vec![typ_str(typ)],
                                bound,
                            }
                        }
                    };
                    out.push(Body::Charge {
                        label: "dealloc".to_string(),
                        amount: Some(amount),
                        origin: "assign_drop".to_string(),
                    });
                    self.rc_drop_charge(typ, None, "assign_drop", out);
                }
            }
            ExprX::BorrowMut(place)
            | ExprX::TwoPhaseBorrowMut(place)
            | ExprX::BorrowMutTracked(place)
            | ExprX::ImplicitReborrowOrSpecRead(place, ..) => {
                self.children(e, &[], out);
                self.forget_variants(place);
            }
            ExprX::Return(_) => {
                self.children(e, &[], out);
                out.push(Body::Return);
            }
            ExprX::BreakOrContinue { label, is_break, .. } => {
                self.children(e, &[], out);
                let label = Some(label_str(label));
                out.push(if *is_break { Body::Break(label) } else { Body::Continue(label) });
            }
            ExprX::NonSpecClosure {
                params,
                body,
                allocates,
                deallocations,
                fip,
                proof_fn_modes: None,
                ..
            } => {
                let site = site_of(&e.span);
                let id = self.closure_id(e);
                let called = called_vars(body);
                let param_names: HashSet<String> =
                    params.iter().map(|p| p.name.0.to_string()).collect();
                let mut captures: Vec<Capture> = vars_of(body)
                    .into_iter()
                    .filter(|x| !param_names.contains(x))
                    .filter(|x| self.params.contains(x) || self.callable.contains(x))
                    .map(|x| Capture { callable: self.callable.contains(&x), name: x })
                    .collect();
                captures.sort_by(|a, b| a.name.cmp(&b.name));
                let params_rec = params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| ParamRec {
                        name: p.name.0.to_string(),
                        index: i,
                        mode: "exec".to_string(),
                        typ: typ_str(&p.a),
                        callable: is_function_typ(&p.a) || called.contains(&*p.name.0),
                        grade: None,
                    })
                    .collect::<Vec<_>>();
                // the closure's row is about its own parameters' entry values
                let saved_stable = self.stable.take();
                let row = self.row(allocates, deallocations, *fip, false);
                self.stable = saved_stable;
                let saved_callable = self.callable.clone();
                for p in params_rec.iter().filter(|p| p.callable) {
                    self.callable.insert(p.name.clone());
                }
                let saved = (std::mem::take(&mut self.flags), std::mem::take(&mut self.vfacts));
                let body = self.body(body);
                (self.flags, self.vfacts) = saved;
                self.callable = saved_callable;
                self.closures.push(ClosureRec {
                    id: id.clone(),
                    params: params_rec,
                    captures,
                    row,
                    site,
                    body,
                });
                out.push(Body::Closure(id));
            }
            _ => self.children(e, &[], out),
        }
    }

    /// The known flags and variants now, which are replaced by `with`
    fn take_known(&mut self, with: Known) -> Known {
        let (f, v) = with;
        (std::mem::replace(&mut self.flags, f), std::mem::replace(&mut self.vfacts, v))
    }

    /// What is known after one of several cases: `if c1 { s1 } else if c2 { s2 } .. else
    /// { last }`. A value that one case knows and another does not is a fresh condition there.
    fn merge_known(&mut self, cases: &[(Term, Known)], last: Known) -> Known {
        fn merge<K: Clone + Eq + std::hash::Hash + std::fmt::Debug>(
            cases: Vec<(&Term, &HashMap<K, Term>)>,
            last: &HashMap<K, Term>,
            fresh: &mut dyn FnMut() -> Term,
        ) -> HashMap<K, Term> {
            let mut keys: Vec<&K> = last.keys().collect();
            for (_, s) in cases.iter() {
                keys.extend(s.keys());
            }
            // (in a fixed order, so that the fresh conditions' ids do not depend on the maps'
            // order: the same crate gives the same export)
            keys.sort_by_cached_key(|k| format!("{:?}", k));
            let mut out = HashMap::new();
            for k in keys {
                if out.contains_key(k) {
                    continue;
                }
                let mut v = last.get(k).cloned().unwrap_or_else(|| fresh());
                for (c, s) in cases.iter().rev() {
                    let a = s.get(k).cloned().unwrap_or_else(|| fresh());
                    v = bool_ite(c, &a, &v);
                }
                out.insert(k.clone(), v);
            }
            out
        }
        let next = &mut self.next_opaque;
        let mut fresh = || {
            *next += 1;
            Term::Opaque {
                id: *next - 1,
                free_vars: vec!["unknown".to_string()],
                site: Site { file: String::new(), line: 0, col: 0 },
            }
        };
        let flags = merge(cases.iter().map(|(c, k)| (c, &k.0)).collect(), &last.0, &mut fresh);
        let vfacts = merge(cases.iter().map(|(c, k)| (c, &k.1)).collect(), &last.1, &mut fresh);
        (flags, vfacts)
    }

    /// The variant facts on `x` in a `match` arm whose pattern takes the variants `pv` (None:
    /// any), after arms that take the `excluded` variants whole
    fn arm_vfacts(
        &mut self,
        x: &VarIdent,
        pv: Option<&(Dt, Vec<Ident>, bool)>,
        excluded: &HashSet<String>,
    ) {
        self.vfacts.retain(|(y, _), _| y != x);
        let dt = match (pv, excluded.iter().next()) {
            (Some((dt, _, _)), _) => dt.clone(),
            (None, Some(_)) => {
                // (the datatype of the excluded variants: their key's prefix)
                let Some(dt) = self
                    .dts
                    .keys()
                    .find(|dt| excluded.iter().all(|k| k.starts_with(&format!("{:?}::", dt))))
                else {
                    return;
                };
                dt.clone()
            }
            (None, None) => return,
        };
        let Some(d) = self.dts.get(&dt) else { return };
        let all: Vec<String> = d.x.variants.iter().map(|v| variant_key(&dt, &v.name)).collect();
        let taken: Vec<String> = match pv {
            Some((_, vs, _)) => vs.iter().map(|v| variant_key(&dt, v)).collect(),
            None => all.clone(),
        };
        let possible: Vec<&String> =
            all.iter().filter(|k| taken.contains(k) && !excluded.contains(*k)).collect();
        for k in all.iter() {
            let v = if !possible.contains(&k) {
                Some(false)
            } else if possible.len() == 1 {
                Some(true)
            } else {
                None
            };
            if let Some(v) = v {
                self.vfacts.insert((x.clone(), k.clone()), Term::Bool(v));
            }
        }
    }

    /// An assignment to, or a mutable borrow of, `place` (or of a part of it) may change the
    /// variant of the local that it is part of. (Not of another local: a local whose variant a
    /// `match` read cannot be changed through a mutable reference made before that read, since
    /// the read would end that borrow; and a temporary is no local of the source.)
    fn forget_variants(&mut self, place: &crate::ast::Place) {
        use crate::ast::PlaceX;
        let mut p = place;
        loop {
            match &p.x {
                PlaceX::Local(x) => {
                    self.vfacts.retain(|(y, _), _| y != x);
                    return;
                }
                PlaceX::WithExpr(_, q)
                | PlaceX::ModeUnwrap(q, _)
                | PlaceX::Field(_, q)
                | PlaceX::DerefMut(q)
                | PlaceX::Index(q, ..)
                | PlaceX::UserDefinedTypInvariantObligation(q, _) => p = q,
                PlaceX::Temporary(_) => return,
            }
        }
    }

    /// The id of the closure expression `e` (`ClosureRec.id`)
    fn closure_id(&self, e: &Expr) -> String {
        let site = site_of(&e.span);
        format!("{}@{}:{}:{}", self.cur, site.file, site.line, site.col)
    }

    /// `local_closures` for the body `e`: `let f = |..| ..;` with `f` not `mut`
    /// (format 2.7) `let x = f(..);` (an exec call, outside loops, closures and ghost code; `x`
    /// immutable, bound by value, of the call's type, not a `&mut` reference) where, on each path,
    /// the next mention of `x` is a mutable borrow `&mut x` (`v.push(1)`): at that borrow `x`
    /// holds the call's return value. That value becomes a fresh opaque `r`: the call's `result`,
    /// and the borrow's term.
    fn find_call_results(&mut self, body: &Expr) {
        let mut found: Vec<(usize, Vec<usize>, crate::messages::Span)> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
            if is_ghost(e) || matches!(&e.x, ExprX::Loop { .. } | ExprX::NonSpecClosure { .. }) {
                return VisitorControlFlow::Return;
            }
            let ExprX::Block(stmts, tail) = &e.x else { return VisitorControlFlow::Recurse };
            for (j, st) in stmts.iter().enumerate() {
                let crate::ast::StmtX::Decl { pattern, init: Some(init), els: None, .. } = &st.x
                else {
                    continue;
                };
                let crate::ast::PatternX::Var(b) = &pattern.x else { continue };
                if b.by_ref != crate::ast::ByRef::No
                    || is_mut_ref_typ(&crate::ast_util::undecorate_typ(&b.typ))
                {
                    continue;
                }
                let Some(ie) = decl_init_expr(init) else { continue };
                let call = strip_wrappers(&ie);
                let ExprX::Call { target: CallTarget::Fun(_, fun, ..), .. } = &call.x else {
                    continue;
                };
                if is_nonstatic_call(fun)
                    || self.funs.get(fun).map(|f| f.x.mode) != Some(Mode::Exec)
                    || !crate::ast_util::types_equal(&b.typ, &call.typ)
                {
                    continue;
                }
                let needle = format!("{:?}", b.name);
                let mut borrows = Vec::new();
                first_in_stmts(
                    &stmts[j + 1..],
                    tail.as_ref(),
                    &b.name,
                    &needle,
                    true,
                    &mut borrows,
                );
                if !borrows.is_empty() {
                    found.push((Arc::as_ptr(call) as usize, borrows, call.span.clone()));
                }
            }
            VisitorControlFlow::Recurse
        });
        for (call, borrows, span) in found {
            let r = Term::Opaque {
                id: {
                    self.next_opaque += 1;
                    self.next_opaque - 1
                },
                free_vars: vec![],
                site: site_of(&span),
            };
            for a in borrows {
                self.local_value.insert(a, r.clone());
            }
            self.call_results.insert(call, r);
        }
    }

    /// (format 2.7) The `ensures` conjuncts of `f` that mention its return value (none that
    /// mentions a `&mut` parameter or a counter; none whose term has an opaque, a call count or
    /// a call bound, whose meaning the caller's names could capture), with the return value's
    /// name; none where the return value is a `&mut` reference (`*ret` would be read as its
    /// referent) or the function is `async`
    fn ensures_on_ret(&mut self, f: &Function) -> (Vec<Term>, Option<String>) {
        let x = &f.x;
        if x.inner_ret.x.name != x.outer_ret.x.name
            || is_mut_ref_typ(&crate::ast_util::undecorate_typ(&x.inner_ret.x.typ))
        {
            return (vec![], None);
        }
        let ret = x.inner_ret.x.name.0.to_string();
        let muts: HashSet<String> = x
            .params
            .iter()
            .filter(|p| is_mut_ref_typ(&p.x.typ))
            .map(|p| p.x.name.0.to_string())
            .collect();
        let mut cs = Vec::new();
        for e in x.ensure.0.iter() {
            conjuncts(e, &mut cs);
        }
        let mut out = Vec::new();
        for c in cs {
            let vs = vars_of(c);
            if !vs.contains(&ret) || vs.iter().any(|v| muts.contains(v)) || mentions_counter(c) {
                continue;
            }
            let t = self.term(c);
            if !has_opaque_or_count(&t) && !out.contains(&t) {
                out.push(t);
            }
        }
        if out.is_empty() { (vec![], None) } else { (out, Some(ret)) }
    }

    fn find_local_closures(&mut self, e: &Expr) {
        let mut found: Vec<(VarIdent, String)> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
            if let ExprX::Block(stmts, _) = &e.x {
                for st in stmts.iter() {
                    let crate::ast::StmtX::Decl { pattern, init: Some(init), .. } = &st.x else {
                        continue;
                    };
                    let crate::ast::PatternX::Var(b) = &pattern.x else { continue };
                    // (resolution inference expands `Temporary(e)` into
                    // `WithExpr({ tmp = e; }, Local(tmp))`: the `e` assigned to `tmp`)
                    let ie = match &init.x {
                        crate::ast::PlaceX::Temporary(ie) => ie.clone(),
                        crate::ast::PlaceX::WithExpr(we, p) => {
                            let crate::ast::PlaceX::Local(tmp) = &p.x else { continue };
                            let mut rhs_found: Vec<Expr> = Vec::new();
                            crate::ast_visitor::expr_visitor_walk(we, &mut |e: &Expr| {
                                if let ExprX::Assign { place, rhs, op: None, .. } = &e.x {
                                    if matches!(&place.x, crate::ast::PlaceX::Local(x) if x == tmp)
                                    {
                                        rhs_found.push(rhs.clone());
                                    }
                                }
                                VisitorControlFlow::Recurse
                            });
                            match &rhs_found[..] {
                                [r] => r.clone(),
                                _ => continue,
                            }
                        }
                        _ => continue,
                    };
                    let ie = &ie;
                    let mut ie = strip_wrappers(ie);
                    // (`{ |..| .. }`)
                    while let ExprX::Block(ss, Some(tail)) = &ie.x {
                        if !ss.is_empty() {
                            break;
                        }
                        ie = strip_wrappers(tail);
                    }
                    if b.user_mut == Some(false)
                        && matches!(&ie.x, ExprX::NonSpecClosure { proof_fn_modes: None, .. })
                    {
                        found.push((b.name.clone(), self.closure_id(ie)));
                    }
                }
            }
            VisitorControlFlow::Recurse
        });
        self.local_closures = found.into_iter().collect();
    }

    /// The bounds on `allocated()` / `deallocated()` that a loop's `invariant` and `ensures`
    /// clauses (not `invariant_except_break`) state wherever it exits: a conjunct `c <= t`,
    /// `c < t`, `c == t`, `c >= t` or `c > t` (either way round). A bare local `x` as `t` is
    /// replaced by its own bound from another such conjunct (`c <= i`, `i <= n` gives `c <= n`).
    /// Other locals become opaque (`term` inside a body), which the backend cannot bound.
    fn exit_bounds(
        &mut self,
        invs: &crate::ast::LoopInvariants,
        at_exit: Option<&ForRange>,
    ) -> Vec<ExitBound> {
        use crate::ast::LoopInvariantKind;
        fn conjuncts(
            e: &Expr,
            at_exit: Option<&ForRange>,
            subst: &mut HashMap<VarIdent, Term>,
            out: &mut Vec<Expr>,
        ) {
            match &e.x {
                ExprX::Logical(crate::ast::LogicalOp::And, a, b) => {
                    conjuncts(a, at_exit, subst, out);
                    conjuncts(b, at_exit, subst, out);
                }
                // `{ let x = spec_unwrap_or(peek(&y.snapshot@, y.index@), ..); inv }`, as a `for`
                // loop wraps each of its invariants (x the loop's pattern, y the iterator): at
                // the exit where the iterator is exhausted, `x` is the range's end
                ExprX::Block(stmts, Some(tail))
                    if at_exit.is_some_and(|r| match &stmts[..] {
                        [st] => peek_binding(st, r.iter.as_ref().unwrap()).is_some(),
                        _ => false,
                    }) =>
                {
                    let r = at_exit.unwrap();
                    let x = peek_binding(&stmts[0], r.iter.as_ref().unwrap()).unwrap();
                    subst.insert(x.clone(), r.end.clone());
                    conjuncts(tail, at_exit, subst, out)
                }
                // `{ let x = ..; inv }`, as a `for` loop wraps each of its invariants (to bind the
                // loop's pattern), where `inv` does not mention `x`
                ExprX::Block(stmts, Some(tail))
                    if stmts.iter().all(|st| match &st.x {
                        crate::ast::StmtX::Decl { pattern, .. } => {
                            let pat = format!("{:?}", pattern);
                            !var_idents_of(tail).iter().any(|x| pat.contains(&format!("{:?}", x)))
                        }
                        _ => false,
                    }) =>
                {
                    conjuncts(tail, at_exit, subst, out)
                }
                _ => out.push(e.clone()),
            }
        }
        fn counter(e: &Expr) -> Option<&'static str> {
            match &e.x {
                ExprX::Call { target: CallTarget::BuiltinSpecFun(f, ..), .. } => match f {
                    BuiltinSpecFun::Allocated => Some("alloc"),
                    BuiltinSpecFun::Deallocated => Some("dealloc"),
                    _ => None,
                },
                ExprX::Unary(UnaryOp::Clip { range, .. }, e1)
                    if clip_lossless(*range, e1, None) =>
                {
                    counter(e1)
                }
                ExprX::Unary(UnaryOp::CoerceMode { .. }, e1)
                | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => counter(e1),
                _ => None,
            }
        }
        fn strip(e: &Expr) -> &Expr {
            match &e.x {
                ExprX::Unary(UnaryOp::Clip { range, .. }, e1)
                    if clip_lossless(*range, e1, None) =>
                {
                    strip(e1)
                }
                ExprX::Unary(UnaryOp::CoerceMode { .. }, e1)
                | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => strip(e1),
                _ => e,
            }
        }
        // `a op b` as (a, b, -1/0/+1 for <, ==, >, strict)
        #[derive(Clone, Copy, PartialEq)]
        enum Rel {
            Le,
            Lt,
            Eq,
            Ge,
            Gt,
        }
        fn rel(e: &Expr) -> Option<(&Expr, Rel, &Expr)> {
            match &e.x {
                ExprX::Binary(BinaryOp::Eq(_), a, b) => Some((a, Rel::Eq, b)),
                ExprX::Binary(BinaryOp::Inequality(op), a, b) => Some((
                    a,
                    match op {
                        InequalityOp::Le => Rel::Le,
                        InequalityOp::Lt => Rel::Lt,
                        InequalityOp::Ge => Rel::Ge,
                        InequalityOp::Gt => Rel::Gt,
                    },
                    b,
                )),
                _ => None,
            }
        }
        fn flip(r: Rel) -> Rel {
            match r {
                Rel::Le => Rel::Ge,
                Rel::Lt => Rel::Gt,
                Rel::Eq => Rel::Eq,
                Rel::Ge => Rel::Le,
                Rel::Gt => Rel::Lt,
            }
        }
        let mut cs = Vec::new();
        let mut subst = HashMap::new();
        for inv in invs.iter() {
            if inv.kind != LoopInvariantKind::InvariantExceptBreak {
                conjuncts(&inv.inv, at_exit, &mut subst, &mut cs);
            }
        }
        let saved_subst = std::mem::replace(&mut self.exit_subst, subst);
        // `x rel t` with `x` a local and no counter in `t`
        let local_bound = |x: &VarIdent, want: Rel| -> Option<(Expr, i64)> {
            cs.iter().find_map(|c| {
                let (a, r, b) = rel(c)?;
                let (r, t) = if var_ident(strip(a)) == Some(x) {
                    (r, b)
                } else if var_ident(strip(b)) == Some(x) {
                    (flip(r), a)
                } else {
                    return None;
                };
                if mentions_counter(t) {
                    return None;
                }
                match (want, r) {
                    (Rel::Le, Rel::Le | Rel::Eq) | (Rel::Ge, Rel::Ge | Rel::Eq) => {
                        Some((t.clone(), 0))
                    }
                    (Rel::Le, Rel::Lt) => Some((t.clone(), -1)),
                    (Rel::Ge, Rel::Gt) => Some((t.clone(), 1)),
                    _ => None,
                }
            })
        };
        let mut out: Vec<ExitBound> = Vec::new();
        for c in cs.iter() {
            let Some((a, r, b)) = rel(c) else { continue };
            let (label, r, t) = match (counter(a), counter(b)) {
                (Some(l), None) => (l, r, b),
                (None, Some(l)) => (l, flip(r), a),
                _ => continue,
            };
            if mentions_counter(t) || !is_int_typ(&t.typ) {
                continue;
            }
            let k = |n: i64| Term::Int(n.to_string());
            let plus = |t: Term, n: i64| if n == 0 { t } else { Term::Add(vec![t, k(n)]) };
            // the bound `t + d`, with a bare local replaced by its bound in direction `dir`
            let bound = |this: &mut Self, dir: Rel, d: i64| -> Term {
                let t0 = strip(t);
                if let Some(x) = var_ident(t0) {
                    if !this.stable.as_ref().is_some_and(|s| s.contains(x))
                        && !this.exit_subst.contains_key(x)
                    {
                        if let Some((u, e)) = local_bound(x, dir) {
                            return plus(this.term(&u), d + e);
                        }
                    }
                }
                plus(this.term(t), d)
            };
            let (lo, hi) = match r {
                Rel::Le => (None, Some(bound(self, Rel::Le, 0))),
                Rel::Lt => (None, Some(bound(self, Rel::Le, -1))),
                Rel::Eq => (Some(bound(self, Rel::Ge, 0)), Some(bound(self, Rel::Le, 0))),
                Rel::Ge => (Some(bound(self, Rel::Ge, 0)), None),
                Rel::Gt => (Some(bound(self, Rel::Ge, 1)), None),
            };
            out.push(ExitBound { label: label.to_string(), lo, hi });
        }
        self.exit_subst = saved_subst;
        out
    }

    /// `decreases_at_entry` for the body `e`: a loop that is a statement of a block, with one
    /// integer `decreases` whose locals are declared earlier in that block (`let mut i = init;`)
    /// and not mentioned between their declaration and the loop: the value of `decreases` with
    /// those locals replaced by their initial values
    fn find_decreases_at_entry(&mut self, e: &Expr) {
        let mut found: Vec<(usize, Expr)> = Vec::new();
        crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
            let ExprX::Block(stmts, tail) = &e.x else { return VisitorControlFlow::Recurse };
            // the loops that are statements of the block, or its tail
            let loops = stmts
                .iter()
                .enumerate()
                .filter_map(|(k, st)| match &st.x {
                    crate::ast::StmtX::Expr(le) => Some((k, le)),
                    _ => None,
                })
                .chain(tail.iter().map(|t| (stmts.len(), t)));
            for (k, le) in loops {
                let ExprX::Loop { decrease, .. } = &le.x else { continue };
                if decrease.len() != 1 || !is_int_typ(&decrease[0].typ) {
                    continue;
                }
                let mut d = decrease[0].clone();
                let mut ok = true;
                for x in var_idents_of(&d) {
                    // the latest declaration of `x` before the loop
                    let decl =
                        stmts[..k].iter().enumerate().rev().find_map(|(j, st)| match &st.x {
                            crate::ast::StmtX::Decl { pattern, init: Some(init), .. } => {
                                match (&pattern.x, &init.x) {
                                    (
                                        crate::ast::PatternX::Var(b),
                                        crate::ast::PlaceX::Temporary(ie),
                                    ) if b.name == x => Some((j, ie.clone())),
                                    _ => None,
                                }
                            }
                            _ => None,
                        });
                    let Some((j, init)) = decl else {
                        // (a parameter, which `term` reads as its entry value where it is
                        // stable)
                        continue;
                    };
                    let needle = format!("{:?}", x);
                    if stmts[j + 1..k].iter().any(|st| format!("{:?}", st).contains(&needle))
                        || format!("{:?}", init).contains(&needle)
                    {
                        ok = false;
                        break;
                    }
                    d = crate::ast_visitor::map_expr_visitor(&d, &|e: &Expr| {
                        Ok(match &e.x {
                            ExprX::Var(y) if *y == x => init.clone(),
                            _ if expr_place(e).is_some() && var_ident(e) == Some(&x) => {
                                init.clone()
                            }
                            _ => e.clone(),
                        })
                    })
                    .expect("the map does not fail");
                }
                if ok {
                    found.push((Arc::as_ptr(le) as usize, d));
                }
            }
            VisitorControlFlow::Recurse
        });
        self.decreases_at_entry = found.into_iter().map(|(k, d)| (k, self.term(&d))).collect();
    }

    /// The closure that the argument `a` is (a closure expression, or a local that always holds
    /// one), by its id
    fn closure_arg(&self, a: &Expr) -> Option<String> {
        let mut e = strip_wrappers(a);
        loop {
            match &e.x {
                ExprX::NonSpecClosure { proof_fn_modes: None, .. } => {
                    return Some(self.closure_id(e));
                }
                // a function item (`o.map(f)`): `fn:` and its id
                ExprX::ExecFnByName(fun) => return Some(format!("fn:{}", self.fun_id(fun))),
                ExprX::Block(ss, Some(t)) if ss.is_empty() => e = strip_wrappers(t),
                _ => match expr_place(e).map(|p| &p.x) {
                    Some(crate::ast::PlaceX::Temporary(t)) => e = strip_wrappers(t),
                    _ => return var_ident(e).and_then(|x| self.local_closures.get(x).cloned()),
                },
            }
        }
    }

    /// `t` is shown to have a value (format 2.7, `inputs_exist` and `returns`); `witnessed`
    /// says which type parameters are known to have one. False where not shown. With
    /// `returned` (`t` is what a function returns): a datatype whose variants are not visible
    /// has a value unless it is `Infallible` (a function that is specified to return one can
    /// return it).
    fn typ_inhabited(
        &self,
        t: &Typ,
        witnessed: &dyn Fn(&Ident) -> bool,
        returned: bool,
        depth: u32,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        let rec = |t: &Typ| self.typ_inhabited(t, witnessed, returned, depth - 1);
        match &**t {
            TypX::Bool
            | TypX::Int(_)
            | TypX::Real
            | TypX::Float(_)
            | TypX::SpecFn(..)
            | TypX::AnonymousClosure(..)
            | TypX::FnDef(..) => true,
            TypX::TypParam(x) => witnessed(x),
            // `!`
            TypX::Decorate(TypDecoration::Never, _, _) => false,
            // a spec value of any type exists (`arbitrary()`)
            TypX::Decorate(TypDecoration::Ghost, _, _) => true,
            TypX::Decorate(_, _, t) | TypX::Boxed(t) | TypX::MutRef(t) => rec(t),
            // `[T; 0]`, or `[T; n]` where `T` has a value
            TypX::Primitive(Primitive::Array, ts) => {
                ts.len() == 2
                    && (matches!(&*ts[1], TypX::ConstInt(n) if *n == BigInt::from(0))
                        || rec(&ts[0]))
            }
            // (`[T]` and `str` occur behind a reference: the empty slice; a null pointer)
            TypX::Primitive(Primitive::Slice | Primitive::StrSlice | Primitive::Ptr, _)
            | TypX::Primitive(Primitive::Global, _) => true,
            TypX::Datatype(Dt::Tuple(_), args, _) => args.iter().all(|a| rec(a)),
            TypX::Datatype(dt @ Dt::Path(p), args, _) => match self.dts.get(dt) {
                // (a value must satisfy the invariant, which may hold of none)
                Some(d) if d.x.user_defined_invariant_fn.is_some() => false,
                // (an `external_body` datatype has one variant without fields that stands for
                // what it hides, rust_to_vir_adts.rs: its variants are not visible)
                Some(d)
                    if !d.x.variants.is_empty()
                        && !matches!(d.x.transparency, crate::ast::DatatypeTransparency::Never) =>
                {
                    if d.x.typ_params.len() != args.len() {
                        return false;
                    }
                    let map: HashMap<Ident, Typ> =
                        d.x.typ_params
                            .iter()
                            .map(|(x, _)| x.clone())
                            .zip(args.iter().cloned())
                            .collect();
                    d.x.variants.iter().any(|v| {
                        v.fields.iter().all(|f| {
                            let (ft, mode, _) = &f.a;
                            *mode == Mode::Spec || rec(&subst_typ_params(ft, &map))
                        })
                    })
                }
                // a datatype whose variants are not visible (`external_body`, a type of another
                // crate): only the listed ones
                _ => {
                    let name = path_as_friendly_rust_name(p);
                    match OPAQUE_INHABITED.iter().find(|(n, _)| *n == name) {
                        Some((_, needs_args)) => !needs_args || args.iter().all(|a| rec(a)),
                        None => returned && name != "core::convert::Infallible",
                    }
                }
            },
            TypX::Dyn(..)
            | TypX::Opaque { .. }
            | TypX::Projection { .. }
            | TypX::PointeeMetadata(_)
            | TypX::TypeId
            | TypX::ConstInt(_)
            | TypX::ConstBool(_)
            | TypX::Air(_) => false,
        }
    }

    /// The type parameters that a value of an exec or tracked parameter of `f` shows to have a
    /// value: those that are the parameter's type behind references and boxes
    fn witnessed_typ_params(f: &Function) -> HashSet<Ident> {
        fn root(t: &Typ) -> Option<&Ident> {
            match &**t {
                TypX::TypParam(x) => Some(x),
                TypX::Decorate(
                    TypDecoration::Ref
                    | TypDecoration::Box
                    | TypDecoration::Rc
                    | TypDecoration::Arc
                    | TypDecoration::Tracked
                    | TypDecoration::AutoTrait(_),
                    _,
                    t,
                )
                | TypX::Boxed(t)
                | TypX::MutRef(t) => root(t),
                _ => None,
            }
        }
        f.x.params
            .iter()
            .filter(|p| p.x.mode != Mode::Spec)
            .filter_map(|p| root(&p.x.typ).cloned())
            .collect()
    }

    /// (format 2.7) Some input of `f` exists: no type parameter has a bound (so that `()` is a
    /// type argument for each), and each exec or tracked parameter's type has a value with
    /// those type arguments
    fn inputs_exist(&self, f: &Function) -> bool {
        // (an impl of a trait method has the method's `requires`, which its own `require` does
        // not list (well_formed.rs rejects one); they may hold for no input)
        let inherited = match &f.x.kind {
            FunctionKind::TraitMethodImpl { method, .. }
            | FunctionKind::ForeignTraitMethodImpl { method, .. } => {
                self.funs.get(method).map_or(true, |d| !d.x.require.is_empty())
            }
            _ => false,
        };
        !inherited
            && f.x.typ_bounds.is_empty()
            && f.x
                .params
                .iter()
                .filter(|p| p.x.mode != Mode::Spec)
                .all(|p| self.typ_inhabited(&p.x.typ, &|_| true, false, 6))
    }

    /// (format 2.7) For each function, whether every call of it whose inputs satisfy its
    /// `requires` has a run that returns normally (in Verus's model of the functions it calls),
    /// as far as shown; see `returns_local`. The greatest fixed point: a function that calls
    /// itself, or calls a function that calls it, returns where it terminates and the other
    /// functions it calls return.
    fn compute_returns(&mut self) {
        let mut local: Vec<(Fun, bool, Vec<Fun>)> = Vec::new();
        let mut drop_edges: Vec<(Fun, Fun)> = Vec::new();
        let funs: Vec<&'a Function> = self.funs.values().copied().collect();
        for f in funs {
            let (ok, mut deps, drop_deps) = self.returns_local(f);
            drop_edges.extend(drop_deps.iter().map(|d| (f.x.name.clone(), d.clone())));
            deps.extend(drop_deps);
            local.push((f.x.name.clone(), ok, deps));
        }
        let mut val: HashMap<Fun, bool> = local.iter().map(|(g, ok, _)| (g.clone(), *ok)).collect();
        // Verus checks that calls terminate (`decreases`), but not the drops that they run: a
        // function on a cycle of calls through a drop (a `Drop::drop` that makes and drops a
        // value of its type, or calls a function that does) may not return
        let edges: HashMap<&Fun, &Vec<Fun>> = local.iter().map(|(g, _, d)| (g, d)).collect();
        for (g, d) in drop_edges.iter() {
            let mut seen: HashSet<&Fun> = HashSet::new();
            let mut todo: Vec<&Fun> = vec![d];
            while let Some(h) = todo.pop() {
                if !seen.insert(h) {
                    continue;
                }
                if let Some(next) = edges.get(h) {
                    todo.extend(next.iter());
                }
            }
            // (the others on the cycle reach `g`: they become false below)
            if seen.contains(g) {
                val.insert(g.clone(), false);
            }
        }
        loop {
            let mut changed = false;
            for (g, _, deps) in local.iter() {
                if val[g] && deps.iter().any(|d| !val.get(d).copied().unwrap_or(false)) {
                    val.insert(g.clone(), false);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.returns_of = val;
    }

    /// Whether `f` returns (`compute_returns`) given that the functions it calls (the returned
    /// list) do:
    /// - an exec function that is checked to terminate, whose return type has a value (its type
    ///   parameters taken to have one: the call site's type is checked where it is called);
    /// - trusted (`external_body`, `assume_specification`, the allocator runtime; and vstd's
    ///   exec functions, whose bodies vstd's export leaves out: vstd is in the trusted base, and
    ///   their returning is not checked here): each `ensures` conjunct, also the trait method's
    ///   that it implements, mentions an output (the return value, the final value of a `&mut`
    ///   parameter). That such `ensures` hold of some output for every input that satisfies the
    ///   `requires` is the trust in the specification; one over the inputs only (`ensures
    ///   false`) may hold of none, and then no call returns. (A return type whose variants are
    ///   not visible, other than `Infallible`, is taken to have a value.)
    /// - with a body: every exec call in it (in its closures too) is of a function (the impl
    ///   that a trait method call resolves to) whose return type at the call has a value (the
    ///   function's type parameters having one only where a parameter's value shows it); no
    ///   call of a function value; no `await`. (Its loops terminate, and a `panic` `requires
    ///   false`.) The `Drop::drop`s that its drops may run return, and each is exported.
    /// - otherwise (an exec function of another crate, whose body is not exported): no.
    ///
    /// Returned: whether `f` returns where they do, the functions it calls, and the `Drop::drop`s
    /// that its drops may run (whose termination Verus does not check where they run)
    fn returns_local(&self, f: &'a Function) -> (bool, Vec<Fun>, Vec<Fun>) {
        let x = &f.x;
        if x.mode != Mode::Exec {
            return (true, vec![], vec![]);
        }
        if x.attrs.exec_allows_no_decreases_clause
            || x.attrs.exec_assume_termination
            || matches!(x.kind, FunctionKind::TraitMethodDecl { .. })
            || !self.typ_inhabited(&x.outer_ret.x.typ, &|_| true, true, 6)
        {
            return (false, vec![], vec![]);
        }
        // (vstd's exec functions, whose bodies its export leaves out, are taken as trusted: vstd
        // is part of the trusted base)
        let vstd_without_body =
            x.body.is_none() && fun_as_friendly_rust_name(&x.name).starts_with("vstd::");
        let trusted = x.attrs.is_external_body
            || x.proxy.is_some()
            || x.attrs.allocator_runtime
            || x.attrs.encapsulates_alloc
            || vstd_without_body;
        // (a trusted function outside vstd, such as an `external_body` function of the crate or
        // an `assume_specification` it states, may panic or loop where its spec says nothing:
        // Verus's `ensures` hold only where it returns. vstd's specifications of std state where a
        // function panics as a `requires`, and are part of the trusted base, as Verus's own
        // results are.)
        let in_vstd = fun_as_friendly_rust_name(&x.name).starts_with("vstd::")
            || x.proxy
                .as_ref()
                .is_some_and(|p| path_as_friendly_rust_name(&p.x).starts_with("vstd::"));
        if trusted && !in_vstd {
            return (false, vec![], vec![]);
        }
        if trusted {
            let mut ok = ensures_mention_outputs(f);
            if let FunctionKind::TraitMethodImpl { method, .. }
            | FunctionKind::ForeignTraitMethodImpl { method, .. } = &x.kind
            {
                ok = ok && self.funs.get(method).map_or(false, |d| ensures_mention_outputs(d));
            }
            return (ok, vec![], vec![]);
        }
        let Some(body) = &x.body else {
            return (false, vec![], vec![]);
        };
        let witnessed = Self::witnessed_typ_params(f);
        let mut ok = true;
        let mut deps = Vec::new();
        // the `Drop::drop`s that dropping the values here may run: of the types of the
        // parameters and of every expression (a local's type is that of its initializer)
        // (and the type arguments of calls: a generic callee may drop values of them)
        let mut dropped: Vec<Typ> = x.params.iter().map(|p| p.x.typ.clone()).collect();
        crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
            dropped.push(e.typ.clone());
            if let ExprX::Call { target: CallTarget::Fun(_, _, typs, ..), .. } = &e.x {
                dropped.extend(typs.iter().cloned());
            }
            VisitorControlFlow::Recurse
        });
        let mut drop_deps = Vec::new();
        if !self.drops_return_deps(&dropped, &mut drop_deps) {
            return (false, vec![], vec![]);
        }
        crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
            // (a loop whose termination is assumed may not end)
            if let ExprX::Loop { assume_termination: true, .. } = &e.x {
                ok = false;
            }
            // (an awaited future may never be ready)
            if let ExprX::Await(_) = &e.x {
                ok = false;
            }
            // a function item passed as a value (`o.map(f)`) may be called by what it is passed
            // to: it must return too
            if let ExprX::ExecFnByName(fun) = &e.x {
                match self.funs.get(fun) {
                    Some(g) if g.x.mode != Mode::Exec => {}
                    Some(g) if !matches!(g.x.kind, FunctionKind::TraitMethodDecl { .. }) => {
                        deps.push(fun.clone())
                    }
                    _ => ok = false,
                }
            }
            if let ExprX::Call { target: CallTarget::Fun(kind, fun, ..), .. } = &e.x {
                if is_nonstatic_call(fun) {
                    ok = false;
                    return VisitorControlFlow::Recurse;
                }
                match self.funs.get(fun).map(|g| g.x.mode) {
                    Some(Mode::Spec | Mode::Proof) => return VisitorControlFlow::Recurse,
                    Some(Mode::Exec) => {}
                    None => {
                        ok = false;
                        return VisitorControlFlow::Recurse;
                    }
                }
                let target = match kind {
                    CallTargetKind::DynamicResolved { resolved, .. } => resolved,
                    _ => fun,
                };
                deps.push(target.clone());
                // a std function (vstd's trusted specification) at a type argument whose code is
                // not std's may run that code (`Vec::<T>::clone` calls `T::clone`; `Rc::<T,
                // A>::clone` calls `A::clone`), which its specification does not describe
                let typs_of_call: Vec<&Typ> = match &e.x {
                    ExprX::Call { target: CallTarget::Fun(kind, _, typs, ..), .. } => {
                        let mut v: Vec<&Typ> = typs.iter().collect();
                        if let CallTargetKind::DynamicResolved { typs, .. } = kind {
                            v.extend(typs.iter());
                        }
                        v
                    }
                    _ => vec![],
                };
                let std_spec = self.funs.get(target).is_some_and(|g| {
                    g.x.body.is_none() || g.x.attrs.is_external_body || g.x.proxy.is_some()
                });
                if typs_of_call.iter().any(|t| mentions_user_allocator(t, 8))
                    || (std_spec && !typs_of_call.iter().all(|t| std_only_typ(t, 8)))
                {
                    ok = false;
                }
                if !self.typ_inhabited(&e.typ, &|t| witnessed.contains(t), true, 6) {
                    ok = false;
                }
            }
            VisitorControlFlow::Recurse
        });
        (ok, deps, drop_deps)
    }

    /// Add to `deps` the `Drop::drop` impls that dropping values of the types `typs` may run (a
    /// datatype's own, and those of its fields and type arguments); false where that is not
    /// known (a `dyn` value, a type parameter whose instance's `drop` may be any of them, an
    /// external datatype outside std and vstd, whose fields are hidden)
    fn drops_return_deps(&self, typs: &[Typ], deps: &mut Vec<Fun>) -> bool {
        let mut seen: HashSet<String> = HashSet::new();
        let mut todo: Vec<Typ> = typs.to_vec();
        let mut all_drops = false;
        while let Some(t) = todo.pop() {
            if seen.len() > 4096 {
                return false;
            }
            // (a type that grows as it is walked, a non-regular type `P<T>` with a field of type
            // `P<(T, T)>`, is not known: rustc rejects dropping it, E0320, so it is seen here
            // only where it is not dropped, in a `ManuallyDrop`)
            if typ_too_large(&t, 512) {
                return false;
            }
            if !seen.insert(format!("{:?}", t)) {
                continue;
            }
            // (an allocator that is not std's runs its code in the drop)
            if mentions_user_allocator(&t, 8) {
                return false;
            }
            match &*t {
                TypX::Bool | TypX::Int(_) | TypX::Real | TypX::Float(_) | TypX::SpecFn(..) => {}
                TypX::FnDef(..)
                | TypX::ConstInt(_)
                | TypX::ConstBool(_)
                | TypX::Air(_)
                | TypX::TypeId => {}
                // (a closure's captures are the types of expressions in it, also walked)
                TypX::AnonymousClosure(..) => {}
                TypX::Decorate(TypDecoration::Ghost | TypDecoration::Ref, _, _) => {}
                TypX::Decorate(_, a, inner) => {
                    if let Some(a) = a {
                        todo.push(a.allocator_typ.clone());
                    }
                    todo.push(inner.clone());
                }
                TypX::Boxed(inner) | TypX::MutRef(inner) => todo.push(inner.clone()),
                TypX::Primitive(_, args) => todo.extend(args.iter().cloned()),
                TypX::Datatype(Dt::Path(p), _, _) if std_no_drop_glue(p) => {}
                TypX::Datatype(dt, args, _) => {
                    todo.extend(args.iter().cloned());
                    if let Some(fs) = self.drop_fns.get(dt) {
                        deps.extend(fs.iter().cloned());
                    }
                    if let Dt::Path(p) = dt {
                        if let Some(d) = self.dts.get(dt) {
                            let std_or_vstd = matches!(
                                &p.krate,
                                crate::ast::CrateId::Core
                                    | crate::ast::CrateId::Alloc
                                    | crate::ast::CrateId::Vstd
                            ) || matches!(&p.krate, crate::ast::CrateId::Id(n, _) if n.as_str() == "std");
                            // (a `Drop::drop` that is not exported: outside `verus!`, or
                            // `#[verifier::external]`; it may not return)
                            if d.x.destructor && !std_or_vstd && !self.drop_fns.contains_key(dt) {
                                return false;
                            }
                            // (a std datatype whose drop may call its type arguments' code,
                            // `std_drop_allocators`)
                            if std_or_vstd
                                && p.krate != crate::ast::CrateId::Vstd
                                && std_drop_allocators(&path_as_friendly_rust_name(p), args.len())
                                    .is_none()
                                && !args.iter().all(|a| std_only_typ(a, 8))
                            {
                                return false;
                            }
                            if matches!(d.x.transparency, crate::ast::DatatypeTransparency::Never) {
                                // (std's and vstd's drop their type arguments, walked above)
                                if !std_or_vstd {
                                    return false;
                                }
                            } else if d.x.typ_params.len() == args.len() {
                                let map: HashMap<Ident, Typ> =
                                    d.x.typ_params
                                        .iter()
                                        .map(|(x, _)| x.clone())
                                        .zip(args.iter().cloned())
                                        .collect();
                                // (every field: one with a `ghost` or `tracked` qualifier is
                                // there at run time too)
                                for v in d.x.variants.iter() {
                                    for fl in v.fields.iter() {
                                        todo.push(subst_typ(&fl.a.0, &map));
                                    }
                                }
                            } else {
                                return false;
                            }
                        } else if !(matches!(
                            &p.krate,
                            crate::ast::CrateId::Core
                                | crate::ast::CrateId::Alloc
                                | crate::ast::CrateId::Vstd
                        ) || matches!(&p.krate, crate::ast::CrateId::Id(n, _) if n.as_str() == "std"))
                        {
                            return false;
                        }
                    }
                }
                // (an instance's `drop` may be any of them)
                TypX::TypParam(_) | TypX::Projection { .. } | TypX::PointeeMetadata(_) => {
                    all_drops = true
                }
                TypX::Dyn(..) | TypX::Opaque { .. } => return false,
            }
        }
        if all_drops {
            for fs in self.drop_fns.values() {
                deps.extend(fs.iter().cloned());
            }
        }
        true
    }

    fn arg(&mut self, a: &Expr) -> Arg {
        match var_name(a) {
            Some(x) if self.callable.contains(&x) => Arg::Graded(x),
            _ => Arg::Term(self.term(a)),
        }
    }

    fn function(&mut self, f: &Function, with_body: bool) -> FunctionRec {
        let x = &f.x;
        let id = self.fun_id(&x.name);
        let (kind, trait_method) = match &x.kind {
            FunctionKind::Static => ("static", None),
            FunctionKind::TraitMethodDecl { .. } => ("trait_method_decl", None),
            FunctionKind::TraitMethodImpl { method, .. } => {
                ("trait_method_impl", Some(self.fun_id(method)))
            }
            FunctionKind::ForeignTraitMethodImpl { method, .. } => {
                ("foreign_trait_method_impl", Some(self.fun_id(method)))
            }
        };
        let called = match &x.body {
            Some(b) => called_vars(b),
            None => HashSet::new(),
        };
        let params: Vec<ParamRec> = x
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| ParamRec {
                name: p.x.name.0.to_string(),
                index: i,
                mode: mode_str(p.x.mode),
                typ: typ_str(&p.x.typ),
                callable: p.x.mode == Mode::Exec
                    && (is_function_typ(&p.x.typ) || called.contains(&*p.x.name.0)),
                grade: None,
            })
            .collect();
        self.cur = id.clone();
        self.cur_param_idents = x.params.iter().map(|p| p.x.name.clone()).collect();
        self.cur_markers = crate::alloc_check::op_marker_bounds(&x.typ_bounds);
        self.cur_markers.extend(self.closed_markers.iter().cloned());
        self.cur_sized = x
            .typ_bounds
            .iter()
            .filter_map(|b| match &**b {
                GenericBoundX::Trait(TraitId::Sizedness(crate::ast::Sizedness::Sized), typs) => {
                    match typs.first().map(|t| &**t) {
                        Some(TypX::TypParam(p)) => Some(p.clone()),
                        _ => None,
                    }
                }
                _ => None,
            })
            .collect();
        self.cur_bounds = x
            .typ_bounds
            .iter()
            .filter_map(|b| match &**b {
                GenericBoundX::Trait(TraitId::Path(tr), typs) => {
                    Some((path_as_friendly_rust_name(tr), typs.clone()))
                }
                _ => None,
            })
            .collect();
        self.close_bounds_under_supertraits();
        self.cur_no_dealloc = {
            let mut cs = Vec::new();
            for e in x.require.iter() {
                conjuncts(e, &mut cs);
            }
            cs.into_iter()
                .filter_map(|c| match nullary_prop(c) {
                    Some((g, typs, false))
                        if fun_as_friendly_rust_name(&g) == DROP_MAY_DEALLOCATE
                            && typs.len() == 1 =>
                    {
                        Some(typs[0].clone())
                    }
                    _ => None,
                })
                .collect()
        };
        self.params = params.iter().map(|p| p.name.clone()).collect();
        self.callable = params.iter().filter(|p| p.callable).map(|p| p.name.clone()).collect();
        // locals called as function values are callable too
        self.callable.extend(called.iter().cloned());
        let mut row = self.row(&x.allocates, &x.deallocations, x.attrs.fip, x.attrs.fip_strict);
        row.closed.extend(self.rc_rows(f, !with_body));
        let requires = x.require.iter().map(|e| self.term(e)).collect();
        let inputs_exist = self.inputs_exist(f);
        let (ensures, ret) = self.ensures_on_ret(f);
        let method_bounds = self.method_bounds(&x.require);
        let may = May {
            alloc: x.allocates_cond.as_ref().map(|e| self.term(e)),
            dealloc: x.deallocates.as_ref().map(|e| self.term(e)),
        };
        // a trait method impl takes its unwind spec from the trait's declaration
        let unwind_spec = match &x.kind {
            FunctionKind::TraitMethodImpl { method, .. } => match self.funs.get(method) {
                Some(decl) if !matches!(decl.x.kind, FunctionKind::TraitMethodImpl { .. }) => {
                    decl.x.unwind_spec_or_default()
                }
                _ => UnwindSpec::MayUnwind,
            },
            _ => x.unwind_spec_or_default(),
        };
        let unwind = match unwind_spec {
            UnwindSpec::MayUnwind => Unwind { kind: "may".to_string(), cond: None },
            UnwindSpec::NoUnwind => Unwind { kind: "no_unwind".to_string(), cond: None },
            UnwindSpec::NoUnwindWhen(c) => {
                Unwind { kind: "no_unwind_when".to_string(), cond: Some(self.term(&c)) }
            }
        };
        let skip_body = x.attrs.allocator_runtime || x.attrs.encapsulates_alloc;
        let stable = x
            .params
            .iter()
            .filter(|p| !p.x.user_mut && !is_mut_ref_typ(&p.x.typ))
            .map(|p| p.x.name.clone())
            .collect();
        self.stable = Some(stable);
        self.for_ranges = match &x.body {
            Some(b) if with_body && !skip_body => self.find_for_ranges(b),
            _ => HashMap::new(),
        };
        let body = match &x.body {
            Some(b) if with_body && !skip_body => {
                self.find_local_closures(b);
                self.find_decreases_at_entry(b);
                self.mut_entry.clear();
                self.call_results.clear();
                self.local_value.clear();
                self.find_call_results(b);
                for p in x.params.iter().filter(|p| is_mut_ref_typ(&p.x.typ)) {
                    let needle = format!("{:?}", p.x.name);
                    let mut found = Vec::new();
                    first_mut_borrows(b, &p.x.name, &needle, false, &mut found);
                    for a in found {
                        self.mut_entry.insert(a, p.x.name.0.to_string());
                    }
                }
                self.flags.clear();
                self.vfacts.clear();
                self.cond_assigns = cond_flag_assigns(b);
                self.no_vfacts = closure_vars(b);
                let body = self.body(b);
                self.flags.clear();
                self.vfacts.clear();
                Some(body)
            }
            _ => None,
        };
        self.stable = None;
        self.mut_entry.clear();
        self.call_results.clear();
        self.local_value.clear();
        FunctionRec {
            id,
            rust_path: x.attrs.rust_path.clone(),
            kind: kind.to_string(),
            trait_method,
            mode: mode_str(x.mode),
            attrs: Attrs {
                fip: x.attrs.fip,
                fip_strict: x.attrs.fip_strict,
                allocator_runtime: x.attrs.allocator_runtime,
                encapsulates_alloc: x.attrs.encapsulates_alloc,
                alloc_checked_crate: x.attrs.alloc_checked_crate,
                alloc_unmodeled_bounds: x.attrs.alloc_unmodeled_bounds,
                trusted_only: x.attrs.trusted_only,
                external_body: x.body.is_none() && matches!(x.kind, FunctionKind::Static),
            },
            params,
            typ_params: x.typ_params.iter().map(|t| t.to_string()).collect(),
            row,
            may,
            // (`#[verifier::assume_termination]` on the function or a loop in it: may not end)
            terminates: !x.attrs.exec_allows_no_decreases_clause
                && !x.attrs.exec_assume_termination
                && !x.body.as_ref().is_some_and(|b| {
                    let mut found = false;
                    crate::ast_visitor::expr_visitor_walk(b, &mut |e: &Expr| {
                        if let ExprX::Loop { assume_termination: true, .. } = &e.x {
                            found = true;
                        }
                        VisitorControlFlow::Recurse
                    });
                    found
                }),
            inputs_exist,
            returns: self.returns_of.get(&x.name).copied().unwrap_or(false),
            unwind,
            requires,
            ensures,
            ret,
            method_bounds,
            site: site_of(&f.span),
            body,
        }
    }
}

fn label_str(l: &crate::ast::Label) -> String {
    match &l.name {
        Some(n) => n.clone(),
        None => format!("#{}", l.id),
    }
}

/// Datatypes whose variants Verus does not see (`external_body`, `external_type_specification`)
/// that have a value: for any type arguments (an empty collection: `Vec::new()`, ..), or (with
/// `true`) where each type argument has one (`Cell::new(x)`, ..)
const OPAQUE_INHABITED: &[(&str, bool)] = &[
    ("alloc::vec::Vec", false),
    ("alloc::string::String", false),
    ("alloc::collections::vec_deque::VecDeque", false),
    ("alloc::collections::linked_list::LinkedList", false),
    ("alloc::collections::binary_heap::BinaryHeap", false),
    ("alloc::collections::btree::map::BTreeMap", false),
    ("alloc::collections::btree::set::BTreeSet", false),
    ("std::collections::hash::map::HashMap", false),
    ("std::collections::hash::set::HashSet", false),
    ("core::marker::PhantomData", false),
    ("core::mem::maybe_uninit::MaybeUninit", false),
    ("core::alloc::layout::Layout", false),
    ("core::cell::Cell", true),
    ("core::cell::RefCell", true),
    ("core::cell::UnsafeCell", true),
    ("core::mem::manually_drop::ManuallyDrop", true),
];

/// `t` with each type parameter `x` of `map` replaced by `map[x]`, at once (a replacement is not
/// replaced again)
fn subst_typ_params(t: &Typ, map: &HashMap<Ident, Typ>) -> Typ {
    crate::ast_visitor::map_typ_visitor(t, &|t: &Typ| match &**t {
        TypX::TypParam(x) => Ok(map.get(x).cloned().unwrap_or_else(|| t.clone())),
        _ => Ok(t.clone()),
    })
    .expect("the type map does not fail")
}

/// Each `ensures` conjunct of `f` mentions an output: the return value, or the final value of a
/// `&mut` parameter (a mention that is not `old(x)` or `mut_ref_current(x)`)
fn ensures_mention_outputs(f: &Function) -> bool {
    let mut outs: HashSet<String> =
        f.x.params
            .iter()
            .filter(|p| is_mut_ref_typ(&p.x.typ))
            .map(|p| p.x.name.0.to_string())
            .collect();
    outs.insert(f.x.inner_ret.x.name.0.to_string());
    let mentions = |c: &Expr| {
        let mut found = false;
        crate::ast_visitor::expr_visitor_walk(c, &mut |e: &Expr| {
            match &e.x {
                ExprX::Unary(UnaryOp::MutRefCurrent, _) => return VisitorControlFlow::Return,
                ExprX::Var(x) if outs.contains(&*x.0) => found = true,
                ExprX::Match(p, ..) if place_root(p).is_some_and(|x| outs.contains(&x)) => {
                    found = true
                }
                _ => {}
            }
            if let Some(x) = expr_place(e).and_then(place_root) {
                if outs.contains(&x) {
                    found = true;
                }
            }
            VisitorControlFlow::Recurse
        });
        found
    };
    let mut cs = Vec::new();
    for e in f.x.ensure.0.iter().chain(f.x.ensure.1.iter()) {
        conjuncts(e, &mut cs);
    }
    cs.into_iter().all(|c| mentions(c))
}

/// A `for` loop's range (`find_for_ranges`)
#[derive(Clone)]
struct ForRange {
    start: Term,
    end: Term,
    /// `start <= end` is shown
    start_le_end: bool,
    /// The variable that the loop's `match` binds the iterator to
    iter: Option<VarIdent>,
}

/// The number of `break`s to the loop labeled `label` in `body`
fn count_breaks_to(body: &Expr, label: &str) -> usize {
    let mut n = 0;
    crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
        if let ExprX::BreakOrContinue { label: l, is_break: true, .. } = &e.x {
            if label_str(l) == label {
                n += 1;
            }
        }
        VisitorControlFlow::Recurse
    });
    n
}

fn has_return(body: &Expr) -> bool {
    let mut found = false;
    crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
        if let ExprX::Return(_) = &e.x {
            found = true;
        }
        VisitorControlFlow::Recurse
    });
    found
}

/// `e` without wrappers that keep its value: an empty block, a temporary, a mode coercion,
/// boxing, a lossless cast, `Ghost::view` (`g@`) and `&`
fn peel(mut e: &Expr) -> &Expr {
    loop {
        e = strip_wrappers(e);
        match &e.x {
            ExprX::Block(ss, Some(t)) if ss.is_empty() => e = t,
            ExprX::Call { target: CallTarget::Fun(_, f, ..), args, .. }
                if args.len() == 1
                    && matches!(
                        fun_as_friendly_rust_name(f).as_str(),
                        "verus_builtin::Ghost::view" | "builtin::Ghost::view"
                    ) =>
            {
                e = &args[0]
            }
            _ => match expr_place(e).map(|p| &p.x) {
                Some(crate::ast::PlaceX::Temporary(t)) => e = t,
                _ => return e,
            },
        }
    }
}

/// `e` is the field `field` of the local `x`
fn is_field_of(e: &Expr, x: &VarIdent, field: &str) -> bool {
    let e = peel(e);
    if let ExprX::UnaryOpr(UnaryOpr::Field(f), e0) = &e.x {
        return &*f.field == field && var_ident(peel(e0)) == Some(x);
    }
    match expr_place(e).map(|p| &p.x) {
        Some(crate::ast::PlaceX::Field(f, p)) => {
            &*f.field == field && matches!(&p.x, crate::ast::PlaceX::Local(y) if y == x)
        }
        _ => false,
    }
}

/// `let x = spec_unwrap_or(IteratorSpec::peek(&y.snapshot@, y.index@), ..)` (`y` the
/// iterator): `x`
fn peek_binding<'e>(st: &'e crate::ast::Stmt, y: &VarIdent) -> Option<&'e VarIdent> {
    let crate::ast::StmtX::Decl { pattern, init: Some(init), .. } = &st.x else { return None };
    let crate::ast::PatternX::Var(b) = &pattern.x else { return None };
    let crate::ast::PlaceX::Temporary(ie) = &init.x else { return None };
    let ExprX::Call { target: CallTarget::Fun(_, f, ..), args, .. } = &peel(ie).x else {
        return None;
    };
    if !matches!(
        fun_as_friendly_rust_name(f).as_str(),
        "vstd::std_specs::option::spec_unwrap_or" | "core::option::Option::unwrap_or"
    ) || args.len() != 2
    {
        return None;
    }
    let ExprX::Call { target: CallTarget::Fun(_, g, ..), args: pargs, .. } = &peel(&args[0]).x
    else {
        return None;
    };
    if !fun_as_friendly_rust_name(g).ends_with("::IteratorSpec::peek") || pargs.len() != 2 {
        return None;
    }
    (is_field_of(&pargs[0], y, "snapshot") && is_field_of(&pargs[1], y, "index")).then_some(&b.name)
}

/// `first_mut_borrows` in the statements `stmts` and then `tail` of a block: in the first that
/// mentions `x`
fn first_in_stmts(
    stmts: &[crate::ast::Stmt],
    tail: Option<&Expr>,
    x: &VarIdent,
    needle: &str,
    local: bool,
    out: &mut Vec<usize>,
) {
    use crate::ast::{PlaceX, StmtX};
    for st in stmts.iter() {
        if !format!("{:?}", st).contains(needle) {
            continue;
        }
        match &st.x {
            StmtX::Expr(se) => first_mut_borrows(se, x, needle, local, out),
            StmtX::Decl { init: Some(init), .. } => {
                if let PlaceX::Temporary(ie) = &init.x {
                    first_mut_borrows(ie, x, needle, local, out);
                }
            }
            _ => {}
        }
        return;
    }
    if let Some(t) = tail {
        first_mut_borrows(t, x, needle, local, out);
    }
}

/// The expression that a `let`'s initializer evaluates: `Temporary(e)`, or (as resolution
/// inference expands it) `WithExpr({ tmp = e; }, Local(tmp))` with one assignment to `tmp`
fn decl_init_expr(init: &crate::ast::Place) -> Option<Expr> {
    match &init.x {
        crate::ast::PlaceX::Temporary(ie) => Some(ie.clone()),
        crate::ast::PlaceX::WithExpr(we, p) => {
            let crate::ast::PlaceX::Local(tmp) = &p.x else { return None };
            let mut rhs_found: Vec<Expr> = Vec::new();
            crate::ast_visitor::expr_visitor_walk(we, &mut |e: &Expr| {
                if let ExprX::Assign { place, rhs, op: None, .. } = &e.x {
                    if matches!(&place.x, crate::ast::PlaceX::Local(x) if x == tmp) {
                        rhs_found.push(rhs.clone());
                    }
                }
                VisitorControlFlow::Recurse
            });
            match &rhs_found[..] {
                [r] => Some(r.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The term has an opaque, a call count or a call bound
fn has_opaque_or_count(t: &Term) -> bool {
    match t {
        Term::Opaque { .. } | Term::CallCount { .. } | Term::CallBound { .. } => true,
        Term::Int(_) | Term::Bool(_) | Term::Var(_) => false,
        Term::Add(ts) | Term::And(ts) | Term::Or(ts) => ts.iter().any(has_opaque_or_count),
        Term::App { args, .. } => args.iter().any(has_opaque_or_count),
        Term::Not(a) => has_opaque_or_count(a),
        Term::Sub(a, b)
        | Term::Mul(a, b)
        | Term::Implies(a, b)
        | Term::Eq(a, b)
        | Term::Le(a, b)
        | Term::Lt(a, b) => has_opaque_or_count(a) || has_opaque_or_count(b),
        Term::Ite(a, b, c) => {
            has_opaque_or_count(a) || has_opaque_or_count(b) || has_opaque_or_count(c)
        }
    }
}

/// The value `e` evaluates to, seen through wrappers, temporaries, `EvalAndResolve`, and the
/// `let`s of the blocks that it is (`{ super let args = ..; super let args = [..]; new(..) }`)
/// and of the locals (immutable, by value, no `else`) that they bind; None where a block has
/// another statement or a local is not known
fn resolve_value(e: &Expr, env: &mut HashMap<VarIdent, Expr>, fuel: u32) -> Option<Expr> {
    if fuel == 0 {
        return None;
    }
    let e = strip_wrappers(e);
    match &e.x {
        ExprX::EvalAndResolve(e1, _) => resolve_value(e1, env, fuel - 1),
        ExprX::Block(stmts, Some(tail)) => {
            for st in stmts.iter() {
                match &st.x {
                    // (spec code changes no exec value: the resolution analysis's
                    // `assume(has_resolved(..))`)
                    crate::ast::StmtX::Decl { mode: Some((Mode::Spec, _)), .. } => {}
                    crate::ast::StmtX::Expr(e) if is_ghost(e) => {}
                    crate::ast::StmtX::Decl { pattern, init: Some(init), els: None, .. } => {
                        let crate::ast::PatternX::Var(b) = &pattern.x else { return None };
                        if b.user_mut != Some(false) || b.by_ref != crate::ast::ByRef::No {
                            return None;
                        }
                        env.insert(b.name.clone(), decl_init_expr(init)?);
                    }
                    _ => return None,
                }
            }
            resolve_value(tail, env, fuel - 1)
        }
        ExprX::ReadPlace(p, _) => match &p.x {
            crate::ast::PlaceX::Temporary(t) => resolve_value(t, env, fuel - 1),
            crate::ast::PlaceX::WithExpr(..) => resolve_value(&decl_init_expr(p)?, env, fuel - 1),
            crate::ast::PlaceX::Local(x) => {
                let v = env.get(x)?.clone();
                resolve_value(&v, env, fuel - 1)
            }
            _ => None,
        },
        _ => Some(e.clone()),
    }
}

/// `R` of an `ensures g(ret) == R` (either way round) of `f`, `g` the spec function `app` and
/// `ret` the return value
fn ensures_app_of_ret<'e>(f: &'e Function, app: &Fun) -> Option<&'e Expr> {
    let ret = &f.x.inner_ret.x.name;
    let mut cs = Vec::new();
    for e in f.x.ensure.0.iter() {
        conjuncts(e, &mut cs);
    }
    let is_app = |e: &Expr| match &strip_wrappers(e).x {
        ExprX::Call { target: CallTarget::Fun(_, g, ..), args, .. } => {
            g == app && args.len() == 1 && var_ident(&args[0]) == Some(ret)
        }
        _ => false,
    };
    cs.into_iter().find_map(|c| match &strip_wrappers(c).x {
        ExprX::Binary(BinaryOp::Eq(_), a, b) if is_app(a) => Some(b),
        ExprX::Binary(BinaryOp::Eq(_), a, b) if is_app(b) => Some(a),
        _ => None,
    })
}

/// What `Exporter::enter_scope` saves
struct SavedScope {
    stable: Option<HashSet<VarIdent>>,
    flags: HashMap<VarIdent, Term>,
    vfacts: HashMap<(VarIdent, String), Term>,
    params: HashSet<VarIdent>,
}

/// Spec and proof code: never exported
fn is_ghost(e: &Expr) -> bool {
    matches!(
        &e.x,
        ExprX::Ghost { .. }
            | ExprX::AssertAssume { .. }
            | ExprX::AssertAssumeUserDefinedTypeInvariant { .. }
            | ExprX::AssertBy { .. }
            | ExprX::AssertQuery { .. }
            | ExprX::AssertCompute(..)
            | ExprX::Header(..)
            | ExprX::Fuel(..)
            | ExprX::RevealString(..)
            | ExprX::RevealByteString(..)
            | ExprX::Quant(..)
            | ExprX::Closure(..)
            | ExprX::Choose { .. }
            | ExprX::WithTriggers { .. }
            | ExprX::Old(..)
            | ExprX::ProofInSpec(..)
            | ExprX::InvMask(..)
            | ExprX::AirStmt(..)
            | ExprX::NonSpecClosure { proof_fn_modes: Some(_), .. }
    )
}

/// Nodes that `effects` handles itself
fn std_or_vstd_crate(k: &crate::ast::CrateId) -> bool {
    match k {
        crate::ast::CrateId::Core | crate::ast::CrateId::Alloc | crate::ast::CrateId::Vstd => true,
        crate::ast::CrateId::Id(n, _) => n.as_str() == "std",
        crate::ast::CrateId::Internal => false,
    }
}

/// For a std datatype whose drop only drops what the value holds (its type arguments' values),
/// the positions of its type arguments that are allocators (whose `deallocate` the drop calls);
/// None for the other std datatypes, whose drop may call other code of their type arguments
/// (`BufWriter<W>`'s drop calls `W::write`; library/std/src/io/buffered/bufwriter.rs)
fn std_drop_allocators(name: &str, nargs: usize) -> Option<&'static [usize]> {
    const NONE: &[usize] = &[];
    const SECOND: &[usize] = &[1];
    const THIRD: &[usize] = &[2];
    match (name, nargs) {
        ("core::option::Option", 1)
        | ("core::result::Result", 2)
        | ("core::cell::Cell", 1)
        | ("core::cell::RefCell", 1)
        | ("core::cell::UnsafeCell", 1)
        | ("core::cell::once::OnceCell", 1)
        | ("core::mem::manually_drop::ManuallyDrop", 1)
        | ("core::mem::maybe_uninit::MaybeUninit", 1)
        | ("core::marker::PhantomData", 1)
        | ("core::cmp::Reverse", 1)
        | ("core::num::wrapping::Wrapping", 1)
        | ("core::pin::Pin", 1)
        | ("core::ptr::non_null::NonNull", 1)
        | ("core::ops::range::Range", 1)
        | ("core::ops::range::RangeInclusive", 1)
        | ("core::ops::range::RangeFrom", 1)
        | ("core::ops::range::RangeTo", 1)
        | ("core::cmp::Ordering", 0)
        | ("alloc::string::String", 0)
        | ("alloc::alloc::Global", 0)
        | ("std::alloc::System", 0)
        | ("std::collections::hash::map::HashMap", 3)
        | ("std::collections::hash::set::HashSet", 2) => Some(NONE),
        ("alloc::vec::Vec", 2)
        | ("alloc::vec::into_iter::IntoIter", 2)
        | ("alloc::collections::vec_deque::VecDeque", 2)
        | ("alloc::collections::linked_list::LinkedList", 2)
        | ("alloc::collections::binary_heap::BinaryHeap", 2)
        | ("alloc::collections::btree::set::BTreeSet", 2)
        | ("alloc::rc::Weak", 2)
        | ("alloc::sync::Weak", 2) => Some(SECOND),
        ("alloc::collections::btree::map::BTreeMap", 3) => Some(THIRD),
        _ => None,
    }
}

/// Whether `t` is made only of primitive types and std's and vstd's datatypes (whose code is
/// std's or vstd's)
/// std's datatypes that have no drop glue: dropping one drops nothing of its type argument
/// (`ManuallyDrop<T>`, `MaybeUninit<T>`: core/src/mem/manually_drop.rs and maybe_uninit.rs, "does
/// not call the destructor"/"will not call T's drop"; `PhantomData<T>`, `NonNull<T>`: no field
/// of type `T`)
fn std_no_drop_glue(p: &crate::ast::Path) -> bool {
    std_or_vstd_crate(&p.krate)
        && matches!(
            path_as_friendly_rust_name(p).as_str(),
            "core::mem::manually_drop::ManuallyDrop"
                | "core::mem::maybe_uninit::MaybeUninit"
                | "core::marker::PhantomData"
                | "core::ptr::non_null::NonNull"
        )
}

/// Whether `t` has more than `limit` nodes (counting shared subterms once per occurrence)
fn typ_too_large(t: &Typ, limit: usize) -> bool {
    fn count(t: &Typ, left: &mut usize) -> bool {
        if *left == 0 {
            return true;
        }
        *left -= 1;
        let mut sub: Vec<&Typ> = Vec::new();
        match &**t {
            TypX::Decorate(_, a, inner) => {
                if let Some(a) = a {
                    sub.push(&a.allocator_typ);
                }
                sub.push(inner);
            }
            TypX::MutRef(inner) | TypX::Boxed(inner) => sub.push(inner),
            TypX::Primitive(_, args) | TypX::Datatype(_, args, _) => sub.extend(args.iter()),
            TypX::Projection { trait_typ_args, .. } => sub.extend(trait_typ_args.iter()),
            _ => {}
        }
        sub.into_iter().any(|s| count(s, left))
    }
    let mut left = limit;
    count(t, &mut left)
}

fn std_only_typ(t: &Typ, fuel: u32) -> bool {
    if fuel == 0 {
        return false;
    }
    let rec = |t: &Typ| std_only_typ(t, fuel - 1);
    match &**t {
        TypX::Bool
        | TypX::Int(_)
        | TypX::Real
        | TypX::Float(_)
        | TypX::SpecFn(..)
        | TypX::ConstInt(_)
        | TypX::ConstBool(_)
        | TypX::TypeId
        | TypX::Air(_) => true,
        TypX::MutRef(inner) | TypX::Boxed(inner) => rec(inner),
        TypX::Decorate(_, a, inner) => {
            a.as_ref().is_none_or(|a| rec(&a.allocator_typ)) && rec(inner)
        }
        TypX::Primitive(_, args) => args.iter().all(|a| rec(a)),
        TypX::Datatype(Dt::Tuple(_), args, _) => args.iter().all(|a| rec(a)),
        TypX::Datatype(Dt::Path(p), args, _) => {
            std_or_vstd_crate(&p.krate) && args.iter().all(|a| rec(a))
        }
        TypX::FnDef(..)
        | TypX::TypParam(_)
        | TypX::Projection { .. }
        | TypX::PointeeMetadata(_)
        | TypX::AnonymousClosure(..)
        | TypX::Dyn(..)
        | TypX::Opaque { .. } => false,
    }
}

/// Whether a value of type `t` may hold (or code at `t` may use) an allocator whose code is not
/// std's: a `Box`, `Rc`, `Arc` or std collection whose allocator type is not std's (its
/// `allocate`, `deallocate` and `clone` are then that code). A std datatype whose drop is not
/// listed in `std_drop_allocators` counts where it has a type argument that is not `std_only_typ`.
fn mentions_user_allocator(t: &Typ, fuel: u32) -> bool {
    if fuel == 0 {
        return true;
    }
    let rec = |t: &Typ| mentions_user_allocator(t, fuel - 1);
    match &**t {
        TypX::Decorate(_, a, inner) => {
            a.as_ref().is_some_and(|a| !std_only_typ(&a.allocator_typ, 8)) || rec(inner)
        }
        TypX::MutRef(inner) | TypX::Boxed(inner) => rec(inner),
        TypX::Primitive(_, args) | TypX::Datatype(Dt::Tuple(_), args, _) => {
            args.iter().any(|a| rec(a))
        }
        TypX::Datatype(Dt::Path(p), args, _) if std_or_vstd_crate(&p.krate) => {
            let name = path_as_friendly_rust_name(p);
            if p.krate == crate::ast::CrateId::Vstd {
                return args.iter().any(|a| rec(a));
            }
            match std_drop_allocators(&name, args.len()) {
                Some(pos) => {
                    pos.iter().any(|i| !std_only_typ(&args[*i], 8)) || args.iter().any(|a| rec(a))
                }
                None => args.iter().any(|a| !std_only_typ(a, 8)),
            }
        }
        // (a crate's datatype's fields are walked where it is dropped, `drop_runs_code`)
        TypX::Datatype(..) => false,
        _ => false,
    }
}

fn is_structured(e: &Expr) -> bool {
    // (`a && b` whose `b` does something: `b` runs only where `a` does not decide)
    if let ExprX::Logical(_, _, rhs) = &e.x {
        let mut has = false;
        crate::ast_visitor::expr_visitor_walk(rhs, &mut |sub: &Expr| {
            if is_structured(sub) || matches!(&sub.x, ExprX::Ghost { .. }) {
                has = true;
                return VisitorControlFlow::Return;
            }
            VisitorControlFlow::Recurse
        });
        return has;
    }
    matches!(
        &e.x,
        ExprX::If(..)
            | ExprX::Match(..)
            | ExprX::Loop { .. }
            | ExprX::Call { .. }
            | ExprX::ChargeDeallocations(..)
            | ExprX::Await(..)
            | ExprX::Assign { charge_drop: true, .. }
            | ExprX::Return(..)
            | ExprX::BreakOrContinue { .. }
            | ExprX::NonSpecClosure { proof_fn_modes: None, .. }
            | ExprX::Assign { .. }
            | ExprX::BorrowMut(..)
            | ExprX::TwoPhaseBorrowMut(..)
            | ExprX::BorrowMutTracked(..)
            | ExprX::ImplicitReborrowOrSpecRead(..)
    )
}

/// `drop_flag = b`, a drop flag update that `resolution_inference` inserts (`mk_flag_assign`)
fn flag_assign(e: &Expr) -> Option<(&VarIdent, bool)> {
    let ExprX::Assign { place, rhs, op: None, charge_drop: false, .. } = &e.x else {
        return None;
    };
    let crate::ast::PlaceX::Local(x) = &place.x else { return None };
    let ExprX::Const(Constant::Bool(b)) = &rhs.x else { return None };
    (&*x.0 == "drop_flag" && matches!(x.1, crate::ast::VarIdentDisambiguate::ResInfTemp(_)))
        .then_some((x, *b))
}

/// The drop flags that `e` assigns anywhere in it
fn flags_assigned_in(e: &Expr) -> Vec<VarIdent> {
    let mut out = Vec::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
        if let Some((x, _)) = flag_assign(sub) {
            if !out.contains(x) {
                out.push(x.clone());
            }
        }
        VisitorControlFlow::Recurse
    });
    out
}

/// The flag assignments (by address) in `e` that run only if the second operand of a
/// short-circuit operator (`&&`, `||`, `==>`) runs
fn cond_flag_assigns(e: &Expr) -> HashSet<usize> {
    let mut out = HashSet::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
        let rhs = match &sub.x {
            ExprX::Logical(_, _, rhs) => Some(rhs),
            _ => None,
        };
        if let Some(rhs) = rhs {
            crate::ast_visitor::expr_visitor_walk(rhs, &mut |a: &Expr| {
                if flag_assign(a).is_some() {
                    out.insert(Arc::as_ptr(a) as usize);
                }
                VisitorControlFlow::Recurse
            });
        }
        VisitorControlFlow::Recurse
    });
    out
}

/// Whether running `b` may count something or leave it early: it has a call, a charge, a loop,
/// a closure, or a `return`, `break` or `continue`
fn counts_something(b: &Body) -> bool {
    match b {
        Body::Seq(bs) => bs.iter().any(counts_something),
        Body::If { then, els, .. } => {
            counts_something(then) || els.as_deref().is_some_and(counts_something)
        }
        Body::Match { arms } => arms.iter().any(|a| counts_something(&a.body)),
        Body::Loop(_)
        | Body::Call(_)
        | Body::Charge { .. }
        | Body::Closure(_)
        | Body::Return
        | Body::Break(_)
        | Body::Continue(_) => true,
    }
}

/// Whether no path through `b` reaches its end (it ends in `return`, `break` or `continue`
/// on every path); false where that is not seen
fn diverges(b: &Body) -> bool {
    match b {
        Body::Return | Body::Break(_) | Body::Continue(_) => true,
        Body::Seq(bs) => bs.iter().any(diverges),
        Body::If { then, els: Some(els), .. } => diverges(then) && diverges(els),
        Body::Match { arms } => !arms.is_empty() && arms.iter().all(|a| diverges(&a.body)),
        _ => false,
    }
}

/// `if c { a } else { b }` for booleans, simplified
fn bool_ite(c: &Term, a: &Term, b: &Term) -> Term {
    let not = |t: &Term| match t {
        Term::Not(x) => (**x).clone(),
        t => Term::Not(Box::new(t.clone())),
    };
    match (a, b) {
        _ if a == b => a.clone(),
        (Term::Bool(true), Term::Bool(false)) => c.clone(),
        (Term::Bool(false), Term::Bool(true)) => not(c),
        (Term::Bool(false), _) => Term::And(vec![not(c), b.clone()]),
        (Term::Bool(true), _) => Term::Or(vec![c.clone(), b.clone()]),
        (_, Term::Bool(false)) => Term::And(vec![c.clone(), a.clone()]),
        (_, Term::Bool(true)) => Term::Or(vec![not(c), a.clone()]),
        _ => Term::Or(vec![
            Term::And(vec![c.clone(), a.clone()]),
            Term::And(vec![not(c), b.clone()]),
        ]),
    }
}

/// The function of `IsVariant` terms (its type argument is `Dt::variant`)
pub const IS_VARIANT: &str = "is_variant";

/// The known drop flags and variant facts
type Known = (HashMap<VarIdent, Term>, HashMap<(VarIdent, String), Term>);

fn variant_key(dt: &Dt, variant: &Ident) -> String {
    format!("{:?}::{}", dt, variant)
}

/// The local that a place is (not a part of one)
fn place_local(place: &crate::ast::Place) -> Option<&VarIdent> {
    use crate::ast::PlaceX;
    match &place.x {
        PlaceX::Local(x) => Some(x),
        PlaceX::WithExpr(_, p) | PlaceX::ModeUnwrap(p, _) => place_local(p),
        PlaceX::Field(_, p)
        | PlaceX::DerefMut(p)
        | PlaceX::Index(p, ..)
        | PlaceX::UserDefinedTypInvariantObligation(p, _) => place_local(p).and(None),
        PlaceX::Temporary(_) => None,
    }
}

/// The variants that a pattern takes (all of one datatype), and whether it takes each of them
/// whole (its fields match anything); None where it takes any value, or where that is not seen
fn pat_variants(p: &crate::ast::Pattern) -> Option<(Dt, Vec<Ident>, bool)> {
    use crate::ast::PatternX;
    fn irrefutable(p: &crate::ast::Pattern) -> bool {
        match &p.x {
            PatternX::Wildcard | PatternX::Var(_) => true,
            PatternX::Binding { sub_pat, .. } => irrefutable(sub_pat),
            _ => false,
        }
    }
    match &p.x {
        PatternX::Constructor(dt, v, binders) => {
            Some((dt.clone(), vec![v.clone()], binders.iter().all(|b| irrefutable(&b.a))))
        }
        PatternX::Or(a, b) => {
            let (da, mut va, fa) = pat_variants(a)?;
            let (db, vb, fb) = pat_variants(b)?;
            if da != db {
                return None;
            }
            va.extend(vb);
            Some((da, va, fa && fb))
        }
        PatternX::Binding { sub_pat, .. } => pat_variants(sub_pat),
        _ => None,
    }
}

/// The locals that a closure in `e` mentions
fn closure_vars(e: &Expr) -> HashSet<VarIdent> {
    let mut out = HashSet::new();
    crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
        if let ExprX::NonSpecClosure { body, .. } = &sub.x {
            out.extend(var_idents_of(body));
        }
        VisitorControlFlow::Recurse
    });
    out
}

/// Export the exec functions (and trait method declarations) of `local` (the functions of the
/// crate being verified), looking them up in `merged` (after resolution inference, which
/// inserts the deallocation charges).
pub fn export(merged: &Krate, local: &Krate, crate_name: &str, flags: Vec<String>) -> Exchange {
    let local_funs: HashSet<&Fun> = local.functions.iter().map(|f| &f.x.name).collect();
    let funs: HashMap<Fun, &Function> =
        merged.functions.iter().map(|f| (f.x.name.clone(), f)).collect();

    // ids: the friendly name, or the full path where two functions would share one
    let mut by_name: HashMap<String, Vec<&Fun>> = HashMap::new();
    for f in merged.functions.iter() {
        by_name.entry(fun_as_friendly_rust_name(&f.x.name)).or_default().push(&f.x.name);
    }
    let mut ids: HashMap<Fun, String> = HashMap::new();
    for (name, fs) in by_name.iter() {
        for f in fs {
            let id = if fs.len() == 1 { name.clone() } else { format!("{:?}", f.path) };
            ids.insert((*f).clone(), id);
        }
    }

    let facts: Vec<AxiomFact> = merged.functions.iter().flat_map(|f| axiom_facts(f)).collect();
    let mut drop_fns: HashMap<Dt, Vec<Fun>> = HashMap::new();
    for f in merged.functions.iter().filter(|f| f.x.attrs.is_drop) {
        let mut t = f.x.params.first().map(|p| &p.x.typ);
        while let Some(u) = t {
            match &**u {
                TypX::MutRef(inner) | TypX::Decorate(_, _, inner) => t = Some(inner),
                TypX::Datatype(dt, _, _) => {
                    drop_fns.entry(dt.clone()).or_default().push(f.x.name.clone());
                    break;
                }
                _ => break,
            }
        }
    }
    let all_impls: Vec<ImplRec> = merged
        .trait_impls
        .iter()
        .map(|i| ImplRec {
            trait_name: path_as_friendly_rust_name(&i.x.trait_path),
            typ_params: i.x.typ_params.clone(),
            typ_bounds: i.x.typ_bounds.clone(),
            trait_typ_args: i.x.trait_typ_args.clone(),
        })
        .collect();
    // (an impl with bounds on auto traits has `typ_bounds` that overstate where it applies)
    let impls: Vec<ImplRec> = merged
        .trait_impls
        .iter()
        .filter(|i| !i.x.has_auto_trait_bounds)
        .map(|i| ImplRec {
            trait_name: path_as_friendly_rust_name(&i.x.trait_path),
            typ_params: i.x.typ_params.clone(),
            typ_bounds: i.x.typ_bounds.clone(),
            trait_typ_args: i.x.trait_typ_args.clone(),
        })
        .collect();
    // the closures that rustc found `Copy` (`ExprX::NonSpecClosure`'s `copy`)
    let mut copy_closures: HashSet<usize> = HashSet::new();
    for f in merged.functions.iter() {
        if let Some(body) = &f.x.body {
            crate::ast_visitor::expr_visitor_walk(body, &mut |e: &Expr| {
                if let ExprX::NonSpecClosure { copy: true, .. } = &e.x {
                    if let TypX::AnonymousClosure(_, _, _, id) = &*e.typ {
                        copy_closures.insert(*id);
                    }
                }
                VisitorControlFlow::Recurse
            });
        }
    }
    let mut ex = Exporter {
        local_closures: HashMap::new(),
        word_bits: match merged.arch.word_bits {
            crate::ast::ArchWordBits::Exactly(n) => Some(n),
            crate::ast::ArchWordBits::Either32Or64 => None,
        },
        axioms: axiom_call_bounds(&merged.functions),
        traits: merged.traits.iter().map(|t| (path_as_friendly_rust_name(&t.x.name), t)).collect(),
        for_ranges: HashMap::new(),
        decreases_at_entry: HashMap::new(),
        mut_entry: HashMap::new(),
        call_results: HashMap::new(),
        local_value: HashMap::new(),
        next_for_range: None,
        exit_subst: HashMap::new(),
        apps: HashMap::new(),
        facts,
        impls,
        dts: merged.datatypes.iter().map(|d| (d.x.name.clone(), d)).collect(),
        copy_closures,
        cur_bounds: Vec::new(),
        closed_markers: crate::alloc_check::closed_op_marker_impls(merged),
        cur_param_idents: HashSet::new(),
        cur_markers: Vec::new(),
        cur_no_dealloc: Vec::new(),
        cur_sized: HashSet::new(),
        all_impls,
        drop_fns,
        funs,
        ids,
        next_opaque: 0,
        flags: HashMap::new(),
        cond_assigns: HashSet::new(),
        vfacts: HashMap::new(),
        no_vfacts: HashSet::new(),
        closures: Vec::new(),
        cur: String::new(),
        callable: HashSet::new(),
        params: HashSet::new(),
        stable: None,
        called: HashSet::new(),
        returns_of: HashMap::new(),
    };
    ex.compute_returns();
    let mut selected: Vec<&Function> = merged
        .functions
        .iter()
        .filter(|f| local_funs.contains(&f.x.name) && f.x.mode == Mode::Exec)
        .collect();
    selected.sort_by_cached_key(|f| ex.fun_id(&f.x.name));
    let functions: Vec<FunctionRec> = selected.into_iter().map(|f| ex.function(f, true)).collect();
    let called = std::mem::take(&mut ex.called);
    let mut externals: Vec<&Function> = merged
        .functions
        .iter()
        .filter(|f| called.contains(&f.x.name) && !local_funs.contains(&f.x.name))
        .collect();
    externals.sort_by_cached_key(|f| ex.fun_id(&f.x.name));
    let mut external_functions: Vec<FunctionRec> =
        externals.into_iter().map(|f| ex.function(f, false)).collect();
    // a rust path that names more than one function names none
    let mut rust_paths: HashMap<String, usize> = HashMap::new();
    for f in functions.iter().chain(external_functions.iter()) {
        if let Some(p) = &f.rust_path {
            *rust_paths.entry(p.clone()).or_default() += 1;
        }
    }
    let mut functions = functions;
    for f in functions.iter_mut().chain(external_functions.iter_mut()) {
        if f.rust_path.as_ref().is_some_and(|p| rust_paths[p] > 1) {
            f.rust_path = None;
        }
    }

    let local_dts: HashSet<&Dt> = local.datatypes.iter().map(|d| &d.x.name).collect();
    let mut drop_types: Vec<DropType> = merged
        .datatypes
        .iter()
        .filter(|d| local_dts.contains(&d.x.name))
        .filter_map(|d| match &d.x.name {
            Dt::Path(p) => Some(DropType {
                datatype: path_as_friendly_rust_name(p),
                drop_glue: d.x.drop_glue.as_ref().map(|ts| ts.iter().map(typ_str).collect()),
            }),
            Dt::Tuple(_) => None,
        })
        .collect();
    drop_types.sort_by(|a, b| a.datatype.cmp(&b.datatype));

    let mut closures = std::mem::take(&mut ex.closures);
    closures.sort_by(|a, b| a.id.cmp(&b.id));

    // the definitions of the applied spec functions (and of those their definitions apply)
    let mut spec_functions: Vec<SpecFunRec> = Vec::new();
    let mut generic_spec_functions: Vec<GenericSpecFunRec> = Vec::new();
    let mut done: HashSet<String> = HashSet::new();
    loop {
        let mut todo: Vec<(String, Fun)> = ex
            .apps
            .iter()
            .filter(|(id, _)| !done.contains(*id))
            .map(|(i, f)| (i.clone(), f.clone()))
            .collect();
        if todo.is_empty() {
            break;
        }
        todo.sort_by(|a, b| a.0.cmp(&b.0));
        for (id, fun) in todo {
            done.insert(id.clone());
            let Some(f) = ex.funs.get(&fun).copied() else { continue };
            let Some(body) = &f.x.body else { continue };
            if f.x.mode != Mode::Spec || calls_fun(body, &fun) {
                continue;
            }
            // (a definition holds for every instance: no context of the last exported function,
            // and no bound on the definition's own type parameters)
            ex.stable = None;
            ex.cur = id.clone();
            ex.cur_bounds = Vec::new();
            ex.cur_no_dealloc = Vec::new();
            ex.cur_markers = ex.closed_markers.iter().cloned().collect();
            ex.cur_sized = HashSet::new();
            ex.cur_param_idents = f.x.params.iter().map(|p| p.x.name.clone()).collect();
            ex.params = HashSet::new();
            ex.callable = HashSet::new();
            ex.flags = Default::default();
            ex.vfacts = Default::default();
            // (a type parameter can reach the definition's terms in many ways, a const
            // generic among them: a definition with type parameters is generic)
            let generic = !f.x.typ_params.is_empty();
            let body = ex.term(body);
            let params = f.x.params.iter().map(|p| p.x.name.0.to_string()).collect();
            if generic {
                // (a definition whose terms depend on the function's type parameters reads the
                // same for every instance until the consumer puts in the type arguments)
                let typ_params = f.x.typ_params.iter().map(|t| t.to_string()).collect();
                generic_spec_functions.push(GenericSpecFunRec { id, typ_params, params, body });
            } else {
                spec_functions.push(SpecFunRec { id, params, body });
            }
        }
    }
    spec_functions.sort_by(|a, b| a.id.cmp(&b.id));
    generic_spec_functions.sort_by(|a, b| a.id.cmp(&b.id));

    // the comparisons that broadcast axioms state about the applied spec functions
    let mut lin_axioms: Vec<LinAxiomRec> = Vec::new();
    let mut axiom_funs: Vec<&Function> = ex.funs.values().copied().collect();
    axiom_funs.sort_by(|a, b| a.x.name.cmp(&b.x.name));
    for f in axiom_funs {
        let x = &f.x;
        if !x.attrs.broadcast_forall
            || x.mode != Mode::Proof
            || !x.require.is_empty()
            || x.params.is_empty()
        {
            continue;
        }
        let mut cs: Vec<&Expr> = Vec::new();
        for e in x.ensure.0.iter() {
            let e = match &strip_wrappers(e).x {
                ExprX::WithTriggers { body, .. } => body,
                _ => e,
            };
            conjuncts(e, &mut cs);
        }
        for ens in cs {
            let ens = strip_wrappers(ens);
            let ExprX::Binary(BinaryOp::Eq(_) | BinaryOp::Inequality(_), lhs, rhs) = &ens.x else {
                continue;
            };
            if const_int_expr(lhs).is_some() || const_int_expr(rhs).is_some() {
                continue;
            }
            // the trigger: an application of the parameters (each once), whose type arguments
            // are the axiom's type parameters (in order), of a function whose type bounds are
            // the axiom's (so that the axiom holds wherever the application is well-formed)
            let trigger = [lhs, rhs].into_iter().find_map(|side| {
                let ExprX::Call { target: CallTarget::Fun(_, fun, typs, ..), args, .. } =
                    &strip_wrappers(side).x
                else {
                    return None;
                };
                let mut names: Vec<&VarIdent> = Vec::new();
                for a in args.iter() {
                    match var_ident(strip_wrappers(a)) {
                        Some(v) if !names.contains(&v) => names.push(v),
                        _ => return None,
                    }
                }
                if names.len() != x.params.len()
                    || !x.params.iter().all(|p| names.contains(&&p.x.name))
                {
                    return None;
                }
                let tps: Vec<String> = typs
                    .iter()
                    .map(|t| match &**t {
                        TypX::TypParam(p) => Some(p.to_string()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                let own: Vec<String> = x.typ_params.iter().map(|t| t.to_string()).collect();
                let g = ex.funs.get(fun)?;
                let g_tps: Vec<String> = g.x.typ_params.iter().map(|t| t.to_string()).collect();
                if tps != own
                    || g_tps != own
                    || format!("{:?}", g.x.typ_bounds) != format!("{:?}", x.typ_bounds)
                {
                    return None;
                }
                Some((fun.clone(), side))
            });
            let Some((fun, side)) = trigger else { continue };
            let id = ex.fun_id(&fun);
            if !ex.apps.contains_key(&id) {
                continue;
            }
            ex.stable = None;
            let trigger = ex.term(strip_wrappers(side));
            let fact = ex.term(ens);
            if format!("{:?}", fact).contains("Opaque") {
                continue;
            }
            lin_axioms.push(LinAxiomRec {
                id: ex.fun_id(&x.name),
                typ_params: x.typ_params.iter().map(|t| t.to_string()).collect(),
                params: x.params.iter().map(|p| p.x.name.0.to_string()).collect(),
                trigger,
                fact,
            });
        }
    }

    let label = |name: &str, algebra: &str, kind: &str, lower: &str| Label {
        name: name.to_string(),
        algebra: algebra.to_string(),
        kind: kind.to_string(),
        lower: lower.to_string(),
        scope: "global".to_string(),
    };
    Exchange {
        format: FORMAT.to_string(),
        version: VERSION.to_string(),
        producer: Producer { tool: "verus".to_string(), flags },
        crate_name: crate_name.to_string(),
        labels: vec![
            label("alloc", "Nat", "additive", "allowed"),
            label("dealloc", "Nat", "additive", "allowed"),
            label("stack", "MaxPlus", "max", "forbidden"),
            // reference count increments (`clone`) and decrements (drops) of `Rc` and of `Arc`
            // (format 1.2)
            label("rc_dup", "Nat", "additive", "allowed"),
            label("rc_drop", "Nat", "additive", "allowed"),
            label("arc_dup", "Nat", "additive", "allowed"),
            label("arc_drop", "Nat", "additive", "allowed"),
        ],
        functions,
        external_functions,
        closures,
        drop_types,
        spec_functions,
        generic_spec_functions,
        lin_axioms,
    }
}

/// `e` with the type parameters in `map` replaced by their types (all at once)
fn subst_expr_typs(e: &Expr, map: &HashMap<Ident, Typ>) -> Expr {
    crate::ast_visitor::map_expr_visitor_env(
        e,
        &mut air::scope_map::ScopeMap::new(),
        &mut (),
        &|_, _, e| Ok(e.clone()),
        &|_, _, s| Ok(vec![s.clone()]),
        // (the visitor rebuilds a type from its parts first, so only a parameter itself is
        // replaced here, and a type put in is not read again)
        &|_, t: &Typ| {
            Ok(match &**t {
                TypX::TypParam(p) => map.get(p).cloned().unwrap_or_else(|| t.clone()),
                _ => t.clone(),
            })
        },
        &|_, _, p| Ok(p.clone()),
        &|_, _, p| Ok(p.clone()),
    )
    .expect("the map does not fail")
}

/// Whether `e` calls `fun`
fn calls_fun(e: &Expr, fun: &Fun) -> bool {
    let mut found = false;
    crate::ast_visitor::expr_visitor_walk(e, &mut |e: &Expr| {
        if let ExprX::Call { target: CallTarget::Fun(_, f, ..), .. } = &e.x {
            if f == fun {
                found = true;
            }
        }
        VisitorControlFlow::Recurse
    });
    found
}
