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
    Function, FunctionKind, InequalityOp, Krate, LogicalOp, Mode, Typ, TypX, UnaryOp, UnaryOpr,
    UnwindSpec, VarIdent,
};
use crate::ast_util::{
    fun_as_friendly_rust_name, path_as_friendly_rust_name, typ_to_diagnostic_str,
};
use crate::visitor::VisitorControlFlow;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub const FORMAT: &str = "verus-cnt-exchange";
pub const VERSION: &str = "1.0";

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
    /// "static", "trait_method_decl", "trait_method_impl" or "foreign_trait_method_impl"
    pub kind: String,
    /// For a trait method impl: the id of the trait method it implements (whose record holds the
    /// trait's own bounds)
    pub trait_method: Option<String>,
    pub mode: String,
    pub attrs: Attrs,
    pub params: Vec<ParamRec>,
    pub row: Row,
    pub may: May,
    /// The function is checked to terminate (no `exec_allows_no_decreases_clause`), so a lower
    /// bound holds on every terminating run that returns normally
    pub terminates: bool,
    pub unwind: Unwind,
    pub site: Site,
    /// None: no body to look into (trait method without a default, external, the allocator
    /// runtime's code, `encapsulates`)
    pub body: Option<Body>,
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
    pub closed: ClosedRow,
    pub open_additive: Vec<OpenTerm>,
    pub open_max: Vec<OpenTerm>,
    /// Bounds that were not split into a closed part and row variables, as written
    pub residual: Vec<Residual>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosedRow {
    pub alloc: Interval,
    pub dealloc: Interval,
    /// `hi` is "const" for `#[verifier::fip(strict)]` (constant stack, checked on the compiled
    /// program) and None otherwise
    pub stack: StackBound,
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
    pub param: String,
    pub args: Vec<Term>,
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
    Call(CallRec),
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
    pub body: Body,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallRec {
    pub callee: Callee,
    pub args: Vec<Arg>,
    pub site: Site,
    /// The callee is the allocator runtime's code or `encapsulates` an allocator: each call is
    /// a source of the counted events
    pub is_alloc_source: bool,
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
    CallAllocations(RowVar),
    CallDeallocations(RowVar),
    CallAllocates(RowVar),
    CallDeallocates(RowVar),
    App { fun: String, args: Vec<Term> },
    Opaque { id: u64, free_vars: Vec<String>, site: Site },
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

struct Exporter<'a> {
    funs: HashMap<Fun, &'a Function>,
    ids: HashMap<Fun, String>,
    next_opaque: u64,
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
}

impl<'a> Exporter<'a> {
    fn fun_id(&self, fun: &Fun) -> String {
        match self.ids.get(fun) {
            Some(id) => id.clone(),
            None => fun_as_friendly_rust_name(fun),
        }
    }

    fn opaque(&mut self, e: &Expr) -> Term {
        let id = self.next_opaque;
        self.next_opaque += 1;
        Term::Opaque { id, free_vars: vars_of(e), site: site_of(&e.span) }
    }

    fn row_var(&mut self, args: &[Expr]) -> Option<RowVar> {
        // `call_allocations(f, args)`: the args are one tuple expression, or several terms
        let f = args.first().and_then(var_name)?;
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
        Some(RowVar { param: f, args: targs })
    }

    fn term(&mut self, e: &Expr) -> Term {
        match &e.x {
            ExprX::Const(Constant::Int(i)) => Term::Int(i.to_string()),
            ExprX::Const(Constant::Bool(b)) => Term::Bool(*b),
            // `old(x)` is the entry value
            ExprX::VarAt(x, _) => Term::Var(x.0.to_string()),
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
            ExprX::Unary(UnaryOp::Clip { .. } | UnaryOp::CoerceMode { .. }, e1)
            | ExprX::UnaryOpr(UnaryOpr::Box(_) | UnaryOpr::Unbox(_), e1) => self.term(e1),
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
            ExprX::Call { target: CallTarget::BuiltinSpecFun(f, _, _), args, .. } => {
                let rv = match f {
                    BuiltinSpecFun::ClosureAlloc
                    | BuiltinSpecFun::ClosureDeallocations
                    | BuiltinSpecFun::ClosureAllocates
                    | BuiltinSpecFun::ClosureDealloc => self.row_var(args),
                    _ => None,
                };
                match (f, rv) {
                    (BuiltinSpecFun::ClosureAlloc, Some(rv)) => Term::CallAllocations(rv),
                    (BuiltinSpecFun::ClosureDeallocations, Some(rv)) => Term::CallDeallocations(rv),
                    (BuiltinSpecFun::ClosureAllocates, Some(rv)) => Term::CallAllocates(rv),
                    (BuiltinSpecFun::ClosureDealloc, Some(rv)) => Term::CallDeallocates(rv),
                    _ => self.opaque(e),
                }
            }
            ExprX::Call { target: CallTarget::Fun(_, fun, ..), args, .. }
                if self.funs.get(fun).map_or(false, |f| f.x.mode == Mode::Spec) =>
            {
                let fun = self.fun_id(fun);
                let args = args.iter().map(|a| self.term(a)).collect();
                Term::App { fun, args }
            }
            _ => self.opaque(e),
        }
    }

    /// Split an upper bound into a closed part and coefficients of row variables:
    /// `c0 + Σ ci * call_<label>(fi, argsi)` with no `call_*` term inside c0 or ci.
    fn split_bound(&self, label: &str, t: Term) -> (Term, Vec<OpenTerm>, Vec<Residual>) {
        fn has_call(t: &Term) -> bool {
            match t {
                Term::CallAllocations(_)
                | Term::CallDeallocations(_)
                | Term::CallAllocates(_)
                | Term::CallDeallocates(_) => true,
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
                Term::CallAllocations(rv) if label == "alloc" => (Term::Int("1".into()), rv),
                Term::CallDeallocations(rv) if label == "dealloc" => (Term::Int("1".into()), rv),
                Term::Mul(a, b) => match (&**a, &**b) {
                    (k, Term::CallAllocations(rv)) | (Term::CallAllocations(rv), k)
                        if label == "alloc" && !has_call(k) =>
                    {
                        (k.clone(), rv)
                    }
                    (k, Term::CallDeallocations(rv)) | (Term::CallDeallocations(rv), k)
                        if label == "dealloc" && !has_call(k) =>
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
            closed: ClosedRow {
                alloc: Interval { lo: zero(), hi: alloc_hi },
                dealloc: Interval { lo: zero(), hi: dealloc_hi },
                stack: StackBound { hi: if fip_strict { Some("const".to_string()) } else { None } },
            },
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
        crate::ast_visitor::expr_visitor_walk(e, &mut |sub: &Expr| {
            if Arc::ptr_eq(sub, &root) {
                return VisitorControlFlow::Recurse;
            }
            if skip.iter().any(|s| Arc::ptr_eq(sub, s)) || is_ghost(sub) {
                return VisitorControlFlow::Return;
            }
            if is_structured(sub) {
                found.push(sub.clone());
                return VisitorControlFlow::Return;
            }
            VisitorControlFlow::Recurse
        });
        for sub in found {
            self.effects(&sub, out);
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
        if is_ghost(e) {
            return;
        }
        match &e.x {
            ExprX::If(cond, then, els) => {
                let mut skip: Vec<&Expr> = vec![then];
                if let Some(els) = els {
                    skip.push(els);
                }
                self.children(e, &skip, out);
                let cond = self.term(cond);
                let then = Box::new(self.body(then));
                let els = els.as_ref().map(|els| Box::new(self.body(els)));
                out.push(Body::If { cond, then, els });
            }
            ExprX::Match(_, arms, _) => {
                let skip: Vec<&Expr> = arms.iter().flat_map(|a| [&a.x.guard, &a.x.body]).collect();
                self.children(e, &skip, out);
                let arms = arms
                    .iter()
                    .map(|a| Arm { guard: self.term(&a.x.guard), body: self.body(&a.x.body) })
                    .collect();
                out.push(Body::Match { arms });
            }
            ExprX::Loop { is_for_loop, label, cond, body, invs, decrease, .. } => {
                // the condition is evaluated on every iteration
                let mut inner = Vec::new();
                if let Some(cond) = cond {
                    self.effects(cond, &mut inner);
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
                    iters: None,
                    inv_mentions_counter: invs.iter().any(|inv| mentions_counter(&inv.inv)),
                    body: Self::seq(inner),
                })));
            }
            ExprX::Call { target, args, .. } => {
                self.children(e, &[], out);
                match target {
                    CallTarget::Fun(kind, fun, ..) => {
                        let mode = self.funs.get(fun).map(|f| f.x.mode);
                        if is_nonstatic_call(fun) {
                            let callee = match args.first().and_then(var_name) {
                                Some(x) if self.params.contains(&x) => Callee::Param(x),
                                Some(x) => Callee::Local(x),
                                None => Callee::Unknown,
                            };
                            let args = args.iter().skip(1).map(|a| self.arg(a)).collect();
                            out.push(Body::Call(CallRec {
                                callee,
                                args,
                                site: site_of(&e.span),
                                is_alloc_source: false,
                            }));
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
                            let args = args.iter().map(|a| self.arg(a)).collect();
                            out.push(Body::Call(CallRec {
                                callee: Callee::Fun { id: self.fun_id(fun), resolved },
                                args,
                                site: site_of(&e.span),
                                is_alloc_source,
                            }));
                        }
                    }
                    CallTarget::FnSpec(_)
                    | CallTarget::BuiltinSpecFun(..)
                    | CallTarget::AssumeExternal => {}
                }
            }
            ExprX::ChargeDeallocations(amount) => {
                let amount = Some(self.term(amount));
                out.push(Body::Charge {
                    label: "dealloc".to_string(),
                    amount,
                    origin: "implicit_drop".to_string(),
                });
            }
            ExprX::Assign { charge_drop, .. } => {
                self.children(e, &[], out);
                if *charge_drop {
                    out.push(Body::Charge {
                        label: "dealloc".to_string(),
                        amount: None,
                        origin: "assign_drop".to_string(),
                    });
                }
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
                let id = format!("{}@{}:{}:{}", self.cur, site.file, site.line, site.col);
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
                        typ: typ_to_diagnostic_str(&p.a),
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
                let body = self.body(body);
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
                typ: typ_to_diagnostic_str(&p.x.typ),
                callable: p.x.mode == Mode::Exec
                    && (is_function_typ(&p.x.typ) || called.contains(&*p.x.name.0)),
                grade: None,
            })
            .collect();
        self.cur = id.clone();
        self.params = params.iter().map(|p| p.name.clone()).collect();
        self.callable = params.iter().filter(|p| p.callable).map(|p| p.name.clone()).collect();
        // locals called as function values are callable too
        self.callable.extend(called.iter().cloned());
        let row = self.row(&x.allocates, &x.deallocations, x.attrs.fip, x.attrs.fip_strict);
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
        let body = match &x.body {
            Some(b) if with_body && !skip_body => Some(self.body(b)),
            _ => None,
        };
        self.stable = None;
        FunctionRec {
            id,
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
            row,
            may,
            terminates: !x.attrs.exec_allows_no_decreases_clause,
            unwind,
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
fn is_structured(e: &Expr) -> bool {
    matches!(
        &e.x,
        ExprX::If(..)
            | ExprX::Match(..)
            | ExprX::Loop { .. }
            | ExprX::Call { .. }
            | ExprX::ChargeDeallocations(..)
            | ExprX::Assign { charge_drop: true, .. }
            | ExprX::Return(..)
            | ExprX::BreakOrContinue { .. }
            | ExprX::NonSpecClosure { proof_fn_modes: None, .. }
    )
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

    let mut ex = Exporter {
        funs,
        ids,
        next_opaque: 0,
        closures: Vec::new(),
        cur: String::new(),
        callable: HashSet::new(),
        params: HashSet::new(),
        stable: None,
        called: HashSet::new(),
    };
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
    let external_functions: Vec<FunctionRec> =
        externals.into_iter().map(|f| ex.function(f, false)).collect();

    let local_dts: HashSet<&Dt> = local.datatypes.iter().map(|d| &d.x.name).collect();
    let mut drop_types: Vec<DropType> = merged
        .datatypes
        .iter()
        .filter(|d| local_dts.contains(&d.x.name))
        .filter_map(|d| match &d.x.name {
            Dt::Path(p) => Some(DropType {
                datatype: path_as_friendly_rust_name(p),
                drop_glue: d
                    .x
                    .drop_glue
                    .as_ref()
                    .map(|ts| ts.iter().map(typ_to_diagnostic_str).collect()),
            }),
            Dt::Tuple(_) => None,
        })
        .collect();
    drop_types.sort_by(|a, b| a.datatype.cmp(&b.datatype));

    let mut closures = std::mem::take(&mut ex.closures);
    closures.sort_by(|a, b| a.id.cmp(&b.id));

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
        ],
        functions,
        external_functions,
        closures,
        drop_types,
    }
}
