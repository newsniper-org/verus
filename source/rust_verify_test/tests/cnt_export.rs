#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// `-V emit-cnt=<path>`: the `verus-cnt-exchange` export of a crate's allocation and deallocation
// bounds and of the control structure of its exec bodies (vir/src/cnt_export.rs)

use vir::cnt_export::{Arg, Body, CallRec, Callee, Exchange, FunctionRec, Term};

const CODE: &str = verus_code_str! {
    use vstd::prelude::*;

    pub struct Node { pub val: u64, pub next: Option<Box<Node>> }

    #[verifier::fip]
    fn halve(mut b: Box<Node>) -> (r: Box<Node>) {
        b.val = b.val / 2;
        b
    }

    #[verifier::fip]
    fn make() -> (r: Box<u64>)
        allocates 1
    {
        Box::new(3)
    }

    fn make_two(n: u64) -> (r: (Box<u64>, Box<u64>))
        allocates 2
    {
        if n > 3 {
            (make(), make())
        } else {
            (Box::new(1), make())
        }
    }

    pub fn apply<F: Fn(&u8) -> bool>(x: u8, f: F) -> (r: bool)
        requires
            vstd::alloc_check::bound_drop_alloc_free::<F>(),
            f.requires((&x,)),
        allocates 1 + 2 * call_allocations(f, (&x,))
    {
        let b = Box::new(x);
        f(&x) && f(&*b)
    }

    fn count(n: u64) -> (r: u64)
        allocates 0
    {
        let mut i: u64 = 0;
        while i < n
            invariant i <= n, allocated() == 0,
            decreases n - i,
        {
            i = i + 1;
        }
        i
    }
};

fn find<'a>(ex: &'a Exchange, id: &str) -> &'a FunctionRec {
    ex.functions.iter().find(|f| f.id.ends_with(id)).unwrap_or_else(|| {
        panic!("no function {} in {:?}", id, ex.functions.iter().map(|f| &f.id).collect::<Vec<_>>())
    })
}

fn calls(b: &Body, out: &mut Vec<String>) {
    match b {
        Body::Seq(bs) => bs.iter().for_each(|b| calls(b, out)),
        Body::If { then, els, .. } => {
            calls(then, out);
            if let Some(e) = els {
                calls(e, out);
            }
        }
        Body::Match { arms } => arms.iter().for_each(|a| calls(&a.body, out)),
        Body::Loop(l) => calls(&l.body, out),
        Body::Call(c) => out.push(match &c.callee {
            Callee::Fun { id, .. } => id.clone(),
            Callee::Param(p) => format!("param:{}", p),
            Callee::Local(l) => format!("local:{}", l),
            Callee::Unknown => "?".to_string(),
        }),
        _ => {}
    }
}

fn emit(name: &str, dir: &std::path::Path) -> (String, Exchange) {
    let path = dir.join(format!("{}.json", name));
    let opt = format!("emit-cnt={}", path.display());
    let result = verify_one_file(name, CODE.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).expect("the export does not parse");
    (text, ex)
}

#[test]
fn cnt_export_contents_and_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let (text, ex) = emit("cnt_export_contents", dir.path());
    if let Ok(p) = std::env::var("CNT_EXPORT_DUMP") {
        std::fs::write(p, &text).unwrap();
    }

    // round trip: parsing and printing again gives the same bytes
    let again = serde_json::to_string_pretty(&ex).unwrap() + "\n";
    assert_eq!(text, again);

    assert_eq!(ex.format, "verus-cnt-exchange");
    assert_eq!(ex.version, "2.7");
    assert_eq!(
        ex.labels.iter().map(|l| l.name.as_str()).collect::<Vec<_>>(),
        ["alloc", "dealloc", "stack", "rc_dup", "rc_drop", "arc_dup", "arc_drop"]
    );

    // fip: deallocations bounded by 0
    let halve = find(&ex, "halve");
    assert!(halve.attrs.fip);
    assert_eq!(halve.row.closed["dealloc"].hi, Some(Term::Int("0".into())));
    // (`#[verifier::fip]` without `allocates` is `allocates 0`)
    assert_eq!(halve.row.closed["alloc"].hi, Some(Term::Int("0".into())));

    let make = find(&ex, "make");
    assert_eq!(make.row.closed["alloc"].hi, Some(Term::Int("1".into())));

    // a branch with calls in both arms
    let make_two = find(&ex, "make_two");
    let body = make_two.body.as_ref().unwrap();
    let mut cs = vec![];
    calls(body, &mut cs);
    assert!(cs.iter().filter(|c| c.ends_with("make")).count() == 3, "{:?}", cs);
    fn has_if(b: &Body) -> bool {
        match b {
            Body::If { .. } => true,
            Body::Seq(bs) => bs.iter().any(has_if),
            _ => false,
        }
    }
    assert!(has_if(body), "{:?}", body);

    // `1 + 2 * call_allocations(f, (&x,))` splits into a closed part and a row variable
    let apply = find(&ex, "apply");
    assert_eq!(apply.row.closed["alloc"].hi, Some(Term::Int("1".into())));
    assert!(apply.row.residual.is_empty(), "{:?}", apply.row.residual);
    assert_eq!(apply.row.open_additive.len(), 1);
    let open = &apply.row.open_additive[0];
    assert_eq!(open.label, "alloc");
    assert_eq!(open.var.param, "f");
    // the tuple argument `(&x,)` is the term `x` (a shared reference is its referent in spec code)
    assert_eq!(open.var.args, vec![Term::Var("x".into())]);
    assert_eq!(open.coeff.hi, Some(Term::Int("2".into())));
    let f = apply.params.iter().find(|p| p.name == "f").unwrap();
    assert!(f.callable);
    assert!(f.grade.is_none());
    let mut cs = vec![];
    calls(apply.body.as_ref().unwrap(), &mut cs);
    assert_eq!(cs.iter().filter(|c| *c == "param:f").count(), 2, "{:?}", cs);

    // a loop whose invariant mentions the counter
    let count = find(&ex, "count");
    fn find_loop(b: &Body) -> Option<&vir::cnt_export::LoopRec> {
        match b {
            Body::Loop(l) => Some(l),
            Body::Seq(bs) => bs.iter().find_map(find_loop),
            _ => None,
        }
    }
    let l = find_loop(count.body.as_ref().unwrap()).expect("no loop");
    assert_eq!(l.source, "while");
    assert!(l.decreases);
    assert!(l.inv_mentions_counter);

    // the bounds of called functions of other crates, without bodies
    let bnew =
        ex.external_functions.iter().find(|f| f.id.contains("boxed") && f.id.ends_with("new"));
    let bnew = bnew.unwrap_or_else(|| {
        panic!("{:?}", ex.external_functions.iter().map(|f| &f.id).collect::<Vec<_>>())
    });
    assert_eq!(bnew.row.closed["alloc"].hi, Some(Term::Int("1".into())));
    assert!(ex.external_functions.iter().all(|f| f.body.is_none()));

    // only exec functions of this crate
    assert!(ex.functions.iter().all(|f| f.mode == "exec"));
    assert!(ex.drop_types.iter().any(|d| d.datatype.ends_with("Node")));
    let _ = Arg::Graded(String::new());
}

#[test]
fn cnt_export_is_deterministic() {
    let dir = tempfile::tempdir().unwrap();
    let (a, _) = emit("cnt_export_det", dir.path());
    let (b, _) = emit("cnt_export_det", dir.path());
    assert_eq!(a, b);
}

test_verify_one_file_with_options! {
    #[test] cnt_export_needs_alloc_check ["emit-cnt=/dev/null"] => verus_code! {
        fn f() {}
    } => Err(err) => assert_vir_error_msg(err, "-V emit-cnt needs -V alloc-check")
}

// a trait method impl takes its unwind spec from the declaration (exporting it used to panic in
// `unwind_spec_or_default`); the impl links to the declaration
#[test]
fn cnt_export_trait_method_impl() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        pub trait Make {
            fn make(&self) -> (r: u64)
                no_unwind
                allocates 0;
        }
        pub struct S;
        impl Make for S {
            fn make(&self) -> (r: u64) {
                1
            }
        }
    };
    let result = verify_one_file("cnt_export_trait", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    let decl = ex
        .functions
        .iter()
        .find(|f| f.kind == "trait_method_decl" && f.id.ends_with("make"))
        .unwrap_or_else(|| panic!("{}", text));
    assert!(decl.body.is_none());
    assert_eq!(decl.row.closed["alloc"].hi, Some(Term::Int("0".into())));
    let imp = ex
        .functions
        .iter()
        .find(|f| f.trait_method.as_deref() == Some(decl.id.as_str()))
        .unwrap_or_else(|| panic!("{}", text));
    assert_eq!(imp.unwind.kind, "no_unwind");
    assert!(imp.body.is_some());
}

// a `var` in a body term is a parameter that keeps its entry value; a `mut` or `&mut` parameter,
// a local, and a local that shadows a parameter are `opaque`
#[test]
fn cnt_export_body_vars_are_entry_values() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        fn take(n: u64)
            allocates 0
        {
        }
        fn f(a: u64, mut b: u64, c: &mut u64)
            allocates 0
        {
            b = 1;
            let d = a;
            take(a);
            take(b);
            take(*c);
            take(d);
            {
                let a = 7u64;
                take(a);
            }
        }
    };
    let result = verify_one_file("cnt_export_vars", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    let f = find(&ex, "::f");
    fn args(b: &Body, out: &mut Vec<Term>) {
        match b {
            Body::Seq(bs) => bs.iter().for_each(|b| args(b, out)),
            Body::Call(c) => {
                for a in c.args.iter() {
                    match a {
                        Arg::Term(t) => out.push(t.clone()),
                        Arg::Graded(g) => panic!("graded {g}"),
                    }
                }
            }
            _ => {}
        }
    }
    let mut ts = Vec::new();
    args(f.body.as_ref().unwrap(), &mut ts);
    assert_eq!(ts.len(), 5, "{}", text);
    assert_eq!(ts[0], Term::Var("a".into()), "{}", text);
    for t in &ts[1..] {
        assert!(matches!(t, Term::Opaque { .. }), "{:?} in {}", t, text);
    }
}

// format 1.1: bounds on spec values from vstd's axioms for the argument's type, the iterations
// of a `for` loop over a range, `requires`, and the definitions of applied spec functions
#[test]
fn cnt_export_1_1_facts() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        spec fn two() -> int { 2 }
        fn drop_box(b: Box<u64>)
            deallocates 1
        {
        }
        fn frees(n: u64)
            requires n < 100,
            deallocates n
        {
            for i in 0..n
                invariant deallocated() == i,
            {
                let b = Box::new(i);
            }
        }
        fn uses()
            allocates two()
        {
        }
        fn eat<F>(f: F) deallocates vstd::alloc_check::drop_deallocations(f) { }
        fn generic<T: Copy>(t: T) deallocates 0 {
            eat(t);
        }
        fn closure_copy() deallocates 0 {
            let c = |x: u64| -> (y: u64) deallocates 0 { x };
            eat(c);
        }
    };
    let result = verify_one_file("cnt_export_1_1", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    assert_eq!(ex.version, "2.7");
    // the implicit drop of `b`: drop_deallocations(b) is exactly 1 for a Box<u64>
    fn charges(b: &Body, out: &mut Vec<Term>) {
        match b {
            Body::Seq(bs) => bs.iter().for_each(|b| charges(b, out)),
            Body::Loop(l) => charges(&l.body, out),
            Body::If { then, els, .. } => {
                charges(then, out);
                els.iter().for_each(|e| charges(e, out));
            }
            Body::Match { arms } => arms.iter().for_each(|a| charges(&a.body, out)),
            Body::Charge { amount: Some(t), .. } => out.push(t.clone()),
            _ => {}
        }
    }
    let mut cs = Vec::new();
    charges(find(&ex, "::drop_box").body.as_ref().unwrap(), &mut cs);
    let bounded = cs.iter().any(|t| match t {
        Term::App { fun, bound: Some(b), .. } => {
            fun.ends_with("drop_deallocations")
                && b.lo.as_deref() == Some("1")
                && b.hi.as_deref() == Some("1")
        }
        _ => false,
    });
    assert!(bounded, "{:?} in {}", cs, text);
    // the loop runs at most `n - 0` complete iterations
    let frees = find(&ex, "::frees");
    assert_eq!(frees.requires.len(), 1, "{}", text);
    fn find_loop(b: &Body) -> Option<&vir::cnt_export::LoopRec> {
        match b {
            Body::Seq(bs) => bs.iter().find_map(find_loop),
            Body::Loop(l) => Some(l),
            Body::Match { arms } => arms.iter().find_map(|a| find_loop(&a.body)),
            Body::If { then, els, .. } => {
                find_loop(then).or_else(|| els.as_ref().and_then(|e| find_loop(e)))
            }
            _ => None,
        }
    }
    let l = find_loop(frees.body.as_ref().unwrap()).unwrap_or_else(|| panic!("{}", text));
    let iters = l.iters.as_ref().unwrap_or_else(|| panic!("no iters in {}", text));
    let hi = format!("{:?}", iters.hi);
    assert!(hi.contains("Var(\"n\")"), "{}", hi);
    // `two`'s definition
    let two = ex.spec_functions.iter().find(|f| f.id.ends_with("::two"));
    assert_eq!(two.map(|f| &f.body), Some(&Term::Int("2".into())), "{}", text);
    // a call's instance of the callee's `drop_deallocations::<F>`: 0 for `T: Copy` (the
    // caller's bound) and for a closure that rustc found `Copy`
    for caller in ["generic", "closure_copy"] {
        let f = find(&ex, caller);
        fn calls<'a>(b: &'a Body, out: &mut Vec<&'a CallRec>) {
            match b {
                Body::Seq(bs) => bs.iter().for_each(|b| calls(b, out)),
                Body::Call(c) => out.push(c),
                _ => {}
            }
        }
        let mut cs = Vec::new();
        calls(f.body.as_ref().unwrap(), &mut cs);
        let eat = cs
            .iter()
            .find(|c| matches!(&c.callee, Callee::Fun { id, .. } if id.ends_with("eat")))
            .unwrap_or_else(|| panic!("no call of eat in {}", text));
        assert_eq!(eat.app_bounds.len(), 1, "{}", text);
        let b = &eat.app_bounds[0];
        assert!(b.fun.ends_with("drop_deallocations"), "{}", text);
        assert_eq!(b.typ_args, eat.typ_args, "{}", text);
        assert_eq!(b.bound.hi.as_deref(), Some("0"), "{}", text);
    }
}

/// RC counts (format 1.2): `vstd::cnt` markers become rows, and `Rc`/`Arc` clones and drops
/// become charges. The functions are the ground truth set for `verus-cnt`: the bounds of a
/// function named `*_ok` hold, those of `*_bad` and `*_np` do not (Verus does not check them).
/// `CNT_EXPORT_RC_DUMP=<path>` writes the export.
const RC_CODE: &str = verus_code_str! {
    use vstd::prelude::*;
    use vstd::cnt::*;
    use std::rc::Rc;
    use std::sync::Arc;

    pub struct Pair { pub a: Rc<u64>, pub b: Rc<u64> }

    fn dup_ok(r: &Rc<u64>) -> (s: Rc<u64>)
        ensures counts(RcLabel::RcDup, 1, 1), counts(RcLabel::RcDrop, 0, 0),
    { r.clone() }

    fn dup_bad(r: &Rc<u64>) -> (s: Rc<u64>)
        ensures counts_at_most(RcLabel::RcDup, 0),
    { r.clone() }

    fn arc_dup_ok(a: &Arc<u64>) -> (b: Arc<u64>)
        ensures counts(RcLabel::ArcDup, 1, 1), counts(RcLabel::RcDup, 0, 0),
    { a.clone() }

    fn drop_ok(r: Rc<u64>)
        ensures counts(RcLabel::RcDrop, 1, 1), counts(RcLabel::ArcDrop, 0, 0),
    { }

    fn drop_bad(r: Rc<u64>)
        ensures counts_at_most(RcLabel::RcDrop, 0),
    { }

    fn drop_box_ok(b: Box<Rc<u64>>)
        ensures counts(RcLabel::RcDrop, 1, 1),
    { }

    fn drop_nested_ok(r: Rc<Rc<u64>>)
        ensures counts(RcLabel::RcDrop, 1, 2),
    { }

    // the inner `Rc` is dropped too when `r` was the last reference
    fn drop_nested_np(r: Rc<Rc<u64>>)
        ensures counts(RcLabel::RcDrop, 1, 1),
    { }

    fn drop_option_ok(o: Option<Rc<u64>>)
        ensures counts(RcLabel::RcDrop, 0, 1),
    { }

    fn drop_pair_ok(p: Pair)
        ensures counts(RcLabel::RcDrop, 2, 2),
    { }

    fn two_dups_ok(r: &Rc<u64>)
        ensures counts(RcLabel::RcDup, 2, 2), counts(RcLabel::RcDrop, 2, 2),
    {
        let a = r.clone();
        let b = r.clone();
    }

    fn calls_ok(r: &Rc<u64>)
        ensures counts(RcLabel::RcDup, 2, 2),
    {
        let a = dup_ok(r);
        let b = dup_ok(r);
    }

    fn cond_ok(r: &Rc<u64>, c: bool)
        ensures counts(RcLabel::RcDup, 0, 1),
    {
        if c {
            let a = r.clone();
        }
    }

    fn cond_np(r: &Rc<u64>, c: bool)
        ensures counts_at_least(RcLabel::RcDup, 1),
    {
        if c {
            let a = r.clone();
        }
    }

    fn loop_ok(r: &Rc<u64>, n: u64)
        requires n < 10,
        ensures counts(RcLabel::RcDup, 0, n as int),
    {
        for i in 0..n {
            let a = r.clone();
        }
    }

    fn vec_np(v: Vec<Rc<u64>>)
        ensures counts_at_most(RcLabel::RcDrop, 0),
    { }

    // `as` keeps the low bits: `n == 256` meets the requires, and the loop clones 256 times
    fn cast_requires_np(r: &Rc<u64>, n: u64)
        requires (n as u8) == 0,
        ensures counts_at_most(RcLabel::RcDup, 0),
    {
        for i in 0..n {
            let a = r.clone();
        }
    }

    // `n as usize` for `n == -1` is `usize::MAX`: the loop clones `usize::MAX` times
    fn cast_range_np(r: &Rc<u64>, n: i64)
        requires n < 0,
        ensures counts_at_most(RcLabel::RcDup, 0),
    {
        for i in 0..(n as usize) {
            let a = r.clone();
        }
    }

    // spec `add` wraps: `n == u64::MAX` meets the requires
    fn wrapping_add_np(r: &Rc<u64>, n: u64)
        requires add(n, 1) == 0,
        ensures counts_at_most(RcLabel::RcDup, 0),
    {
        for i in 0..n {
            let a = r.clone();
        }
    }

    // a cast that keeps every value stays a term
    fn cast_lossless_ok(r: &Rc<u64>, n: u32)
        requires n < 10,
        ensures counts(RcLabel::RcDup, 0, n as int),
    {
        for i in 0..(n as usize) {
            let a = r.clone();
        }
    }
};

#[test]
fn cnt_export_rc_counts() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("rc.json");
    let opt = format!("emit-cnt={}", path.display());
    let result = verify_one_file("cnt_export_rc", RC_CODE.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    if let Ok(p) = std::env::var("CNT_EXPORT_RC_DUMP") {
        std::fs::write(p, &text).unwrap();
    }
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    // a marker becomes the row's interval
    let dup = find(&ex, "::dup_ok");
    let iv = &dup.row.closed["rc_dup"];
    assert_eq!((&iv.lo, iv.hi.as_ref()), (&Term::Int("1".into()), Some(&Term::Int("1".into()))));
    // a clone of an `Rc`: one increment (Verus treats the clone as the identity; -V emit-cnt
    // marks it)
    let body = format!("{:?}", dup.body);
    assert!(
        body.contains("label: \"rc_dup\", amount: Some(Int(\"1\")), origin: \"clone\""),
        "{body}"
    );
    let body = format!("{:?}", find(&ex, "::arc_dup_ok").body);
    assert!(body.contains("label: \"arc_dup\", amount: Some(Int(\"1\"))"), "{body}");
    // dropping an `Rc<u64>`: one decrement; a `Pair`: two
    for (f, n) in [("::drop_ok", "1"), ("::drop_pair_ok", "2")] {
        let body = format!("{:?}", find(&ex, f).body);
        assert!(
            body.contains(&format!("label: \"rc_drop\", amount: Some(Int(\"{n}\"))")),
            "{f}: {body}"
        );
    }
    // rust paths: of the crate's own functions, of impls by their self type and trait (not
    // their position in the module), of vstd's
    assert_eq!(dup.rust_path.as_deref(), Some("test_crate::dup_ok"));
    let rust_path = |id_end: &str| {
        let f = ex.external_functions.iter().find(|f| f.id.ends_with(id_end)).unwrap();
        f.rust_path.clone().unwrap()
    };
    assert_eq!(
        rust_path("collect::impl&%0::into_iter"),
        "<I as core::iter::traits::collect::IntoIterator>::into_iter"
    );
    assert!(
        rust_path("::next").starts_with("vstd::std_specs::iter::VerusForLoopWrapper::<"),
        "{}",
        rust_path("::next")
    );
    // external functions state no RC bounds (but `Rc`'s and `Arc`'s `clone`): `verus-cnt` takes
    // them from declarations or as unbounded
    for f in ex.external_functions.iter() {
        let rc = f.row.closed.keys().any(|l| l != "alloc" && l != "dealloc");
        assert!(!rc || f.id.ends_with("::clone"), "{}", f.id);
    }
    // a cast that can lose a value (`n as u8`, `i64 as usize`) and wrapping arithmetic (spec
    // `add`) are opaque, not the identity or the integers' `+`; a cast that keeps every value
    // (`u32 as usize`) is the identity
    fn loop_iters(b: &Body) -> Vec<String> {
        match b {
            Body::Seq(bs) => bs.iter().flat_map(loop_iters).collect(),
            Body::If { then, els, .. } => {
                let mut v = loop_iters(then);
                v.extend(els.iter().flat_map(|e| loop_iters(e)));
                v
            }
            Body::Match { arms } => arms.iter().flat_map(|a| loop_iters(&a.body)).collect(),
            Body::Loop(l) => vec![format!("{:?}", l.iters)],
            _ => vec![],
        }
    }
    for f in ["::cast_requires_np", "::wrapping_add_np"] {
        let r = format!("{:?}", find(&ex, f).requires);
        assert!(r.contains("Opaque") && !r.contains("Var(\"n\")"), "{f}: {r}");
    }
    let it = loop_iters(find(&ex, "::cast_range_np").body.as_ref().unwrap());
    assert!(it.len() == 1 && it[0].contains("Opaque") && !it[0].contains("Var(\"n\")"), "{it:?}");
    let it = loop_iters(find(&ex, "::cast_lossless_ok").body.as_ref().unwrap());
    assert!(it.len() == 1 && !it[0].contains("Opaque") && it[0].contains("Var(\"n\")"), "{it:?}");
}

// format 2.1: a bound specification's method bound is in `method_bounds`; vstd's axiom
// `T: FbipClone ==> call_allocations(<T as Clone>::clone, (a,)) == 0` is on the call
// (`call_bounds`), also through a supertrait (`FipClone: FbipClone`)
#[test]
fn cnt_export_method_and_call_bounds() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::alloc_check::*;

        fn dup<T: Clone with { fn clone(&self) -> Self allocates 0; fn drop allocates 0; }>(x: &T) -> (r: (T, T))
            allocates 0
        {
            (x.clone(), x.clone())
        }

        fn counted<T: FbipClone>(a: &T) -> T allocates 0 {
            a.clone()
        }

        fn counted_sup<T: FipClone>(a: &T) -> T allocates 0 {
            a.clone()
        }

        fn unbounded<T: Clone>(a: &T) -> T {
            a.clone()
        }
    };
    let result = verify_one_file("cnt_export_bounds", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    assert_eq!(ex.version, "2.7");

    let dup = find(&ex, "::dup");
    let mb = dup
        .method_bounds
        .iter()
        .find(|m| m.label == "alloc" && m.fun.ends_with("Clone::clone"))
        .unwrap_or_else(|| panic!("{:?}", dup.method_bounds));
    assert_eq!(mb.params.len(), 1);
    assert_eq!(mb.hi, Term::Int("0".into()));

    fn first_call(b: &Body) -> Option<&CallRec> {
        match b {
            Body::Call(c) => Some(c),
            Body::Seq(bs) => bs.iter().find_map(first_call),
            _ => None,
        }
    }
    for (name, expect) in [("counted", true), ("counted_sup", true), ("unbounded", false)] {
        let f = find(&ex, &format!("::{}", name));
        let c = first_call(f.body.as_ref().unwrap()).unwrap_or_else(|| panic!("{}", text));
        let alloc = c.call_bounds.iter().find(|m| m.label == "alloc");
        assert_eq!(alloc.is_some(), expect, "{}: {:?}", name, c.call_bounds);
        if let Some(m) = alloc {
            assert!(m.fun.ends_with("Clone::clone"), "{:?}", m);
            assert_eq!(m.hi, Term::Int("0".into()));
        }
    }
}

// format 2.2: a spec definition that mentions its type parameters is in
// `generic_spec_functions`; an application of a spec function into an unsigned type is at least 0
#[test]
fn cnt_export_generic_spec_functions() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        pub open spec fn gen_cost<T>(s: Seq<T>) -> nat {
            s.len()
        }

        fn f<T>(v: &Vec<T>) -> u64
            allocates gen_cost::<T>(v@)
        {
            0
        }
    };
    let result = verify_one_file("cnt_export_generic", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    let g = ex
        .generic_spec_functions
        .iter()
        .find(|s| s.id.ends_with("gen_cost"))
        .unwrap_or_else(|| panic!("{}", text));
    assert_eq!(g.typ_params, ["T"]);
    assert_eq!(g.params, ["s"]);
    assert!(!ex.spec_functions.iter().any(|s| s.id.ends_with("gen_cost")));
    let f = find(&ex, "::f");
    match &f.row.closed["alloc"].hi {
        Some(Term::App { fun, typ_args, bound: Some(b), .. }) => {
            assert!(fun.ends_with("gen_cost"));
            assert_eq!(typ_args, &["T"]);
            assert_eq!(b.lo.as_deref(), Some("0"));
        }
        other => panic!("{:?}", other),
    }
}

// format 2.3: a call of an immutable local that a closure expression initializes names the
// closure; a `mut` local does not
#[test]
fn cnt_export_local_closure_calls() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn call_it() deallocates 1 {
            let f = |b: Box<u64>| -> (r: u64) deallocates 1 { *b };
            let y = f(Box::new(3));
        }

        fn call_mut() {
            let mut f = |b: Box<u64>| -> (r: u64) deallocates 1 { *b };
            let g = &mut f;
            let y = f(Box::new(3));
        }
    };
    let result =
        verify_one_file("cnt_export_local_closures", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    assert_eq!(ex.version, "2.7");
    fn local_call(b: &Body) -> Option<&CallRec> {
        match b {
            Body::Call(c) if matches!(c.callee, Callee::Local(_)) => Some(c),
            Body::Seq(bs) => bs.iter().find_map(local_call),
            _ => None,
        }
    }
    let call_it = find(&ex, "::call_it");
    let c = local_call(call_it.body.as_ref().unwrap()).unwrap_or_else(|| panic!("{}", text));
    let id = c.closure.as_deref().unwrap_or_else(|| panic!("{}", text));
    assert!(ex.closures.iter().any(|cl| cl.id == id), "{}", text);
    let call_mut = find(&ex, "::call_mut");
    let c = local_call(call_mut.body.as_ref().unwrap()).unwrap_or_else(|| panic!("{}", text));
    assert_eq!(c.closure, None);
}

// a loop with one integer `decreases d` completes at most `d0` iterations (`d0`: `d` at entry,
// with the locals declared before the loop at their initial values); one more start where the
// condition costs something; none where a local is touched between its declaration and the loop
#[test]
fn cnt_export_decreases_bounds_iterations() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn counted(n: u64) deallocates n {
            let mut i: u64 = 0;
            while i < n
                invariant i <= n, deallocated() == i,
                decreases n - i,
            {
                let b = Box::new(i);
                i = i + 1;
            }
        }

        fn touched(n: u64) {
            let mut i: u64 = 0;
            i = 1;
            while i < n
                decreases n - i,
            {
                i = i + 1;
            }
        }
    };
    let result =
        verify_one_file("cnt_export_decreases", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    fn the_loop(b: &Body) -> Option<&vir::cnt_export::LoopRec> {
        match b {
            Body::Loop(l) => Some(l),
            Body::Seq(bs) => bs.iter().find_map(the_loop),
            _ => None,
        }
    }
    let l = the_loop(find(&ex, "::counted").body.as_ref().unwrap()).unwrap();
    let n_minus_0 = Term::Sub(Box::new(Term::Var("n".into())), Box::new(Term::Int("0".into())));
    let hi = l.iters.as_ref().and_then(|i| i.hi.clone()).unwrap_or_else(|| panic!("{}", text));
    assert_eq!(
        hi,
        Term::Ite(
            Box::new(Term::Le(Box::new(Term::Int("0".into())), Box::new(n_minus_0.clone()))),
            Box::new(n_minus_0),
            Box::new(Term::Int("0".into())),
        )
    );
    let l = the_loop(find(&ex, "::touched").body.as_ref().unwrap()).unwrap();
    assert_eq!(l.iters, None);
}

// `seq_clone_allocates::<T>` is 0 where `T`'s `Clone` impl allocates 0 (vstd's
// `lemma_seq_clone_allocates_zero`), also at a call's type arguments (`app_bounds`); dropping a
// `Vec` of elements whose drop cannot deallocate deallocates at most 1
#[test]
fn cnt_export_seq_clone_and_vec_drop_bounds() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn copy(v: &Vec<u8>) -> (r: Vec<u8>)
            allocates 1
        {
            v.clone()
        }

        fn drop_it(v: Vec<u8>) deallocates 1 {
        }
    };
    let result =
        verify_one_file("cnt_export_seq_clone", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    fn first_call(b: &Body) -> Option<&CallRec> {
        match b {
            Body::Call(c) => Some(c),
            Body::Seq(bs) => bs.iter().find_map(first_call),
            _ => None,
        }
    }
    let c = first_call(find(&ex, "::copy").body.as_ref().unwrap()).unwrap();
    let b = c
        .app_bounds
        .iter()
        .find(|b| b.fun.ends_with("seq_clone_allocates") && b.typ_args == ["u8"])
        .unwrap_or_else(|| panic!("{:?}", c.app_bounds));
    assert_eq!((b.bound.lo.as_deref(), b.bound.hi.as_deref()), (Some("0"), Some("0")));
    // the drop charge of `v`: `drop_deallocations::<Vec<u8>>(v)` in [0, 1]
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    fn find_app<'a>(v: &'a serde_json::Value, f: &str) -> Option<&'a serde_json::Value> {
        match v {
            serde_json::Value::Object(m) => {
                if let Some(a) = m.get("app") {
                    if a["fun"].as_str().is_some_and(|s| s.ends_with(f)) {
                        return Some(a);
                    }
                }
                m.values().find_map(|x| find_app(x, f))
            }
            serde_json::Value::Array(a) => a.iter().find_map(|x| find_app(x, f)),
            _ => None,
        }
    }
    let drop_it = v["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with("::drop_it")));
    let app = find_app(&drop_it.unwrap()["body"], "drop_deallocations").unwrap();
    assert_eq!(app["bound"], serde_json::json!({ "lo": "0", "hi": "1" }), "{}", text);
}

// a loop's `invariant` / `ensures` bounds on the counters where it exits (`exit_bounds`): a
// local's own bound is substituted (`deallocated() <= i`, `i <= n`), a `for` loop's wrapped
// invariant is read, and `invariant_except_break` is not used
#[test]
fn cnt_export_loop_exit_bounds() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn consume(b: Box<u64>) deallocates 1 {}

        fn while_let(v: &mut Vec<(Box<u64>, Box<u64>)>)
            requires old(v)@.len() <= 100,
            deallocates 200
        {
            while let Some((x, _)) = v.pop()
                invariant_except_break deallocated() + 2 * v@.len() <= 200,
                ensures deallocated() <= 200,
                decreases v@.len(),
            {
                consume(x);
            }
        }

        fn in_loop(v: &mut Vec<Box<u64>>, n: u64) deallocates n {
            let mut i = 0;
            while i < n
                invariant i <= n, deallocated() <= i,
                decreases n - i,
            {
                match v.pop() { Some(x) => consume(x), None => {} }
                i = i + 1;
            }
        }

        fn slice(s: &[u64]) -> (r: u64) allocates 0 deallocates 0 {
            let mut r = 0u64;
            for x in s.iter()
                invariant allocated() == 0, deallocated() == 0,
            {
                r = *x;
            }
            r
        }
    };
    let result =
        verify_one_file("cnt_export_loop_exit_bounds", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    fn find_loop(v: &serde_json::Value) -> Option<&serde_json::Value> {
        match v {
            serde_json::Value::Object(m) => {
                m.get("loop").or_else(|| m.values().find_map(find_loop))
            }
            serde_json::Value::Array(a) => a.iter().find_map(find_loop),
            _ => None,
        }
    }
    let exit_bounds = |name: &str| {
        let f = v["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
            .unwrap();
        find_loop(&f["body"]).unwrap()["exit_bounds"].clone()
    };
    use serde_json::json;
    assert_eq!(exit_bounds("::while_let"), json!([{ "label": "dealloc", "hi": { "int": "200" } }]));
    assert_eq!(exit_bounds("::in_loop"), json!([{ "label": "dealloc", "hi": { "var": "n" } }]));
    assert_eq!(
        exit_bounds("::slice"),
        json!([
            { "label": "alloc", "lo": { "int": "0" }, "hi": { "int": "0" } },
            { "label": "dealloc", "lo": { "int": "0" }, "hi": { "int": "0" } }
        ])
    );
}

// bounds from vstd's axioms at a call: `iter_next_cost::<Range<u8>>` is 0 (its axiom needs
// `u8: Step`, which vstd's `impl StepSpec for u8` shows), `hash_lookup_cost` (an axiom with
// two parameters) is 0, `seq_contains_allocates::<T>` is 0 for `T: FipPartialEq` (each `eq`
// counts 0) and `ord_is_fbip::<T>()` holds for `T: FipOrd`; none of these for a plain
// `T: PartialEq` / `T: Ord`
#[test]
fn cnt_export_vstd_cost_axioms() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use std::collections::HashMap;
        use vstd::alloc_check::{FipOrd, FipPartialEq};

        fn next(r: &mut core::ops::Range<u8>) allocates 0 {
            broadcast use vstd::std_specs::range::group_range_axioms;
            let _x = r.next();
        }

        fn lookup(m: &HashMap<u64, u64>, k: &u64) -> bool allocates 0 {
            broadcast use vstd::std_specs::hash::group_hash_axioms;
            m.contains_key(k)
        }

        #[verifier::fip]
        fn has<T: FipPartialEq>(s: &[T], x: &T) -> bool {
            s.contains(x)
        }

        fn has_any<T: PartialEq>(s: &[T], x: &T) -> bool {
            s.contains(x)
        }

        #[verifier::fip]
        fn sort_it<T: FipOrd>(v: &mut [T])
            requires vstd::laws_cmp::obeys_cmp::<T>(),
        {
            v.sort_unstable();
        }

        fn sort_any<T: Ord>(v: &mut [T])
            requires vstd::laws_cmp::obeys_cmp::<T>(),
        {
            v.sort_unstable();
        }
    };
    let result =
        verify_one_file("cnt_export_vstd_cost_axioms", code.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).unwrap();
    fn first_call(b: &Body) -> Option<&CallRec> {
        match b {
            Body::Call(c) => Some(c),
            Body::Seq(bs) => bs.iter().find_map(first_call),
            _ => None,
        }
    }
    let bounds = |name: &str| -> Vec<(String, Vec<String>, Option<String>, Option<String>)> {
        let c = first_call(find(&ex, name).body.as_ref().unwrap()).unwrap();
        c.app_bounds
            .iter()
            .map(|b| {
                let f = b.fun.rsplit("::").next().unwrap().to_string();
                (f, b.typ_args.clone(), b.bound.lo.clone(), b.bound.hi.clone())
            })
            .collect()
    };
    let has = |name: &str, f: &str, lo: &str, hi: &str| {
        bounds(name)
            .iter()
            .any(|b| b.0 == f && b.2.as_deref() == Some(lo) && b.3.as_deref() == Some(hi))
    };
    assert!(has("::next", "iter_next_cost", "0", "0"), "{:?}", bounds("::next"));
    assert!(has("::lookup", "hash_lookup_cost", "0", "0"), "{:?}", bounds("::lookup"));
    assert!(has("::has", "seq_contains_allocates", "0", "0"), "{:?}", bounds("::has"));
    assert!(has("::sort_it", "ord_is_fbip", "1", "1"), "{:?}", bounds("::sort_it"));
    assert!(
        !bounds("::has_any")
            .iter()
            .any(|b| b.0 == "seq_contains_allocates" || b.0 == "partial_eq_is_fip"),
        "{:?}",
        bounds("::has_any")
    );
    assert!(
        !bounds("::sort_any").iter().any(|b| b.0 == "ord_is_fbip" || b.0 == "ord_is_fip"),
        "{:?}",
        bounds("::sort_any")
    );
}

// format 2.5: a drop flag's value is the path condition under which the value was not moved, a
// `match` whose arms leave a flag differently gets arm conditions (`taken`), a variant test
// on a scrutinee the arms decide is that arm's fact, and a closure argument is named
// (`arg_closures`)
#[test]
fn cnt_export_drop_flags_and_closure_args() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn consume(b: Box<u64>) deallocates 1 {}

        fn cond_move(b: Box<u64>, c: bool) -> (r: Option<Box<u64>>)
            deallocates deallocates_when(1int, !c)
        {
            if c { Some(b) } else { None }
        }

        fn match_move(o: Option<Box<u64>>) deallocates 1 {
            match o {
                Some(b) => consume(b),
                None => {}
            }
        }

        enum E { A(Box<u64>), B(Box<u64>), C }
        fn take(e: E) -> (r: Option<Box<u64>>) deallocates 0 {
            match e {
                E::A(x) | E::B(x) => Some(x),
                E::C => None,
            }
        }

        fn b3(o: Option<u64>) -> (r: u64) deallocates 0 {
            o.unwrap_or_else(|| -> (y: u64) deallocates 0 { 0 })
        }

        fn id(x: u64) -> (y: u64) deallocates 0 { x }
        fn fn_item(o: Option<u64>) -> (r: Option<u64>) deallocates 0 { o.map(id) }
    };
    let result = verify_one_file(
        "cnt_export_drop_flags_and_closure_args",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).expect("the export does not parse");
    assert_eq!(ex.version, "2.7");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let body = |name: &str| {
        let f = v["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
            .unwrap();
        serde_json::to_string(&f["body"]).unwrap()
    };
    // no drop flag is left opaque, and the flag of `b` is `!c`
    for f in ["::cond_move", "::match_move", "::take"] {
        assert!(!body(f).contains("\"drop_flag\""), "{f}: {}", body(f));
    }
    assert!(body("::cond_move").contains(r#"{"ite":[{"not":{"var":"c"}},{"app""#));
    // the arms of the `match`es that move get conditions
    for f in ["::match_move", "::take"] {
        assert!(body(f).contains("\"taken\""), "{f}: {}", body(f));
    }
    // in `take`, the variant tests of the drops after the match are decided by the arms: `e`
    // is opaque only as the argument of the two `drop_deallocations`
    let t = body("::take");
    assert_eq!(t.matches("\"free_vars\":[\"e\"]").count(), 2, "{t}");
    assert_eq!(t.matches("drop_deallocations").count(), 2, "{t}");
    // the closure passed to `unwrap_or_else`
    assert!(body("::b3").contains("\"arg_closures\":[null,\""), "{}", body("::b3"));
    // a function item argument
    assert!(body("::fn_item").contains("\"arg_closures\":[null,\"fn:"), "{}", body("::fn_item"));
}

#[test]
fn cnt_export_entry_referents_and_axioms() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::std_specs::vec::spec_vec_capacity;

        #[verifier::fip]
        fn push_spare(v: &mut Vec<u64>)
            requires
                old(v)@.len() < spec_vec_capacity(&*old(v)),
        {
            v.push(1);
            let _ = v.pop();
        }

        #[verifier::fip]
        fn compose<F: Fn(u64) -> u64, G: Fn(u64) -> u64>(f: &F, g: &G, x: u64) -> (r: u64)
            requires
                f.requires((x,)),
                forall|y: u64| g.requires((y,)),
                !(*f).deallocates(x),
                forall|y: u64| !(*g).deallocates(y),
                forall|y: u64| (*g).allocations(y) == 0,
            allocates
                (*f).allocations(x),
        {
            let y = f(x);
            g(y)
        }
    };
    let result = verify_one_file(
        "cnt_export_entry_referents_and_axioms",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let ex: Exchange = serde_json::from_str(&text).expect("the export does not parse");
    assert_eq!(ex.version, "2.7");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let fun = |name: &str| {
        v["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
            .unwrap()
            .clone()
    };
    // the referent of `v` at entry is `var v` in the requires and at the first call; the second
    // call sees it after `push`
    let p = fun("::push_spare");
    let req = serde_json::to_string(&p["requires"]).unwrap();
    assert!(!req.contains("opaque"), "{req}");
    assert_eq!(req.matches(r#"{"var":"v"}"#).count(), 2, "{req}");
    let calls = p["body"]["seq"].as_array().unwrap();
    assert_eq!(calls[0]["call"]["args"][0]["term"], serde_json::json!({ "var": "v" }));
    assert!(calls[1]["call"]["args"][0]["term"].get("opaque").is_some());
    // the capacity axiom
    let ax = serde_json::to_string(&v["lin_axioms"]).unwrap();
    assert!(ax.contains("axiom_spec_capacity"), "{ax}");
    // the bounds on `g` for all arguments
    let mb = serde_json::to_string(&fun("::compose")["method_bounds"]).unwrap();
    assert!(mb.contains(r#""fun":"param:g","typ_args":[],"label":"alloc""#), "{mb}");
    assert!(mb.contains(r#""fun":"param:g","typ_args":[],"label":"dealloc""#), "{mb}");
}

// format 2.7, the code of the four functions that `verus-cnt` could not decide before
const CODE_2_7: &str = verus_code_str! {
    use vstd::prelude::*;
    use core::fmt::{Display, Formatter, Error};
    use std::rc::Rc;

    fn boxes(n: usize) -> (r: Vec<Box<usize>>)
        allocates 1 + n
    {
        broadcast use vstd::std_specs::vec::group_vec_axioms;
        let mut v: Vec<Box<usize>> = Vec::with_capacity(n);
        for i in 0..n
            invariant
                v@.len() == i,
                n <= vstd::std_specs::vec::spec_vec_capacity(&v),
                allocated() <= 1 + i,
        {
            v.push(Box::new(i));
        }
        v
    }

    // not at the loop's exit: the range starts at 1, the loop breaks, the end is a cast
    fn from_one(n: usize) requires 1 <= n, allocates n {
        for i in 1..n
            invariant allocated() <= i,
        {
            let b = Box::new(i);
        }
    }

    fn breaks(n: usize) allocates n {
        for i in 0..n
            invariant allocated() <= i,
        {
            if i == 3 { break; }
            let b = Box::new(i);
        }
    }

    fn cast_end(m: u64) allocates m {
        for i in 0..(m as usize)
            invariant allocated() <= i,
        {
            let b = Box::new(i);
        }
    }

    fn clone_rc(o: &Option<Rc<u8>>) -> (res: Option<Rc<u8>>)
        allocates 0
    {
        o.clone()
    }

    fn clone_box(o: &Option<Box<u8>>) -> (res: Option<Box<u8>>)
        allocates 1
    {
        o.clone()
    }

    fn drop_vec() deallocates 1 {
        let mut v: Vec<u64> = Vec::new();
        v.push(1);
    }

    pub struct P(pub u8, pub bool, pub char);

    impl Display for P {
        fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error>
            allocates 0
        {
            write!(f, "{} {:?} {:x} {:#b} {}", self.0, self.1, self.0, self.0, self.2)
        }
    }

    pub struct Literal;

    impl Display for Literal {
        fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error>
            allocates 0
        {
            write!(f, "lit")
        }
    }

    pub assume_specification[ std::process::exit ](code: i32) -> !
        allocates 0 deallocates 0;

    fn quits() -> (r: u64)
        allocates 0
    {
        std::process::exit(1)
    }

    fn calls_quits() -> (r: u64)
        allocates 0
    {
        quits()
    }

    fn mut_ret(v: &mut Vec<u64>) -> (r: &mut Vec<u64>) allocates 0 { v }

    fn uses_mut_ret(v: &mut Vec<u64>) allocates 0 { let w = mut_ret(v); }

    fn no_input(x: core::convert::Infallible) allocates 0 {}

    // an impl's bound read at a call: the impl's type parameters are replaced at once (`T` by the
    // caller's `U`, `U` by `u8`), not one after the other
    uninterp spec fn cost<X>() -> int;

    pub struct Pair<T, U>(T, U);

    impl<T, U> Clone for Pair<T, U> {
        #[verifier::external_body]
        fn clone(&self) -> Self allocates cost::<Vec<T>>() { unimplemented!() }
    }

    fn clone_pair<U: vstd::alloc_check::AllocFreeDrop>(p: &Option<Pair<U, u8>>) -> Option<Pair<U, u8>>
        allocates if cost::<Vec<U>>() >= 0 { cost::<Vec<U>>() } else { 0 }
    {
        p.clone()
    }

    // a variable bound by a `match` in the impl's bound is not one of the caller's
    pub struct M(pub Option<u8>);

    impl Clone for M {
        #[verifier::external_body]
        fn clone(&self) -> Self allocates match self.0 { Some(k) => k as int, None => 0 } {
            unimplemented!()
        }
    }

    fn clone_m(o: &Option<M>, k: u8) -> Option<M> allocates 255 {
        o.clone()
    }

    // an impl is read at a call only when no other impl of the trait matches: here the blanket
    // impl's `T: Sized` does not hold for `[u8]`, and the impl that applies is `external`
    pub trait Tr {
        fn m(&self);
    }

    impl<T> Tr for Box<T> {
        fn m(&self) allocates 0 {}
    }

    #[verifier::external]
    impl Tr for Box<[u8]> {
        fn m(&self) {}
    }

    fn call_m<X: Tr>(x: &X) allocates call_allocations(X::m, (x,)) {
        x.m()
    }

    fn m_of_slice(b: &Box<[u8]>) {
        call_m(b)
    }

    fn m_of_box(b: &Box<u8>) allocates 0 {
        call_m(b)
    }

    // an impl has its trait method's `requires`, which may hold for no input
    pub trait Q {
        fn q(&self, n: u8) requires n > 200;
    }

    impl Q for u8 {
        fn q(&self, n: u8) {}
    }

    // a function passed as a value may be called: `spin` does not return, so neither does
    // `passes`
    #[verifier::exec_allows_no_decreases_clause]
    fn spin(x: u8) -> (r: u8) ensures false allocates 0 deallocates 0 {
        loop {}
    }

    fn passes() allocates 0 {
        let o = Some(1u8).map(spin);
    }

    // an `external_body` datatype hides its fields (here of an empty type)
    #[verifier::external]
    pub enum Void {}

    #[verifier::external_body]
    pub struct Hidden {
        v: Void,
    }

    fn takes_hidden(h: &Hidden) allocates 0 {}

    // a trusted function of the crate may panic where its spec says nothing (`x == u64::MAX`)
    #[verifier::external_body]
    fn inc(x: u64) -> (r: u64) ensures r == x + 1 allocates 0 deallocates 0 {
        x + 1
    }

    fn calls_inc() allocates 0 {
        let y = inc(1);
    }

    // an `ensures` that names a closure's counts is not a fact about the result
    #[verifier::external_body]
    fn mk<F: Fn(u64) -> u64>(f: F) -> (r: Vec<u64>)
        requires call_allocations(f, (1u64,)) == 0,
        ensures
            vstd::std_specs::vec::spec_vec_capacity(&r) == call_allocations(f, (1u64,)),
            vstd::std_specs::vec::spec_vec_capacity(&r) == 0,
    {
        Vec::new()
    }
};

#[test]
fn cnt_export_format_2_7() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let result =
        verify_one_file("cnt_export_format_2_7", CODE_2_7.to_string(), &["-V alloc-check", &opt]);
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    if let Ok(p) = std::env::var("CNT_EXPORT_2_7_DUMP") {
        std::fs::write(p, &text).unwrap();
    }
    let ex: Exchange = serde_json::from_str(&text).expect("the export does not parse");
    assert_eq!(ex.version, "2.7");
    use serde_json::{Value, json};
    let v: Value = serde_json::from_str(&text).unwrap();
    let rec = |list: &str, name: &str| -> Value {
        v[list]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
            .unwrap_or_else(|| panic!("no {} in {}", name, list))
            .clone()
    };
    let fun = |name: &str| rec("functions", name);
    fn collect<'a>(v: &'a Value, key: &str, out: &mut Vec<&'a Value>) {
        match v {
            Value::Object(m) => {
                if let Some(x) = m.get(key) {
                    out.push(x);
                }
                m.values().for_each(|x| collect(x, key, out));
            }
            Value::Array(a) => a.iter().for_each(|x| collect(x, key, out)),
            _ => {}
        }
    }
    let all = |v: &Value, key: &str| {
        let mut out = vec![];
        collect(v, key, &mut out);
        out.into_iter().cloned().collect::<Vec<Value>>()
    };
    let exit_bounds = |name: &str| all(&fun(name)["body"], "loop")[0]["exit_bounds"].clone();

    // boxes: a `for` loop over `0..n` that leaves only at its end has `i == n` there
    assert_eq!(
        exit_bounds("::boxes"),
        json!([{ "label": "alloc", "hi": { "add": [{ "int": "1" }, { "var": "n" }] } }])
    );
    // not when the range starts above 0, when the loop breaks, or when the end is a cast that
    // can lose a value
    assert_eq!(exit_bounds("::from_one"), Value::Null);
    assert_eq!(exit_bounds("::breaks"), Value::Null);
    let cast = serde_json::to_string(&exit_bounds("::cast_end")).unwrap();
    assert!(!cast.contains(r#"{"var":"m"}"#) && !cast.contains(r#"{"var":"i"}"#), "{cast}");

    // clone_rc: `Option<Rc<u8>>::clone` counts `<Rc<u8> as Clone>::clone`, whose impl allocates
    // and deallocates 0
    let calls = |name: &str| all(&fun(name)["body"], "call");
    let bounds = |name: &str| calls(name)[0]["call_bounds"].clone();
    for label in ["alloc", "dealloc"] {
        assert!(
            bounds("::clone_rc").as_array().unwrap().iter().any(|b| b["label"] == label
                && b["fun"].as_str().unwrap().ends_with("Clone::clone")
                && b["typ_args"] == json!(["Rc<u8, alloc::alloc::Global>"])
                && b["hi"] == json!({ "int": "0" })),
            "{label}: {}",
            bounds("::clone_rc")
        );
    }
    // not for `Box<u8>`, whose clone allocates
    assert!(
        !bounds("::clone_box")
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["label"] == "alloc" && b["hi"] == json!({ "int": "0" })),
        "{}",
        bounds("::clone_box")
    );
    // the impl's type parameters replaced at once: `cost::<Vec<U>>`, not `cost::<Vec<u8>>`
    let pair = serde_json::to_string(&bounds("::clone_pair")).unwrap();
    assert!(pair.contains("Vec<U,") && !pair.contains("Vec<u8,"), "{pair}");
    // every variable of an impl's bound is one of its parameters
    for name in ["::clone_rc", "::clone_box", "::clone_pair", "::clone_m"] {
        for b in bounds(name).as_array().unwrap() {
            for x in all(&b["hi"], "var") {
                assert!(b["params"].as_array().unwrap().contains(&x), "{name}: {b}");
            }
        }
    }

    // drop_vec: `Vec::new`'s result names it (`ret`) in its `ensures`, the call carries it
    // (`result`), and the `push` that follows is passed the same term
    let new = rec("external_functions", "alloc::vec::impl&%0::new");
    assert_eq!(new["ret"], json!("v"));
    assert!(serde_json::to_string(&new["ensures"]).unwrap().contains("spec_vec_capacity"));
    let c = calls("::drop_vec");
    assert!(c[0]["result"].get("opaque").is_some(), "{}", c[0]);
    assert_eq!(c[1]["args"][0]["term"], c[0]["result"]);
    // an `ensures` that names a closure's counts is left out
    let mk = serde_json::to_string(&fun("::mk")["ensures"]).unwrap();
    assert!(!mk.contains("call_count") && !mk.contains("call_bound"), "{mk}");
    assert!(mk.contains("spec_vec_capacity"), "{mk}");
    // a callee that returns a `&mut` has no `ret`
    assert_eq!(fun("::mut_ret")["ret"], Value::Null);

    // formatting: the allocations of the `Arguments` passed to `write_fmt` (`fmt_allocates`) are
    // the sum over its template, 0 for these arguments and for a literal
    for name in ["::P::fmt", "::Literal::fmt"] {
        let w = calls(name).into_iter().find(|c| {
            c["callee"]["fun"]["id"].as_str().is_some_and(|s| s.ends_with("::write_fmt"))
        });
        assert_eq!(
            w.unwrap()["arg_apps"],
            json!([{ "index": 1, "fun": "vstd::std_specs::fmt::fmt_allocates", "value": { "int": "0" } }]),
            "{name}"
        );
    }

    // `returns`: a function that may not return (`-> !`, a call to one) is not shown to return;
    // `inputs_exist`: a parameter of an empty type
    assert_eq!(fun("::boxes")["returns"], json!(true));
    assert_eq!(fun("::boxes")["inputs_exist"], json!(true));
    assert_eq!(fun("std::process::exit")["returns"], Value::Null);
    assert_eq!(fun("::quits")["returns"], Value::Null);
    assert_eq!(fun("::calls_quits")["returns"], Value::Null);
    assert_eq!(fun("::no_input")["inputs_exist"], Value::Null);
    assert_eq!(fun("::no_input")["returns"], json!(true));
    let impl_bounds = |name: &str| {
        calls(name)
            .iter()
            .flat_map(|c| c["call_bounds"].as_array().cloned().unwrap_or_default())
            .filter(|b| b["fun"].as_str().is_some_and(|f| f.ends_with("Tr::m")))
            .collect::<Vec<Value>>()
    };
    assert!(impl_bounds("::m_of_slice").is_empty(), "{:?}", impl_bounds("::m_of_slice"));
    assert!(
        impl_bounds("::m_of_box").iter().any(|b| b["hi"] == json!({ "int": "0" })),
        "{:?}",
        impl_bounds("::m_of_box")
    );
    let q_impl = v["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["kind"] == "trait_method_impl" && f["id"].as_str().unwrap().ends_with("::q"))
        .unwrap();
    assert_eq!(q_impl["inputs_exist"], Value::Null);
    assert_eq!(fun("::spin")["returns"], Value::Null);
    assert_eq!(fun("::takes_hidden")["inputs_exist"], Value::Null);
    assert_eq!(fun("::inc")["returns"], Value::Null);
    assert_eq!(fun("::calls_inc")["returns"], Value::Null);
    assert_eq!(fun("::passes")["returns"], Value::Null);
    // (`Arguments::new` states only facts about its inputs, so a function that formats is not
    // shown to return either: a limit, see the format's documentation)
    assert_eq!(fun("::P::fmt")["returns"], Value::Null);
}

// a loop's exit bounds are read with the facts that hold at every exit, not with those at the end
// of its body: here the loop leaves at a `break` where `opt is None` and `f` is false, while at
// the end of the body `opt is Some` (the `None` arm breaks) and `f` is true
#[test]
fn cnt_export_exit_bounds_facts_at_every_exit() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn variant_at_break() allocates 1 {
            let mut opt: Option<u8> = Some(1);
            loop
                invariant_except_break opt is Some, allocated() == 0,
                invariant allocated() <= (if opt is Some { 0int } else { 1int }),
                decreases 1int,
            {
                let b = Box::new(0u8);
                opt = None;
                match opt { None => { break; } Some(_) => {} }
            }
        }

        fn flag_at_break(c: bool) allocates 1 {
            let mut f = false;
            let mut k: u8 = 0;
            while k < 10
                invariant_except_break allocated() == 0, c ==> !f,
                invariant k <= 10, allocated() <= (if f { 0int } else { 1int }),
                decreases 10 - k,
            {
                if c {
                    let b = Box::new(0u8);
                    break;
                }
                f = true;
                k = k + 1;
            }
        }
    };
    let result = verify_one_file(
        "cnt_export_exit_bounds_facts_at_every_exit",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    fn find_loop(v: &serde_json::Value) -> Option<&serde_json::Value> {
        match v {
            serde_json::Value::Object(m) => {
                m.get("loop").or_else(|| m.values().find_map(find_loop))
            }
            serde_json::Value::Array(a) => a.iter().find_map(find_loop),
            _ => None,
        }
    }
    for name in ["::variant_at_break", "::flag_at_break"] {
        let f = v["functions"]
            .as_array()
            .unwrap()
            .iter()
            .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
            .unwrap();
        let eb = find_loop(&f["body"]).unwrap()["exit_bounds"].clone();
        let hi = eb
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["label"] == "alloc")
            .map(|b| b["hi"].clone())
            .unwrap_or_else(|| panic!("{name}: {eb}"));
        assert!(hi.get("ite").is_some(), "{name}: {hi}");
        assert_ne!(hi["ite"][0], serde_json::json!({ "bool": true }), "{name}: {hi}");
    }
}

/// Read the export at `path` and find the function whose id ends with `name`
fn export_fn(v: &serde_json::Value, name: &str) -> serde_json::Value {
    v["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["id"].as_str().is_some_and(|s| s.ends_with(name)))
        .unwrap_or_else(|| panic!("no {name}"))
        .clone()
}

fn find_key<'a>(v: &'a serde_json::Value, key: &str) -> Option<&'a serde_json::Value> {
    match v {
        serde_json::Value::Object(m) => {
            m.get(key).or_else(|| m.values().find_map(|x| find_key(x, key)))
        }
        serde_json::Value::Array(a) => a.iter().find_map(|x| find_key(x, key)),
        _ => None,
    }
}

/// A loop whose condition counts, and a loop without loop isolation (where Verus checks no
/// invariant at a `break`), have no exit bounds
#[test]
fn cnt_export_loops_without_exit_bounds() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        fn alloc_false() -> (r: bool)
            ensures !r,
            allocates 1
        {
            let b = Box::new(0u8);
            false
        }

        fn cond_allocates() allocates 1 {
            while alloc_false()
                invariant allocated() == 0,
                decreases 1int,
            {
            }
        }

        #[verifier::loop_isolation(false)]
        fn iso_off() allocates 1 {
            loop
                invariant allocated() == 0,
                decreases 1int,
            {
                let b = Box::new(0u8);
                break;
            }
        }
    };
    let result = verify_one_file(
        "cnt_export_loops_without_exit_bounds",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    for name in ["::cond_allocates", "::iso_off"] {
        let f = export_fn(&v, name);
        let l = find_key(&f["body"], "loop").unwrap_or_else(|| panic!("{name}: no loop"));
        assert!(
            l.get("exit_bounds").is_none_or(|b| b.as_array().is_some_and(|a| a.is_empty())),
            "{name}: {l}"
        );
    }
}

/// A broadcast axiom's bound on a call is read at the call's type arguments; the drop of an
/// external datatype's value (which has fields that Verus does not see) is not bounded by its
/// fields; a spec function with a const generic is exported as generic
#[test]
fn cnt_export_axiom_instances_external_drops_const_generics() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use std::rc::Rc;
        use core::cell::UnsafeCell;

        pub trait Sz {
            spec fn n() -> nat;
            fn alloc_n() allocates Self::n();
        }

        impl Sz for u8 {
            open spec fn n() -> nat { 1 }
            fn alloc_n() allocates 1 { let b = Box::new(1u8); }
        }

        pub fn g<U: Sz>() allocates U::n() {
            U::alloc_n();
        }

        pub broadcast proof fn ax<T: Sz>()
            ensures #[trigger] call_allocations(g::<T>, ()) <= T::n()
        {
        }

        pub fn caller<T: Sz>() allocates 1 {
            g::<u8>();
        }

        pub fn drops_cell(c: UnsafeCell<Rc<u8>>)
            ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDrop, 1)
        {
        }

        pub open spec fn k<const N: usize>() -> int { if N > 2 { 1 } else { 0 } }

        pub fn g1<const N: usize>() allocates k::<N>() {
            if N > 2 { let b = Box::new(1u8); }
        }
    };
    let result = verify_one_file(
        "cnt_export_axiom_instances_external_drops_const_generics",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    // the axiom's bound at `g::<u8>`: `<u8 as Sz>::n()`, not the axiom's `T::n()`
    let f = export_fn(&v, "::caller");
    let cb = find_key(&f["body"], "call_bounds").unwrap_or_else(|| panic!("no call bounds: {f}"));
    let s = cb.to_string();
    assert!(s.contains("u8") && !s.contains("\"T\""), "{s}");
    // the drop of an `UnsafeCell<Rc<u8>>` (vstd: external_body) is charged to `rc_drop`
    let f = export_fn(&v, "::drops_cell");
    assert!(f["body"].to_string().contains("\"label\":\"rc_drop\""), "{}", f["body"]);
    // `k` is generic
    let gs = v["generic_spec_functions"].as_array().unwrap();
    assert!(gs.iter().any(|s| s["id"].as_str().is_some_and(|i| i.ends_with("::k"))), "{gs:?}");
}

/// A spec function's definition is read without the context of any exported function (here,
/// the last one's operator marker on its own `T`)
#[test]
fn cnt_export_spec_definitions_without_function_context() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::std_specs::clone::seq_clone_allocates;

        #[verifier::prophetic]
        pub open spec fn my<T: Clone>(s: Seq<T>) -> int {
            seq_clone_allocates::<T>(s, s.len())
        }

        pub fn zzz<T: vstd::alloc_check::FbipClone>(v: &Vec<T>)
            requires my::<T>(v@) >= 0
        {
        }
    };
    let result = verify_one_file(
        "cnt_export_spec_definitions_without_function_context",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let my = v["generic_spec_functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["id"].as_str().is_some_and(|i| i.ends_with("::my")))
        .unwrap()
        .clone();
    assert!(my["body"]["app"].get("bound").is_none(), "{my}");
}

/// A drop that may run a `Drop::drop` (of the crate, or one not seen: a type parameter's) may
/// clone an `Rc`: its `rc_dup` count is not known. Calling an `async fn` runs none of its body
/// (here, at most the body's cost); awaiting runs what is left of a future, which is not known.
/// (Verus does not check the `rc_dup` bounds below: only the backend does.)
#[test]
fn cnt_export_drops_that_run_code_and_async_calls() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use std::rc::Rc;

        pub struct S { pub a: Rc<u64> }

        impl Drop for S {
            fn drop(&mut self)
                opens_invariants none
                no_unwind
            {
                let k = self.a.clone();
            }
        }

        fn drops_s(s: S)
            ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDup, 0)
        {
        }

        fn drops_t<T>(x: T)
            ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDup, 0)
        {
        }

        fn drops_rc(x: Rc<u64>)
            ensures vstd::cnt::counts_at_most(vstd::cnt::RcLabel::RcDup, 0)
        {
        }

        async fn g(r: Rc<u64>) -> Rc<u64> {
            r.clone()
        }

        fn makes_future(r: Rc<u64>) {
            let fut = g(r);
        }

        async fn awaits(r: Rc<u64>) {
            let x = g(r).await;
        }
    };
    let result = verify_one_file(
        "cnt_export_drops_that_run_code_and_async_calls",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let unknown_dup = |name: &str| {
        let f = export_fn(&v, name);
        f["body"].to_string().contains(r#"{"charge":{"label":"rc_dup","amount":null"#)
    };
    assert!(unknown_dup("::drops_s"), "{}", export_fn(&v, "::drops_s")["body"]);
    assert!(unknown_dup("::drops_t"), "{}", export_fn(&v, "::drops_t")["body"]);
    assert!(!unknown_dup("::drops_rc"), "{}", export_fn(&v, "::drops_rc")["body"]);
    // the call of `g` is under a condition that is not known
    let f = export_fn(&v, "::makes_future");
    let i = find_key(&f["body"], "if").unwrap_or_else(|| panic!("no if: {}", f["body"]));
    assert!(i.to_string().contains("::g\""), "{i}");
    let f = export_fn(&v, "::awaits");
    assert!(f["body"].to_string().contains(r#""origin":"await""#), "{}", f["body"]);
}

/// Effects that run only on some runs are under a condition: a drop under a drop flag or a
/// variant condition (its `rc_drop` too), the right operand of `&&` and `||`, a match guard, the
/// `else` block of `let .. else`. Several markers of one label give their intersection.
#[test]
fn cnt_export_conditional_effects_and_several_markers() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::cnt::*;
        use std::rc::Rc;

        pub enum E { A(Rc<u64>), B(u64) }

        pub fn m2(e: E) -> (o: Option<Rc<u64>>)
            ensures counts_at_least(RcLabel::RcDrop, 1)
        {
            match e {
                E::A(r) => Some(r),
                E::B(_) => None,
            }
        }

        fn cond_move(r: &Rc<u64>, b: bool) -> (o: Option<Rc<u64>>)
            ensures counts_at_least(RcLabel::RcDrop, 1)
        {
            let k = r.clone();
            let o = if b { Some(k) } else { None };
            o
        }

        fn is_pos(x: Rc<u64>) -> (b: bool)
            ensures counts(RcLabel::RcDup, 0, 0)
        {
            *x > 0
        }

        fn sc_and(r: &Rc<u64>, b: bool) -> (c: bool)
            ensures counts_at_least(RcLabel::RcDup, 1)
        {
            b && is_pos(r.clone())
        }

        fn sc_or(r: &Rc<u64>, b: bool) -> (c: bool)
            ensures counts_at_least(RcLabel::RcDup, 1)
        {
            b || is_pos(r.clone())
        }

        fn guard(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            match o {
                Some(v) if is_pos(r.clone()) => v,
                _ => 0,
            }
        }

        fn let_else(r: &Rc<u64>, o: Option<u64>) -> (c: u64)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            let Some(v) = o else { return 0; };
            let k = r.clone();
            v
        }

        fn exactly_one(r: &Rc<u64>) -> (o: u64)
            ensures counts_at_most(RcLabel::RcDup, 1), counts_at_least(RcLabel::RcDup, 1)
        {
            let k = r.clone();
            let k2 = r.clone();
            *k
        }
    };
    let result = verify_one_file(
        "cnt_export_conditional_effects_and_several_markers",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    // each of these effects is inside an `if` (its `then` or `else`)
    let under_if = |name: &str, needle: &str| {
        let f = export_fn(&v, name);
        let mut ifs = Vec::new();
        fn collect<'a>(v: &'a serde_json::Value, out: &mut Vec<&'a serde_json::Value>) {
            match v {
                serde_json::Value::Object(m) => {
                    if let Some(i) = m.get("if") {
                        out.push(i);
                    }
                    m.values().for_each(|x| collect(x, out));
                }
                serde_json::Value::Array(a) => a.iter().for_each(|x| collect(x, out)),
                _ => {}
            }
        }
        collect(&f["body"], &mut ifs);
        let inside = ifs.iter().any(|i| i.to_string().contains(needle));
        let all = f["body"].to_string().matches(needle).count();
        let in_ifs: usize =
            ifs.iter().map(|i| i.to_string().matches(needle).count()).max().unwrap_or(0);
        assert!(
            inside && all == in_ifs,
            "{}: {} not only under an if: {}",
            name,
            needle,
            f["body"]
        );
    };
    under_if("::m2", r#""label":"rc_drop""#);
    under_if("::cond_move", r#""label":"rc_drop""#);
    under_if("::sc_and", r#""label":"rc_dup""#);
    under_if("::sc_or", r#""label":"rc_dup""#);
    under_if("::guard", r#""label":"rc_dup""#);
    under_if("::guard", "::is_pos\"");
    under_if("::let_else", r#""return""#);
    // both markers: the row is their intersection
    let f = export_fn(&v, "::exactly_one");
    let row = find_key(&f, "rc_dup").unwrap_or_else(|| panic!("no rc_dup row: {f}"));
    assert!(
        row["lo"].get("ite").is_some() && row["hi"] == serde_json::json!({"int": "1"}),
        "{}",
        row
    );
}

/// A drop or a std call that may run code that is not std's has unknown RC counts: a field with
/// a `ghost` qualifier (there at run time) whose type has a `Drop::drop`; a std datatype whose
/// drop calls its type arguments' code (`BufWriter<W>`: `W::write`); an allocator that is not
/// std's (its `deallocate` in a drop; its `clone` in `Rc::clone`)
#[test]
fn cnt_export_drops_and_calls_that_run_user_code() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::cnt::*;
        use std::rc::Rc;
        use std::io::BufWriter;
        use std::alloc::{Allocator, AllocError, Global, Layout};
        use std::ptr::NonNull;

        pub struct D { pub a: Rc<u64> }

        impl Drop for D {
            fn drop(&mut self)
                opens_invariants none
                no_unwind
            {
                let k = self.a.clone();
            }
        }

        pub struct S { pub x: u64, pub ghost d: D }

        pub fn drops_ghost_field(s: S)
            ensures counts(RcLabel::RcDup, 0, 0)
        {
        }

        #[verifier::reject_recursive_types(W)]
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExBufWriter<W>(std::io::BufWriter<W>) where W: std::io::Write + ?Sized;

        pub struct Wr { pub r: Rc<u64> }

        #[verifier::external]
        impl std::io::Write for Wr {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                let k = self.r.clone();
                Ok(buf.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        pub fn drops_bufwriter(b: BufWriter<Wr>)
            ensures counts(RcLabel::RcDup, 0, 0)
        {
        }

        #[derive(Clone)]
        pub struct Fwd;

        unsafe impl Allocator for Fwd {
            fn allocate(&self, layout: Layout) -> (r: Result<NonNull<[u8]>, AllocError>) {
                Global.allocate(layout)
            }

            unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
                #[verifier::trusted_call] { unsafe { Global.deallocate(ptr, layout) } }
            }
        }

        pub fn drops_box_in(b: Box<u64, Fwd>)
            ensures counts(RcLabel::RcDup, 0, 0), counts(RcLabel::RcDrop, 0, 0)
        {
        }

        pub fn clones_rc_in(r: &Rc<u8, Rc<Fwd>>) -> (o: Rc<u8, Rc<Fwd>>)
            ensures counts_at_most(RcLabel::RcDup, 1)
        {
            r.clone()
        }

        pub fn drops_rc(r: Rc<u64>)
            ensures counts(RcLabel::RcDup, 0, 0)
        {
        }
    };
    let result = verify_one_file(
        "cnt_export_drops_and_calls_that_run_user_code",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let unknown = |name: &str, label: &str| {
        let f = export_fn(&v, name);
        let s = f["body"].to_string();
        assert!(
            s.contains(&format!(r#"{{"charge":{{"label":"{label}","amount":null"#)),
            "{}: no unknown {} charge: {}",
            name,
            label,
            s
        );
    };
    unknown("::drops_ghost_field", "rc_dup");
    unknown("::drops_bufwriter", "rc_dup");
    unknown("::drops_box_in", "rc_dup");
    // (its `rc_drop`: `drop_rc_drops(b)`, with no bound)
    let f = export_fn(&v, "::drops_box_in");
    let s = f["body"].to_string();
    assert!(
        s.contains(r#""label":"rc_drop","amount":{"app":{"fun":"vstd::cnt::drop_rc_drops""#),
        "{}",
        s
    );
    unknown("::clones_rc_in", "rc_dup");
    let f = export_fn(&v, "::drops_rc");
    assert!(!f["body"].to_string().contains(r#""amount":null"#), "{}", f["body"]);
}

/// (format 2.7) A function whose termination is assumed, or that has such a loop, or that drops
/// a value whose `Drop::drop` may not return, is not known to return
#[test]
fn cnt_export_assumed_termination_and_drops_do_not_return() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        #[verifier::assume_termination]
        fn rec_forever() ensures false allocates 0 deallocates 0 { rec_forever() }

        #[verifier::assume_termination]
        fn loop_forever() ensures false allocates 0 deallocates 0 { loop {} }

        fn g1(r: &mut Box<u64>) deallocates 0 { rec_forever(); *r = Box::new(1); }

        fn g2(r: &mut Box<u64>) deallocates 0 { loop_forever(); *r = Box::new(1); }

        fn g3(r: &mut Box<u64>) deallocates 0 {
            let mut x: u8 = 0;
            #[verifier::assume_termination]
            while x < 10 invariant x == 0, { }
            *r = Box::new(1);
        }

        pub struct S { pub a: u8 }

        impl Drop for S {
            #[verifier::exec_allows_no_decreases_clause]
            fn drop(&mut self)
                opens_invariants none
                no_unwind
                allocates 0
                deallocates 0
            {
                loop {}
            }
        }

        pub fn f()
            ensures vstd::cnt::counts_at_least(vstd::cnt::RcLabel::RcDup, 1)
        {
            let s = S { a: 1 };
        }
    };
    let result = verify_one_file(
        "cnt_export_assumed_termination_and_drops_do_not_return",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let flag = |f: &serde_json::Value, k: &str| f.get(k).and_then(|b| b.as_bool()).unwrap_or(false);
    for name in ["::rec_forever", "::loop_forever", "::g1", "::g2", "::g3", "::f"] {
        let f = export_fn(&v, name);
        assert!(!flag(&f, "returns"), "{name}: {f}");
    }
    for name in ["::rec_forever", "::loop_forever", "::g3"] {
        let f = export_fn(&v, name);
        assert!(!flag(&f, "terminates"), "{name}: {f}");
    }
}

/// (format 2.7) A function whose drops may run a `Drop::drop` that is not exported, or one on a
/// cycle of calls through a drop (whose termination Verus does not check), or that awaits, is
/// not known to return
#[test]
fn cnt_export_unexported_and_cyclic_drops_and_awaits_do_not_return() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;

        pub struct Ext { pub x: u64 }

        #[verifier::external]
        impl Drop for Ext {
            fn drop(&mut self) { loop {} }
        }

        fn drops_ext() -> (r: u8) {
            let s = Ext { x: 1 };
            1
        }

        pub struct Cyc { pub x: u64 }

        impl Drop for Cyc {
            fn drop(&mut self)
                opens_invariants none
                no_unwind
            {
                makes_cyc();
            }
        }

        fn makes_cyc()
            opens_invariants none
            no_unwind
        {
            let s = Cyc { x: 1 };
        }

        fn calls_makes_cyc() -> (r: u8) {
            makes_cyc();
            1
        }

        async fn g() -> u8 {
            1
        }

        async fn awaits() -> u8 {
            g().await
        }

        fn plain() -> (r: u8) {
            1
        }
    };
    let result = verify_one_file(
        "cnt_export_unexported_and_cyclic_drops_and_awaits_do_not_return",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let flag = |f: &serde_json::Value, k: &str| f.get(k).and_then(|b| b.as_bool()).unwrap_or(false);
    for name in ["::drops_ext", "::makes_cyc", "::calls_makes_cyc", "::awaits"] {
        let f = export_fn(&v, name);
        assert!(!flag(&f, "returns"), "{name}: {f}");
    }
    let f = export_fn(&v, "::plain");
    assert!(flag(&f, "returns"), "plain: {f}");
}

/// (format 2.7) Code that is not std's, run where std's code runs, may not return: a field with a
/// `ghost` qualifier (there at run time) whose type's `Drop::drop` is not exported; a std
/// datatype whose drop calls its type arguments' code (`BufWriter<W>`: `W::write`); an allocator
/// that is not std's (its `deallocate` in a drop; its `clone` in `Rc::clone`); a std function at
/// a type argument whose code it calls (`Vec::<T>::clone`: `T::clone`)
#[test]
fn cnt_export_user_code_run_by_std_may_not_return() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use vstd::cnt::*;
        use std::rc::Rc;
        use std::io::BufWriter;
        use std::alloc::{Allocator, AllocError, Global, Layout};
        use std::ptr::NonNull;

        pub struct D { pub a: u64 }

        #[verifier::external]
        impl Drop for D {
            fn drop(&mut self) { loop {} }
        }

        pub struct S { pub x: u64, pub ghost d: D }

        pub fn drops_ghost_field(s: S, r: &Rc<u8>) -> (o: Rc<u8>)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            r.clone()
        }

        #[verifier::reject_recursive_types(W)]
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExBufWriter<W>(std::io::BufWriter<W>) where W: std::io::Write + ?Sized;

        pub struct Wr { pub r: u64 }

        #[verifier::external]
        impl std::io::Write for Wr {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                loop {}
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        pub fn drops_bufwriter(b: BufWriter<Wr>, r: &Rc<u8>) -> (o: Rc<u8>)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            r.clone()
        }

        #[derive(Clone)]
        pub struct Fwd;

        unsafe impl Allocator for Fwd {
            fn allocate(&self, layout: Layout) -> (r: Result<NonNull<[u8]>, AllocError>) {
                Global.allocate(layout)
            }

            unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
                #[verifier::trusted_call] { unsafe { Global.deallocate(ptr, layout) } }
            }
        }

        pub fn drops_box_in(b: Box<u64, Fwd>, r: &Rc<u8>) -> (o: Rc<u8>)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            r.clone()
        }

        pub fn clones_rc_in(r: &Rc<u8, Rc<Fwd>>) -> (o: Rc<u8, Rc<Fwd>>)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            r.clone()
        }

        pub struct Cl { pub x: u64 }

        #[verifier::external]
        impl Clone for Cl {
            fn clone(&self) -> Self { loop {} }
        }

        pub fn clones_vec(v: &Vec<Cl>, r: &Rc<u8>) -> (o: (Vec<Cl>, Rc<u8>))
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            (v.clone(), r.clone())
        }

        // (controls: std's own code)
        pub fn drops_box(b: Box<u64>, r: &Rc<u8>) -> (o: Rc<u8>)
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            r.clone()
        }

        pub fn clones_vec_u64(v: &Vec<u64>, r: &Rc<u8>) -> (o: (Vec<u64>, Rc<u8>))
            ensures counts_at_most(RcLabel::RcDup, 0)
        {
            (v.clone(), r.clone())
        }
    };
    let result = verify_one_file(
        "cnt_export_user_code_run_by_std_may_not_return",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let flag = |f: &serde_json::Value, k: &str| f.get(k).and_then(|b| b.as_bool()).unwrap_or(false);
    for name in [
        "::drops_ghost_field",
        "::drops_bufwriter",
        "::drops_box_in",
        "::clones_rc_in",
        "::clones_vec",
    ] {
        let f = export_fn(&v, name);
        assert!(!flag(&f, "returns"), "{}: {}", name, f);
    }
    for name in ["::drops_box", "::clones_vec_u64"] {
        let f = export_fn(&v, name);
        assert!(flag(&f, "returns"), "{}: {}", name, f);
    }
}

/// (format 2.7) A non-regular type (`P<T>` with a field of type `P<(T, T)>`) inside a
/// `ManuallyDrop` (no drop glue, so nothing of it is dropped) does not blow up the walk over the
/// types that drops may drop; where it is walked (a value of it outside `ManuallyDrop`), the walk
/// stops and the function is not known to return
#[test]
fn cnt_export_non_regular_type_in_manually_drop() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        use std::mem::ManuallyDrop;
        struct P<T> { v: T, next: Option<Box<P<(T, T)>>> }
        fn f(p: ManuallyDrop<P<u8>>) allocates 0 {}
        fn g(p: &P<u8>) -> (r: bool) { p.next.is_some() }
    };
    let result = verify_one_file(
        "cnt_export_non_regular_type_in_manually_drop",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let flag = |f: &serde_json::Value, k: &str| f.get(k).and_then(|b| b.as_bool()).unwrap_or(false);
    let f = export_fn(&v, "::f");
    assert!(flag(&f, "returns"), "{}", f);
    let g = export_fn(&v, "::g");
    assert!(!flag(&g, "returns"), "{}", g);
}

/// (format 2.7) A trait impl is matched to a call's type arguments with its own type parameters
/// replaced: in `impl<A: It, B> Tr<A::Item> for W<A, B>`, the `A` of `A::Item` is what `W<A, B>`
/// binds it to, not a type parameter of the caller that has the same name (here `g`'s `A` is the
/// impl's `B`, so the impl does not apply to `Tr<<A as It>::Item>`, and the impl that runs for
/// `g::<A3, A2>` is the other one, which allocates). No call bound comes from it. (Verus rejects
/// `g`; the export is still written.)
#[test]
fn cnt_export_impl_match_replaces_projection_params() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("t.json");
    let opt = format!("emit-cnt={}", path.display());
    let code = verus_code_str! {
        use vstd::prelude::*;
        pub trait It { type Item; }
        pub struct A2;
        impl It for A2 { type Item = u16; }
        pub struct A3;
        impl It for A3 { type Item = u8; }
        pub struct W<P, Q>(pub P, pub Q);
        pub trait Tr<Y> { fn m(&self) -> u8; }
        impl<A: It, B> Tr<A::Item> for W<A, B> {
            fn m(&self) -> u8 allocates 0 { 0 }
        }
        impl Tr<u8> for W<A2, A3> {
            fn m(&self) -> u8 allocates 1 { let b = Box::new(1u8); *b }
        }
        pub fn f<X: Tr<Y>, Y>(x: &X) -> u8 allocates call_allocations(X::m, (x,)) { x.m() }
        pub fn g<A: It, B: It>(w: &W<B, A>) -> u8 where W<B, A>: Tr<A::Item> allocates 0 {
            f::<W<B, A>, A::Item>(w)
        }
    };
    let result = verify_one_file(
        "cnt_export_impl_match_replaces_projection_params",
        code.to_string(),
        &["-V alloc-check", &opt],
    );
    assert!(result.is_err());
    let text = std::fs::read_to_string(&path).expect("the export was not written");
    let v: serde_json::Value = serde_json::from_str(&text).unwrap();
    let g = export_fn(&v, "::g");
    let body = g["body"].to_string();
    assert!(body.contains("\"call\""), "{}", body);
    assert!(!body.contains("call_bounds"), "{}", body);
}

/// The same crate gives the same export: the fresh conditions made where cases that know
/// different drop flags or variants join get ids in a fixed order (not the order of a hash map,
/// which differs from run to run)
#[test]
fn cnt_export_is_deterministic_where_cases_join() {
    let code = verus_code_str! {
        use vstd::prelude::*;
        pub fn consume(b: Box<u64>) deallocates 1 { }
        pub fn guard(v: &mut Vec<Box<u64>>) deallocates 1 {
            match v.pop() { Some(x) if *x > 0 => consume(x), _ => {} }
        }
    };
    let dir = tempfile::tempdir().unwrap();
    let mut texts = vec![];
    for i in 0..4 {
        let path = dir.path().join(format!("t{}.json", i));
        let opt = format!("emit-cnt={}", path.display());
        let result = verify_one_file(
            "cnt_export_is_deterministic_where_cases_join",
            code.to_string(),
            &["-V alloc-check", &opt],
        );
        assert!(result.is_ok(), "verification failed: {:?}", result.err().map(|e| e.errors));
        texts.push(std::fs::read_to_string(&path).expect("the export was not written"));
    }
    assert!(texts.iter().any(|t| t.contains("\"unknown\"")), "{}", texts[0]);
    for t in texts.iter().skip(1) {
        assert!(*t == texts[0], "{}\n----\n{}", texts[0], t);
    }
}
