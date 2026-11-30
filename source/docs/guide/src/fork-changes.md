# Changes from upstream Verus (fork)

> **This page describes a fork of Verus.** It lists what the `fip` branch of this fork changes
> relative to upstream Verus ([verus-lang/verus](https://github.com/verus-lang/verus)), and links
> to the pages that describe each change. A Korean version of this page is
> [here](./fork-changes.ko.md).

## Base and branches

The fork branches off upstream at commit `8bf68ee74` (2026-11-02, "Update no-cheating to disallow
various command-line flags that violate the spirit of not cheating", #3392). Its changes were made
in two layers, first on two branches:

| Branch | Toolchain then | Adds |
|---|---|---|
| `fip` | Rust 1.99.1 (as upstream) | allocation bounds: the `allocates` clause, `-V alloc-check`, `-V alloc-check-strict`, bounds in vstd's std specifications |
| `fip-beta` | Rust 1.100.0-beta.10 (`beta-2026-11-05`) | everything in `fip`, plus Rust 1.100, custom allocators and allocator state, fully in-place functions, `-V fip-lint`, `trusted_only`/`trusted_call` |

When Rust 1.100.0 was released, `fip-beta` moved to it, and `fip` was set to `fip-beta`. So
everything on this page is in both branches, except what the column "since" in the tables below
marks as `fip` (1.100): that was added to `fip` afterwards. Otherwise the column says which of the
two layers introduced it. One change on `fip` (1.100) also removes things: an allocator is now the
runtime, and only the program's calls to it are counted, so `BoundedAllocator`,
`FipAllocator`/`FipStrictAllocator`, the allocator state (`vstd::alloc_heap`) and
`PreorderAuth` are gone from `fip`. (`fip-beta`, frozen, keeps the earlier cost model.)

On 2026-12-02 upstream main as of `c012fb033` (2026-12-01) was merged into `fip`, after an audit
found about 40 upstream soundness fixes since `8bf68ee74` that `fip` lacked (for example in
`by(compute)`, the `HashMap`/`BTreeMap` key model, `await`, moves into ghost code, `imply` in exec
code, const bodies, state machines, `subst_exp`, logatom, `unsafe impl` of unknown traits, and
implicit drops through rustc's MIR). Where upstream and the fork fixed the same thing, the stricter
rule is kept (the FnDef axiom guards, `Structural`). Two upstream rules are combined with the
fork's: a `#[verifier::assume_external_impl]` spec impl inside a `#[verus::trusted]` scope is an
audited assumption also with `--no-cheating` (upstream #2568/#3589), and a hand-written
`PartialEqSpecImpl` of the shape that `#[derive(StructuralEq)]` makes, for a `Structural` type, is
not an assumption (the fork's rule), so it needs no such attribute. `call_ensures` (upstream
#3510) and the fork's `call_allocations`, `call_deallocates`, `call_allocates`,
`call_deallocations` and `call_unwinds` are prophetic; `allocated()` and `deallocated()` are not.

All of the new verification features are experimental.

## Toolchain: Rust 1.100

`rust-toolchain.toml` (and the CI workflows) select Rust 1.100.0, where upstream uses 1.99.1. The
parts of rustc that Verus carries in its own source tree (`rustc_hir_analysis`, `rustc_hir_typeck`,
`rustc_mir_build`) are updated to the same version. (They were updated to 1.100.0-beta.10 first.
None of the files they carry changed between that beta and 1.100.0.)

What this changes for verified code:

* **`box` patterns are gone** in Rust 1.100. Verus accepts `deref!(p)` patterns through `Box`,
  `Rc` and `Arc` instead (they mean what `box p` meant), and turns on the `deref_patterns` feature
  for the crate it verifies, as it turned on `box_patterns` before. Deref patterns through other
  types are not supported.
* **`core::convert::Infallible` is now an alias of `!`.** Verus therefore rejects a datatype with a
  field of type `Infallible` ("never-to-any coercion is not allowed in spec mode"), which it
  accepted with Rust 1.99.1. The never type `!` itself is stable and needs no specification.
* **`allocator_api` is partly stable.** The parts that are not are now the feature
  `allocator_ext`. vstd turns it on, and so must a crate that uses those parts.
* **`BTreeMap` and its iterators require `A: AllocatorClone`**, and vstd's specifications say so.
* **`[const] Destruct` bounds**, which std 1.100 puts on `Iterator for Range<A>` and others, are
  ignored outside const contexts.
* **New std items.** The module `vstd::std_specs::rust_1_100` specifies the std items that Rust
  1.100 stabilizes and that Verus can use: `bool::toggle`, `mem::DropGuard`,
  `UnsafeCell::{as_ref_unchecked, as_mut_unchecked, replace}`, the `Allocator`, `AllocError` and
  `Layout` types and the `Allocator` impls of `Global` and `System`, `Vec::from_fn`,
  `Vec::allocator`, `Box::allocator`, `Box::new_in`, `Box::take`, `Box::map`, `Rc::map`,
  `Arc::map`, and `Default for Once`. The module documentation lists what it does not cover, and
  why (for example `mem::conjure_zst`, whose precondition cannot be stated). `alloc::Global` is no
  longer `external_body`, so verified code can construct it.

## New features

| Feature | How to use it | Since | Documentation |
|---|---|---|---|
| Allocation bounds | `allocates n` on an `exec` function or closure, checked with `-V alloc-check` | `fip` | [Allocation bounds](./reference-allocates.md) |
| Allocation bounds imply no unwinding | `-V alloc-check-strict` | `fip` | [`-V alloc-check-strict`](./reference-allocates.md#-v-alloc-check-strict) |
| Custom allocators | `Vec<T, A>`, `Box<T, A>`, ... with any allocator: each call to an allocator is 1, and what the allocator does itself is not counted | `fip-beta`; calls only since `fip` (1.100) | [Custom allocators](./reference-allocates.md#custom-allocators) |
| Bound specifications | `T: Tr with { .. }` on type parameters, in `where` clauses, impls and structs | `fip-beta` | [Bound specifications](./reference-allocates.md#bound-specifications-t-tr-with---) |
| Fully in-place functions (no deallocation) | `#[verifier::fip]` | `fip-beta` | [FIP and FBIP](./fip-fbip.md), [reference](./reference-allocates.md#fully-in-place-functions-verifierfip) |
| Deallocation bounds on trait declarations | `deallocates d` on a trait method declaration (a contract of every implementation) | `fip` (1.100) | [Deallocation bounds](./reference-allocates.md#deallocation-bounds-deallocates) |
| A function value's bound and deallocation condition | `call_deallocates(f, args)`; `f.allocations(args)` and `f.deallocates(args)` in `verus!` | `fip` (1.100) | [Callbacks, closures and traits](./reference-allocates.md#callbacks-closures-and-traits) |
| Fully in-place closures | `#[verifier::fip]` on a closure expression; calls of function values in fip code with `!f.deallocates(x)` | `fip` (1.100) | [reference](./reference-allocates.md#fully-in-place-functions-verifierfip) |
| Unwinding of function values | `no_unwind [when c]` on closures; `call_unwinds(f, args)`, `f.unwinds(args)` in ghost code | `fip` (1.100) | [Unwinding signature](./reference-unwind-sig.md#function-values-call_unwinds) |
| Allocators of their own API | `encapsulates alloc(a, d)` on functions and `assume_specification` | `fip` (1.100) | [reference](./reference-allocates.md#allocators-of-their-own-api-encapsulates-allocad) |
| Deallocation bounds | `deallocates d`, `deallocates_when(d, c)`, `allocates_when(a, c)`, `deallocated()`, `call_deallocations`; `call_allocations` (count) beside `call_allocates` (now a `bool`); `vstd::alloc_check::drop_deallocations` and the deallocations of vstd's std specifications; implicit drops counted (checked against the compiled program); `deallocates` on closures | `fip` (1.100) | [Deallocation bounds](./reference-allocates.md#deallocation-bounds-deallocates) |
| Constant stack space | `#[verifier::fip(strict)]` with `become` | `fip-beta` | [reference](./reference-allocates.md#constant-stack-space-verifierfipstrict) |
| Generic operator calls in fip code | `T: FipAdd`, `T: FipOrd`, ... (`FbipOp`, `FipOp`, `FipStrictOp` for each operator trait of `core`) | `fip-beta` | [Operator traits](./reference-allocates.md#operator-traits-fipadd-fipord-) |
| Generic `clone` and slice copies in fip code | `T: FipClone`, ... (the same three levels for `Clone`); `<[T]>::to_vec`, `Box::<[T]>::from(&[T])`, `Vec::<T>::from(&[T])`; derived `clone`s are `allocates 0` and fip/strict as their fields allow | `fip` (1.100) | [Operator traits](./reference-allocates.md#operator-traits-fipadd-fipord-) |
| Conversions in fip code | `U: FipFrom<T>`, `T: FipInto<U>`, ...; `x.into()` is checked as `U::from(x)` | `fip` (1.100) | [Operator traits](./reference-allocates.md#operator-traits-fipadd-fipord-) |
| Stack-growth linter | `-V fip-lint`, `-V fip-lint=fix` | `fip-beta` | [FIP and FBIP: Tools](./fip-fbip.md#tools) |
| Calls whose safety cannot be specified | `#[verifier::trusted_only]`, `#[verifier::trusted_call]` | `fip-beta` | [Attributes](./reference-attributes.md#verifiertrusted_only-and-verifiertrusted_call) |
| Which proof obligation the solver is stuck on | `-V triage` | `fip` (1.100) | [`-V triage`](./reference-assert-by-tactic.md#finding-the-obligation-the-solver-is-stuck-on--v-triage) |
| Tactic scripts, expanded into checked proof code | `assert(P) by(tactic) { split(); intro(); cases(e); induct(n); induct(t); unfold(f, k); unfold(f); split(); apply(L(a)); inst(..); smt(..); show(); .. }` | `fip` (1.100) | [assert ... by(tactic)](./reference-assert-by-tactic.md) |
| A proof checked on its own, with its own rlimit or solver | `isolate()`, `isolate(rlimit = N, backend = cvc5)` in a `by(tactic)` script; `#![verifier::tactic(isolate(..))]` on an `ensures` clause, `#[verifier::tactic(isolate(..))]` on a function | `fip` (1.100) | [`isolate`](./reference-assert-by-tactic.md#checking-a-proof-on-its-own-isolate) |
| rlimits and `isolate` kept out of the source, pinned to the code by a hash | a `.verus-hints` file (`-V hints=<path>`, `-V hints-locked`) | `fip` (1.100) | [`.verus-hints`](./reference-assert-by-tactic.md#keeping-the-rlimits-out-of-the-source-verus-hints) |

The new vstd items for these features are in `vstd::alloc_check` (marker traits such as
`AllocFreeDrop` and `NoDeallocDrop`, and the operator markers such as `FipAdd` and `FipOrd`), and
in `vstd::tactic` (`lemma_induct_nat` and `lemma_induct_int_from`, which the `induct` step of a
`by(tactic)` script calls).

To learn the tactic features by following examples, step by step, see the
[walkthrough](./tutorial-tactics.md); its code is in `examples/guide/tactics_tutorial.rs` and
`tactics_tutorial_errors.rs`, which the tests verify.

## Changes that apply without the new options

The new checks run only when their option is given (`-V alloc-check`, `-V alloc-check-strict`,
`-V fip-lint`). These changes apply in every run:

* **New syntax.** The `allocates` clause is parsed and kept on every run. Without
  `-V alloc-check`, it is not checked and no bound is assumed from it.
* **`trusted_only` functions.** A function marked `#[verifier::trusted_only]` may be called only
  inside a `#[verifier::trusted_call]` block, and cannot be used as a value. vstd marks
  `Allocator::{deallocate, grow, grow_zeroed, shrink}` (and their implementations) and
  `UnsafeCell::{as_ref_unchecked, as_mut_unchecked, replace}` this way.
* **`--no-cheating`** rejects `#[verifier::trusted_call]` in the crate being verified. It also
  rejects an impl that Verus does not verify (outside `verus!`, marked `#[verifier::external]`,
  or in a crate that Verus does not verify) of a trait that Verus verifies and that has proof or
  exec functions: calls through the trait use the trait's specifications for such an impl without
  checking them (with `fn lem() ensures false;`, `ensures false` verified, on upstream too). For
  the same reason it rejects an `impl TSpecImpl for S` of an `external_trait_extension` (vstd's
  `PartialEqSpecImpl`, `IteratorSpecImpl`, ...) when Verus does not verify `S`'s impl of the
  trait (outside `verus!`, or derived, as `#[derive(PartialEq)]` is; one with `obeys_eq_spec`
  `true` and `eq_spec` `spec_eq(self, other)` for a type that is `Structural`, as
  `#[derive(StructuralEq)]` makes, is fine), and an impl of `Structural` outside `verus!` (put it
  inside `verus!`, which checks it).
* An impl of `Structural` requires `Self: PartialEq<Self>` to hold at the impl's own type and to be
  the built-in derive there (a where-clause `T: Structural` provides `T: PartialEq`; a generic impl
  without such a bound, `unsafe impl<T> Structural for S<T>`, is rejected). Coherence then rules
  out every other `PartialEq` impl that could serve `==` on an instance the impl covers. Earlier
  the derive was checked only at `S<!>`, and later hand-written impls were listed by their
  unnormalized headers: with a `PhantomData<NotEq>` field, `unsafe impl Structural for S<NotEq>`
  next to a hand-written `PartialEq` on `S<NotEq>`, `&S<NotEq>`, `Box<S<NotEq>>` (through a
  `Structural` struct with a `Box<S<NotEq>>` field) or a projection `<u8 as Tr>::A` verified
  `ensures false`, also with `--no-cheating`, and hid the allocations of that `eq` from
  `-V alloc-check`. Hand-written impls between different instances
  (`impl PartialEq<S<u16>> for S<u8>`) or for an instance the `Structural` impl does not cover are
  fine. Upstream's check of the `StructuralPartialEq` marker at `S<!>` is left out (the rule above
  covers it): it made rustc ICE for a const-generic type and rejected types whose parameters have
  bounds `!` does not meet.
* `Structural` cannot be implemented in a crate that enables `specialization` or
  `min_specialization`: a hand-written `default impl<T> PartialEq for S<T>` could be the parent of
  the derived impl and give it another `ne`, and `!=` verified `ensures false`.
* With `--no-cheating`, a derive-shaped `PartialEqSpecImpl` (`obeys_eq_spec` `true`, `eq_spec`
  `spec_eq(self, other)`) is accepted for an unverified `PartialEq` only when its `Rhs` is `Self`:
  `impl PartialEqSpecImpl<&S> for S` next to a hand-written `impl PartialEq<&S> for S` verified
  `ensures false`.
* The requires/ensures axioms that Verus emits for a trait method impl used as a function value
  (`FnDef`) are guarded by the impl's bounds, and not emitted when a bound of the impl cannot be
  expressed (an auto trait; the method's own bounds do not count, since every impl has them). Upstream emits them unguarded: with
  `impl<T: Copy> Tr for T { fn m(..) ensures r == 1 }` and `impl Tr for S { fn m(..) ensures r == 2 }`
  (`S` is not `Copy`), the blanket impl's axiom also described `<S as Tr>::m`, and passing it as a
  function value verified `ensures false`, also with `--no-cheating`.
* A type alias inside `verus!` is a Verus item, so the anonymous constants in it (an array length,
  ..) are mode-checked like those of other items. `verus!` erases their ghost code in the
  compilation, so `type F = <[(); { let mut n = 1; proof { n = 2; } n }] as Pick>::T;` was one type
  when verified and another when compiled, which let `ensures false` verify (also with
  `--no-cheating` and `-V alloc-check`).
* `Structural` is dyn incompatible (it has an associated const): `trait Tr: Structural {}` made
  `dyn Tr: Structural` with no impl to check, and a hand-written `impl PartialEq for dyn Tr` let
  `ensures false` verify, also through a `&dyn Tr` field and across crates.
* An impl of `Structural` requires each field to be `Structural`, at the impl's own type
  (`Box<T>`, `Rc<T>` and `Arc<T>` by their `T`, also under `Option`, `Result`, tuples, arrays and
  `&`, as in `Option<Box<Node>>`; `PhantomData` is fine; any other type is checked as it is, so
  `W<Box<L>>` needs `W<Box<L>>: Structural`) (a
  hand-written `unsafe impl Structural` inside `verus!` with a field whose `PartialEq` returns
  `false`, or for `S<NotEq>` next to a hand-written `impl PartialEq for S<NotEq>`, made exec `==`
  SMT equality, and `ensures false` verified, on upstream too). Such an
  unverified impl is rejected when it defines a proof or exec function or a const itself (the
  trait's default bodies were verified), a const, or an associated type that has a trait bound in
  the trait (it passes on its value's dictionary). This applies to the impls of a dependency
  crate that Verus did not verify too. Each proof or exec function that a trait impl inside
  `verus!` defines must be a function that Verus verifies (not `#[verifier::external]`, and not an
  item turned into something else, such as a `broadcast group` named like the method).
* **Exec types decided by ghost code.** Verus type-checks the crate once with its ghost code, to
  verify it, and once without, to compile it. When only ghost code fixes the type of exec code (an
  integer literal that a `proof` block uses as a `u64`, for example), the compiled program gets
  another type (`i32`) and runs code that was not verified (upstream issue #3172). The erase run
  now compares the types of exec code, what it calls with which type arguments, and its literals,
  with the verified program, and reports an error where they differ. See
  [Ghost erasure](./erasure.md#exec-types-must-not-depend-on-ghost-code).
* **`-V fip-lint=fix`** cannot be combined with options that verify only part of the crate
  (`--no-verify`, `--verify-module`, `--verify-function`, `--no-lifetime`, ...), since a rewrite is
  kept only if the whole crate still verifies.
* **Trait impls that Verus cannot model.** Verus's model leaves out bounds on `Send`, `Sync` and
  `Unpin`, and higher-ranked lifetimes (`for<'a> ..`, including the one of an elided lifetime, as
  in `C: Tr<&u8>` or `F: Fn(&u8)`). A trait impl with such a bound, or with such a lifetime in
  the types of its header, would apply to more types in the model than in Rust, and two impls
  that rustc keeps apart only by it would overlap in the model; `ensures false` verified (on
  upstream too). So:
  * such an impl is an error where Verus would use it (inside `verus!`, or made by an
    `assume_specification`); mark it `#[verifier::external]` to keep it out of Verus. This
    includes a user's impl with `F: Fn(&T) -> R` (the upstream example
    `examples/iterators/map_and_filter.rs` is therefore expected to fail);
  * such an impl outside `verus!` (or in a crate that Verus does not verify) is not used by the
    model, but the trait-conflict check still sees it, so an impl that overlaps it in the model is
    still reported. This includes std's `Future` impls for `&mut F` and `Box<F>`
    (`F: Unpin`);
  * exception: std's impls and vstd's own may have a higher-ranked `Fn` bound, such as `Filter`'s
    `P: FnMut(&I::Item) -> bool`; rustc reports a user's impl that would overlap one of them;
  * a broadcast lemma (`broadcast proof fn`) cannot have such a bound either: its axiom is used
    for every type that satisfies its bounds in the model;
  * a `dyn` type with a higher-ranked lifetime (`dyn for<'a> Tr<&'a u8>`) is not supported: the
    model could not tell it from `dyn Tr<&'static u8>`;
  * specialization is not supported: a trait impl of the crate cannot be `default` or have
    `default` items (`#![feature(specialization)]`);
  * a where-clause on `Send`, `Sync` or `Unpin` (or with `for<'a>`) on an associated type of a
    trait (`type X: Val where Self: Send;`) is not supported, and an imported impl with one is not
    used by the model (outlives clauses such as `where Self: 'a` are fine);
  * coinductive traits (`#[rustc_coinductive]`) are not supported: an impl's bounds could assume
    the impl itself;
  * `#[verus::internal(external_trait_blanket)]`, which `verus!` puts on the blanket impl of an
    `external_trait_extension`, is rejected on any other impl (its items were not verified).
* Recursion through trait bounds that rustc satisfies from a where-clause was not seen by the
  termination check (`ensures false` verified, on upstream too):
  * a trait impl whose supertraits are satisfied through the impl itself, by way of another
    impl's bounds (`trait Sub: Tr`, `impl<C: Sub> Tr for C`, `impl Sub for W`), is an error (also
    when the trait reached that way has no items; this rejects the "clone box" idiom
    `trait Shape: ShapeClone` with `impl<T: Shape + Clone> ShapeClone for T` too);
  * a trait method implementation cannot have a trait where-clause that neither the trait's
    declaration of the method (with what it implies) nor the impl has, compared after
    normalization (Rust allows one that the impl entails, and the method then builds that
    dictionary from the impl itself), as it cannot have `requires` of its own;
  * in a function of an impl or a trait, a bound that rustc satisfies from the function's own
    where-clause (`proof fn lem() where Self: Tr`), and that the impl or trait does not give, is
    selected again without that where-clause; when that selects an impl, a call that needs it
    depends on it, and `Self::lem()` is a call to the impl's `lem` when the impl is inside
    `verus!`;
  * an external trait (`external_trait_specification`) that is coinductive is rejected, as a
    local one is, except the auto traits and the sizedness traits.

  The other bounds of functions are not affected. A trait impl with a bound on a trait that is
  not declared to Verus was already an error.
* **`no_unwind when true`** is `no_unwind`, as the [reference](./reference-unwind-sig.md) says,
  so `-V alloc-check-strict` accepts it.
* **Floating point (branch `fip+float`, in progress).** The Bool-valued ieee operations
  (classification, `ieee_eq`, `ieee_lt`, ..., and spec `<`, `<=`, `>`, `>=` on floats) are defined
  on the bit pattern in the default encoding, checked against `by(bit_vector)`; `f32_to_bits` and
  `f64_to_bits` work inside `by(bit_vector)`; vstd has `bits_eq` and `same_value`; `f32`/`f64`
  constant patterns are accepted and match with IEEE `==`, as in Rust; `ieee_neg` flips the sign
  bit, also of a NaN, in both encodings, and exec `-x` is supported; and vstd's `float_exec`
  specifies the exec operations: arithmetic up to `same_value`, comparisons and negation exactly,
  `as` casts (saturating to integers), and methods such as `to_bits`, `abs`, `max` and `floor`;
  `f16` has all of this too; bfloat16 (`core::num::f16b`) is specified by its bits and its exact
  widening to `f32`; and `vstd::float_model` is a generic model of the binary formats
  (`GenericFloat<E, M>`, rounding modes, the operations including `sqrt`, proved theorems such as
  IEEE rounding to nearest and `sqrt` on every bit pattern, and opt-in axioms tying the builtin
  operations and the executable `sqrt` to it) (see [Floating point](./reference-float.md)).
* **Specifications of `core` functions** count no allocations and no deallocations by default
  under `-V alloc-check` when the function cannot reach an allocator: no type parameters, a plain
  signature, not foreign (see [Specifications of functions of `core`](./reference-allocates.md#specifications-of-functions-of-core)).
* **Z3 5.4.2, not upstream's 4.16.0.** Z3 4.16.0 proves wrong values for floating point in its
  bit-blasted path. With a symbolic `x: f32`, `x == 0.5f32 ==> x as real == 2real` verified in
  `by(bit_vector)`, and so did `r as f32 == 0.75f32 ==> r == 0.75real` for a symbolic `r: real`;
  its `fp.fma` and `fp.rem` are wrong too. Z3 5.4.2 gives the right values. The fork therefore pins
  5.4.2. (Pinned 4.16.0, it rejected float `as real` and a non-literal `real` cast to a float in
  `bit_vector`.)
  - Resource counts differ: on the same queries, 5.x uses about 1.2 times the rlimit (median), so
    a proof near its rlimit may need a larger one.
  - Some proofs that 4.16.0 found needed more hints with 5.x; the ones in vstd, the tests and
    the examples have them.
* **Floats and the target.** The float specifications assume IEEE 754 arithmetic, each operation
  rounded on its own. When the crate being verified has a float type (`f16`, `f32` or `f64`,
  anywhere in its Verus code, also only in specifications), Verus reads rustc's target, the target
  features that are enabled and the cfg set, and reports once per crate:
  - an error for x86 or x86-64 without SSE2 and not soft-float (the i586 targets, or
    `-C target-feature=-sse2`), where floats are computed with the x87 FPU. Rust's platform
    support says that floating point there is not IEEE 754 compliant, "in particular when it
    comes to rounding and NaN payload bits".
  - an error for `f16` where rustc does not set both `cfg(target_has_reliable_f16)` and
    `cfg(target_has_reliable_f16_math)` (branch `fip+float`).
  - a warning for PowerPC SPE, m68k, Xtensa with its single-precision FPU, C-SKY with an FPU,
    Hexagon and AMD GPUs (all tier 3): their floating point has not been checked.

  Two differences are only documented: the legacy NaN encoding of MIPS before r6 (the
  specifications say nothing about the bits of a NaN that an operation makes), and the C ABI of
  i686, which returns floats in an x87 register, where a NaN's payload can change (`extern "C"`
  functions; Rust ABI functions are not affected). vstd itself (and `--is-core`) is not checked,
  so that it can be built for any target. `-V float-target-test=<facts>` checks a crate against
  a made-up target too, for testing Verus.
* **vstd.** Besides the modules above, the std specifications carry `allocates` bounds, and
  `vstd::std_specs::ptr` specifies `ptr::NonNull` (taken from upstream pull request #3258, which
  was not merged at the base commit).
* **Unsuffixed decimal literals in ghost code.** A literal like `1.5`, whose type (`real`, `f32`,
  `f64`) comes from type inference, now also works negated (`let a: f32 = -1.5;`, also `-(1.5)` and
  `-(-1.5)`: the signs are part of the literal, so `-0.0` is negative zero), with `==` and `!=`
  (`x == -1.5`: both operands have one type), on the left of `<`, `<=`, `>`, `>=` (`2.5 > x` is
  `x < 2.5`), on the left of `+`, `-`, `*`, `/` (`2.0 * x`: both operands have one type and keep
  their order, so `2.0 + x` is `2.0f32 + x`, not `x + 2.0f32`), and in a chain (`0.0 <= r < 1.0`:
  all elements have one type). Type inference rejected each of these forms before (E0282, E0283),
  so no program that was accepted changes meaning. A literal still needs a suffix when nothing
  else gives its type (`1.5 == 1.5`, `1.5 + 2.5 == 4.0`). (Proposed upstream too.)

## Tools and tests

* **verita** has a `use_verus_repo` key: a project with it is taken from the Verus repository
  being tested, instead of from `git_url`. `run_configuration_all.toml` uses it for vstd, whose
  sources must match the verifier.
* **rust_verify_test** finds `target-verus` next to the test binary as it was invoked, so the tests
  also work when `source/target` is a symbolic link. It also finds test binaries in the build
  directory layout of cargo 1.100.
* **`alloc_check_runtime`** (a test suite) runs verified programs with a counting
  `#[global_allocator]` at several optimization levels, and compares the allocator calls they make
  with their verified bounds.
* **Formatter and editor.** The syntax this fork adds (the `allocates` clause, bound
  specifications `T: Tr with { .. }`, and `become` in Verus code) is parsed by the `fip`
  branches of forks of [verusfmt](https://github.com/newsniper-org/verusfmt) and
  [verus-analyzer](https://github.com/newsniper-org/verus-analyzer). The released versions of
  both report it as a syntax error. (vstd is formatted with that verusfmt.)

## What is not changed

* **The SMT side.** The solver is Z3 5.4.2 rather than the 4.16.0 that upstream pins (above). `air`
  (the encoding into SMT queries) encodes queries as upstream does. It adds two things:
  - `-V triage` runs its diagnostics in a solver process of its own;
  - `isolate(..)` checks a query in parts. This check is the one addition to what has to be
    trusted ([assert ... by(tactic)](./reference-assert-by-tactic.md#checking-a-proof-on-its-own-isolate)).
    A part with `backend = cvc5` (in the source, or in `.verus-hints`) is proved by cvc5 alone,
    also in a Z3 run (`-V cvc5-smtlib`). So for that part, cvc5 is trusted, as in a `-V cvc5`
    run. (Likewise Z3, for `backend = z3` in a `-V cvc5` run.)
* **Command-line options.** No upstream option is removed or changes its meaning. The fork only
  adds options.

The fork has not been compared with upstream on code outside this repository's tests.
