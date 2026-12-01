//! Support for checking `allocates` bounds of exec functions (`-V alloc-check`).
#[allow(unused_imports)]
use super::prelude::*;

verus! {

/// Types whose drop glue performs no allocation.
///
/// With `-V alloc-check`, every `Drop::drop` that a checked function may run must be bounded by
/// `allocates 0`. A generic function that may drop a value of a type parameter `T` therefore needs
/// the bound `T: AllocFreeDrop` (or `T: Copy`). An `unsafe impl AllocFreeDrop for X` is only
/// accepted under `-V alloc-check` when dropping an `X` cannot allocate, and every impl in the
/// program must be one that Verus checks.
///
/// The trait is `unsafe` because code that Verus does not see (for example, an unverified client
/// of a library verified with `-V check-api-safety`) could otherwise implement it for a type whose
/// drop allocates, and so break the bounds of the generic functions that rely on it.
pub unsafe trait AllocFreeDrop {

}

/// `T: Tr with { fn drop allocates 0; }` on a function's type parameter stands for the
/// precondition `bound_drop_alloc_free::<T>()`: inside the function, dropping a `T` allocates
/// nothing; at a call, Verus checks it for the type `T` is instantiated with (its drop glue) and
/// then assumes it. (No other code can show it.) The precondition may also be written directly
/// as a `requires` clause (or a conjunct `&&` of one), e.g. in a `#[verus_spec]` attribute. A
/// closure that instantiates `T` must have an `allocates` bound (or be `Copy`), and the check
/// needs -V alloc-check: without it, a caller must have the precondition itself.
pub uninterp spec fn bound_drop_alloc_free<T: ?Sized>() -> bool;

unsafe impl AllocFreeDrop for () {

}

unsafe impl AllocFreeDrop for bool {

}

unsafe impl AllocFreeDrop for char {

}

unsafe impl AllocFreeDrop for u8 {

}

unsafe impl AllocFreeDrop for u16 {

}

unsafe impl AllocFreeDrop for u32 {

}

unsafe impl AllocFreeDrop for u64 {

}

unsafe impl AllocFreeDrop for u128 {

}

unsafe impl AllocFreeDrop for usize {

}

unsafe impl AllocFreeDrop for i8 {

}

unsafe impl AllocFreeDrop for i16 {

}

unsafe impl AllocFreeDrop for i32 {

}

unsafe impl AllocFreeDrop for i64 {

}

unsafe impl AllocFreeDrop for i128 {

}

unsafe impl AllocFreeDrop for isize {

}

unsafe impl AllocFreeDrop for f32 {

}

unsafe impl AllocFreeDrop for f64 {

}

// fork (fip+float)
#[cfg(verus_keep_ghost)]
unsafe impl AllocFreeDrop for f16 {

}

// fork (fip+float): bfloat16, a `Copy` struct of a u16
#[cfg(verus_keep_ghost)]
unsafe impl AllocFreeDrop for core::num::f16b {

}

// fork (fip+float): `classify`'s result, a `Copy` enum without fields
unsafe impl AllocFreeDrop for core::num::FpCategory {

}

unsafe impl<'a, T: ?Sized> AllocFreeDrop for &'a T {

}

unsafe impl<'a, T: ?Sized> AllocFreeDrop for &'a mut T {

}

unsafe impl<T: AllocFreeDrop> AllocFreeDrop for Option<T> {

}

unsafe impl<T: AllocFreeDrop, E: AllocFreeDrop> AllocFreeDrop for Result<T, E> {

}

unsafe impl<A: AllocFreeDrop, B: AllocFreeDrop> AllocFreeDrop for (A, B) {

}

unsafe impl<A: AllocFreeDrop, B: AllocFreeDrop, C: AllocFreeDrop> AllocFreeDrop for (A, B, C) {

}

// (dropping it calls its allocator's `deallocate`, which allocates nothing, and drops the
// allocator, which is the runtime's)
#[cfg(feature = "alloc")]
unsafe impl<T: AllocFreeDrop, A: core::alloc::Allocator> AllocFreeDrop for alloc::boxed::Box<T, A> {

}

// (dropping it calls its allocator's `deallocate`, which allocates nothing, and drops the
// allocator, which is the runtime's)
#[cfg(feature = "alloc")]
unsafe impl<T: AllocFreeDrop, A: core::alloc::Allocator> AllocFreeDrop for alloc::vec::Vec<T, A> {

}

#[cfg(feature = "alloc")]
unsafe impl AllocFreeDrop for alloc::alloc::Global {

}

#[cfg(feature = "std")]
unsafe impl AllocFreeDrop for std::alloc::System {

}

#[cfg(feature = "alloc")]
unsafe impl AllocFreeDrop for alloc::string::String {

}

#[cfg(feature = "std")]
unsafe impl AllocFreeDrop for std::hash::RandomState {

}

/// Types whose drop glue does not deallocate memory: a `#[verifier::fip]` function (fully
/// in-place, FP²) may drop values of them on paths that return normally.
///
/// A `#[verifier::fip]` function must not deallocate. Its drops are checked on the MIR of the
/// compiled program, after drop elaboration: a value that is dropped there (rather than moved,
/// returned or reused) must have no drop glue at all, or be of a type that implements this trait
/// (a generic one needs the bound `T: NoDeallocDrop`). An `unsafe impl NoDeallocDrop for X` is
/// only accepted when dropping an `X` cannot deallocate: `X` is not a `Box`, its own `Drop`
/// (if any) is `#[verifier::fip]`, and each of its fields has no drop glue or is
/// `NoDeallocDrop`. Every impl in the program is checked, whichever crate it is in.
/// `AllocFreeDrop` is a supertrait: such a drop does not allocate either.
pub unsafe trait NoDeallocDrop: AllocFreeDrop {

}

/// Dropping a value of type `T` may deallocate (false for a `NoDeallocDrop` type)
pub uninterp spec fn drop_may_deallocate<T: ?Sized>() -> bool;

pub broadcast axiom fn axiom_no_dealloc_drop<T: NoDeallocDrop + ?Sized>()
    ensures
        !#[trigger] drop_may_deallocate::<T>(),
;

/// -V alloc-check: the number of deallocations of dropping the value `v` (running its drop glue).
/// Not defined for most types yet (counting implicit drops is still to come); 0 for a type whose
/// drop cannot deallocate.
pub uninterp spec fn drop_deallocations<T>(v: T) -> nat;

pub broadcast axiom fn axiom_drop_deallocations_no_dealloc<T>(v: T)
    ensures
        !drop_may_deallocate::<T>() ==> #[trigger] drop_deallocations(v) == 0,
;

/// -V alloc-check: the number of deallocations of dropping the values of `s` (in order)
pub open spec fn seq_drop_deallocations<T>(s: Seq<T>) -> nat {
    seq_prefix_drop_deallocations(s, s.len())
}

/// -V alloc-check: the number of deallocations of dropping the first `n` values of `s`
pub open spec fn seq_prefix_drop_deallocations<T>(s: Seq<T>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        seq_prefix_drop_deallocations(s, (n - 1) as nat) + drop_deallocations(s[n - 1])
    }
}

pub proof fn lemma_seq_prefix_drop_deallocations_no_dealloc<T>(s: Seq<T>, n: nat)
    ensures
        !drop_may_deallocate::<T>() ==> seq_prefix_drop_deallocations(s, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_seq_prefix_drop_deallocations_no_dealloc(s, (n - 1) as nat);
        axiom_drop_deallocations_no_dealloc(s[n - 1]);
    }
}

pub broadcast proof fn lemma_seq_drop_deallocations_no_dealloc<T>(s: Seq<T>)
    ensures
        !drop_may_deallocate::<T>() ==> #[trigger] seq_drop_deallocations(s) == 0,
{
    lemma_seq_prefix_drop_deallocations_no_dealloc(s, s.len());
}

/// -V alloc-check: the deallocation of a box's own block when the box is dropped: 1, or 0 for a
/// zero-sized `T` (whose box has no block)
pub open spec fn box_block_deallocations<T>() -> nat {
    if super::layout::size_of::<T>() > 0 {
        1
    } else {
        0
    }
}

/// Dropping a `Box` drops its contents and frees its block (through its allocator, which it
/// then drops: for an allocator whose drop cannot deallocate, such as `Global`)
#[cfg(feature = "alloc")]
pub broadcast axiom fn axiom_drop_deallocations_box<T, A: core::alloc::Allocator>(
    b: alloc::boxed::Box<T, A>,
)
    ensures
        !drop_may_deallocate::<A>() ==> #[trigger] drop_deallocations(b) == drop_deallocations(*b)
            + box_block_deallocations::<T>(),
;

/// Dropping a `String` frees its buffer, if it has one
#[cfg(feature = "alloc")]
pub broadcast axiom fn axiom_drop_deallocations_string(s: alloc::string::String)
    ensures
        #[trigger] drop_deallocations(s) <= 1,
;

/// Dropping an `Rc` drops its contents and frees its block when it is the last reference (which
/// its value does not tell)
#[cfg(feature = "alloc")]
pub broadcast axiom fn axiom_drop_deallocations_rc<T, A: core::alloc::Allocator>(
    r: alloc::rc::Rc<T, A>,
)
    ensures
        !drop_may_deallocate::<A>() ==> #[trigger] drop_deallocations(r) <= 1 + drop_deallocations(
            *r,
        ),
;

/// Dropping an `Arc` drops its contents and frees its block when it is the last reference (which
/// its value does not tell)
#[cfg(feature = "alloc")]
pub broadcast axiom fn axiom_drop_deallocations_arc<T, A: core::alloc::Allocator>(
    r: alloc::sync::Arc<T, A>,
)
    ensures
        !drop_may_deallocate::<A>() ==> #[trigger] drop_deallocations(r) <= 1 + drop_deallocations(
            *r,
        ),
;

pub broadcast axiom fn axiom_drop_deallocations_option<T>(o: Option<T>)
    ensures
        #[trigger] drop_deallocations(o) == match o {
            Some(t) => drop_deallocations(t),
            None => 0nat,
        },
;

pub broadcast axiom fn axiom_drop_deallocations_result<T, E>(r: Result<T, E>)
    ensures
        #[trigger] drop_deallocations(r) == match r {
            Ok(t) => drop_deallocations(t),
            Err(e) => drop_deallocations(e),
        },
;

pub broadcast axiom fn axiom_drop_deallocations_tuple2<A, B>(p: (A, B))
    ensures
        #[trigger] drop_deallocations(p) == drop_deallocations(p.0) + drop_deallocations(p.1),
;

pub broadcast axiom fn axiom_drop_deallocations_tuple3<A, B, C>(p: (A, B, C))
    ensures
        #[trigger] drop_deallocations(p) == drop_deallocations(p.0) + drop_deallocations(p.1)
            + drop_deallocations(p.2),
;

/// A `Copy` type has no drop glue
pub broadcast axiom fn axiom_copy_no_dealloc_drop<T: Copy>()
    ensures
        !#[trigger] drop_may_deallocate::<T>(),
;

pub broadcast group group_alloc_check_axioms {
    axiom_no_dealloc_drop,
    axiom_drop_deallocations_no_dealloc,
    lemma_seq_drop_deallocations_no_dealloc,
    #[cfg(feature = "alloc")]
    axiom_drop_deallocations_box,
    #[cfg(feature = "alloc")]
    axiom_drop_deallocations_string,
    #[cfg(feature = "alloc")]
    axiom_drop_deallocations_rc,
    #[cfg(feature = "alloc")]
    axiom_drop_deallocations_arc,
    axiom_drop_deallocations_option,
    axiom_drop_deallocations_result,
    axiom_drop_deallocations_tuple2,
    axiom_drop_deallocations_tuple3,
    axiom_copy_no_dealloc_drop,
    group_op_marker_axioms,
}

unsafe impl NoDeallocDrop for () {

}

unsafe impl NoDeallocDrop for bool {

}

unsafe impl NoDeallocDrop for char {

}

unsafe impl NoDeallocDrop for u8 {

}

unsafe impl NoDeallocDrop for u16 {

}

unsafe impl NoDeallocDrop for u32 {

}

unsafe impl NoDeallocDrop for u64 {

}

unsafe impl NoDeallocDrop for u128 {

}

unsafe impl NoDeallocDrop for usize {

}

unsafe impl NoDeallocDrop for i8 {

}

unsafe impl NoDeallocDrop for i16 {

}

unsafe impl NoDeallocDrop for i32 {

}

unsafe impl NoDeallocDrop for i64 {

}

unsafe impl NoDeallocDrop for i128 {

}

unsafe impl NoDeallocDrop for isize {

}

unsafe impl NoDeallocDrop for f32 {

}

unsafe impl NoDeallocDrop for f64 {

}

// fork (fip+float)
#[cfg(verus_keep_ghost)]
unsafe impl NoDeallocDrop for f16 {

}

// fork (fip+float)
#[cfg(verus_keep_ghost)]
unsafe impl NoDeallocDrop for core::num::f16b {

}

// fork (fip+float)
unsafe impl NoDeallocDrop for core::num::FpCategory {

}

unsafe impl<'a, T: ?Sized> NoDeallocDrop for &'a T {

}

unsafe impl<'a, T: ?Sized> NoDeallocDrop for &'a mut T {

}

unsafe impl<T: NoDeallocDrop> NoDeallocDrop for Option<T> {

}

unsafe impl<T: NoDeallocDrop, E: NoDeallocDrop> NoDeallocDrop for Result<T, E> {

}

unsafe impl<A: NoDeallocDrop, B: NoDeallocDrop> NoDeallocDrop for (A, B) {

}

unsafe impl<A: NoDeallocDrop, B: NoDeallocDrop, C: NoDeallocDrop> NoDeallocDrop for (A, B, C) {

}

// (no drop glue)
unsafe impl<T: ?Sized> AllocFreeDrop for core::marker::PhantomData<T> {

}

unsafe impl<T: ?Sized> NoDeallocDrop for core::marker::PhantomData<T> {

}

unsafe impl<T: ?Sized> AllocFreeDrop for core::mem::ManuallyDrop<T> {

}

unsafe impl<T: ?Sized> NoDeallocDrop for core::mem::ManuallyDrop<T> {

}

unsafe impl<T: ?Sized> AllocFreeDrop for *mut T {

}

unsafe impl<T: ?Sized> NoDeallocDrop for *mut T {

}

unsafe impl<T: ?Sized> AllocFreeDrop for *const T {

}

unsafe impl<T: ?Sized> NoDeallocDrop for *const T {

}

#[cfg(feature = "std")]
unsafe impl NoDeallocDrop for std::hash::RandomState {

}

/// The allocators themselves are the runtime (FP²'s memory manager): -V alloc-check counts a
/// program's calls to an allocator (`allocate` and `allocate_zeroed` are one allocation each;
/// `grow`, `grow_zeroed` and `shrink` one allocation and may deallocate; `deallocate`
/// deallocates), and nothing that an allocator's own code (its `Allocator`, `Clone` and `Drop`
/// impls) allocates, deallocates or uses of the stack. Dropping an allocator is not a
/// deallocation of the program's.
#[cfg(feature = "alloc")]
unsafe impl NoDeallocDrop for alloc::alloc::Global {

}

#[cfg(feature = "std")]
unsafe impl NoDeallocDrop for std::alloc::System {

}

/// The address of a block `NonNull<[u8]>` (as an allocator returns it)
pub open spec fn block_addr(block: core::ptr::NonNull<[u8]>) -> usize {
    super::std_specs::ptr::spec_nonnull_as_ptr(block)@.addr
}

/// The length of a block `NonNull<[u8]>`
pub open spec fn block_len(block: core::ptr::NonNull<[u8]>) -> usize {
    super::std_specs::ptr::spec_nonnull_as_ptr(block)@.metadata
}

/// The provenance of a block `NonNull<[u8]>`
pub open spec fn block_provenance(block: core::ptr::NonNull<[u8]>) -> super::raw_ptr::Provenance {
    super::std_specs::ptr::spec_nonnull_as_ptr(block)@.provenance
}

/// The receipt for a block that an `Allocator` impl handed out ([`hand_out`]): it gives no access
/// to the block, and [`reclaim`] turns it back into the block's permission when the block is
/// returned to `deallocate` (or `grow`, `shrink`).
#[verifier::external_body]
pub tracked struct Handout {
    _no_copy: NoCopy,
}

impl Handout {
    pub uninterp spec fn addr(self) -> usize;

    pub uninterp spec fn len(self) -> usize;

    pub uninterp spec fn provenance(self) -> super::raw_ptr::Provenance;
}

/// Gives up the permission of `block` (as std's containers own the memory that an allocator
/// returns): in the body of a user's `Allocator::allocate` (or `allocate_zeroed`, `grow`,
/// `grow_zeroed`, `shrink`), the block returned in `Ok` must be the last one this call handed out
/// (or got from another allocator), and Verus allows `hand_out` only there. The receipt can be
/// kept, to [`reclaim`] the block later.
pub axiom fn hand_out(
    tracked pt: super::raw_ptr::PointsToRaw,
    block: core::ptr::NonNull<[u8]>,
) -> (tracked h: Handout)
    requires
        pt.is_range(block_addr(block) as int, block_len(block) as int),
        pt.provenance() == block_provenance(block),
    ensures
        h.addr() == block_addr(block),
        h.len() == block_len(block),
        h.provenance() == pt.provenance(),
;

/// Takes back the permission of the block that the caller of `deallocate` (or `grow`, `shrink`)
/// returns: std's `Allocator` contract says that `ptr` is a block this allocator (or an equivalent
/// one) handed out and that the caller no longer uses it. Verus allows `reclaim` only in the body
/// of a user's `Allocator::deallocate` (or `grow`, `grow_zeroed`, `shrink`), with that method's
/// `ptr`, at most once (and, in `grow` or `shrink`, not if it returns `Err`: the old block is then
/// still the caller's). The receipt says what the block was.
pub axiom fn reclaim(
    ptr: core::ptr::NonNull<u8>,
    layout: core::alloc::Layout,
    tracked h: Handout,
) -> (tracked pt: super::raw_ptr::PointsToRaw)
    requires
        h.addr() == super::std_specs::ptr::spec_nonnull_as_ptr(ptr)@.addr,
        super::std_specs::rust_1_100::spec_layout_size(layout) <= h.len(),
    ensures
        pt.is_range(h.addr() as int, h.len() as int),
        pt.provenance() == h.provenance(),
;

} // verus!
// Marker traits for the operator traits of `core` (FP²'s `fip` and `fbip` for one trait's
// methods). For an operator trait `Op` (`Add`, `PartialEq`, `Index`, ...), there are three
// levels, each a supertrait of the next:
//
// - `FbipOp`: every method of `X`'s `Op` impl that the impl defines is bounded by `allocates 0`
//   (FP²'s `fbip`: no allocation). A generic call of an `Op` method through `T: FbipOp` is
//   charged 0 by `-V alloc-check`.
// - `FipOp`: also, each of those methods is `#[verifier::fip]` (FP²'s `fip`: no allocation, no
//   deallocation). A `#[verifier::fip]` function may call an `Op` method through `T: FipOp`.
// - `FipStrictOp`: also, each of those methods is `#[verifier::fip(strict)]` (constant stack
//   space). A `#[verifier::fip(strict)]` function may call an `Op` method through
//   `T: FipStrictOp` (except `Ord::{max, min, clamp}` and `Clone::clone_from`, which drop a `T`).
//
// The methods an impl does not define run `core`'s provided bodies, which call only the trait's
// own methods (`ne` calls `eq`, `lt` calls `partial_cmp`). `Ord`'s provided `max`, `min` and
// `clamp` also drop a value of `Self`: so `FbipOrd` needs `AllocFreeDrop` and `FipOrd` needs
// `NoDeallocDrop`. So does `Clone`'s provided `clone_from` (`*self = source.clone()`), and so
// `FbipClone` and `FipClone` need them too. The markers follow the supertraits of the operator traits (`FipOrd` implies
// `FipPartialOrd` and `FipPartialEq`, `FipIndexMut` implies `FipIndex`).
//
// The traits are `unsafe`, and every impl outside vstd is checked by `-V alloc-check` (an impl
// in a crate that was not verified with it is rejected where it is used). vstd's impls for the
// primitive types are trusted.
macro_rules! def_op_markers {
    ($($op:path => $fbip:ident, $fip:ident, $strict:ident [$($g:tt)*] [$($a:tt)*] [$($sup_fbip:tt)*] [$($sup_fip:tt)*] [$($sup_strict:tt)*];)*) => {
        verus! {
            $(
                pub unsafe trait $fbip<$($g)*>: $op<$($a)*> $($sup_fbip)* {}
                pub unsafe trait $fip<$($g)*>: $fbip<$($a)*> $($sup_fip)* {}
                pub unsafe trait $strict<$($g)*>: $fip<$($a)*> $($sup_strict)* {}
            )*
        }
    };
}

def_op_markers! {
    core::ops::Neg => FbipNeg, FipNeg, FipStrictNeg [] [] [] [] [];
    core::ops::Not => FbipNot, FipNot, FipStrictNot [] [] [] [] [];
    core::ops::Add => FbipAdd, FipAdd, FipStrictAdd [Rhs = Self] [Rhs] [] [] [];
    core::ops::Sub => FbipSub, FipSub, FipStrictSub [Rhs = Self] [Rhs] [] [] [];
    core::ops::Mul => FbipMul, FipMul, FipStrictMul [Rhs = Self] [Rhs] [] [] [];
    core::ops::Div => FbipDiv, FipDiv, FipStrictDiv [Rhs = Self] [Rhs] [] [] [];
    core::ops::Rem => FbipRem, FipRem, FipStrictRem [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitAnd => FbipBitAnd, FipBitAnd, FipStrictBitAnd [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitOr => FbipBitOr, FipBitOr, FipStrictBitOr [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitXor => FbipBitXor, FipBitXor, FipStrictBitXor [Rhs = Self] [Rhs] [] [] [];
    core::ops::Shl => FbipShl, FipShl, FipStrictShl [Rhs = Self] [Rhs] [] [] [];
    core::ops::Shr => FbipShr, FipShr, FipStrictShr [Rhs = Self] [Rhs] [] [] [];
    core::ops::AddAssign => FbipAddAssign, FipAddAssign, FipStrictAddAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::SubAssign => FbipSubAssign, FipSubAssign, FipStrictSubAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::MulAssign => FbipMulAssign, FipMulAssign, FipStrictMulAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::DivAssign => FbipDivAssign, FipDivAssign, FipStrictDivAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::RemAssign => FbipRemAssign, FipRemAssign, FipStrictRemAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitAndAssign => FbipBitAndAssign, FipBitAndAssign, FipStrictBitAndAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitOrAssign => FbipBitOrAssign, FipBitOrAssign, FipStrictBitOrAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::BitXorAssign => FbipBitXorAssign, FipBitXorAssign, FipStrictBitXorAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::ShlAssign => FbipShlAssign, FipShlAssign, FipStrictShlAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::ShrAssign => FbipShrAssign, FipShrAssign, FipStrictShrAssign [Rhs = Self] [Rhs] [] [] [];
    core::ops::Index => FbipIndex, FipIndex, FipStrictIndex [Idx: ?Sized] [Idx] [] [] [];
    core::ops::IndexMut => FbipIndexMut, FipIndexMut, FipStrictIndexMut [Idx: ?Sized] [Idx] [+ FbipIndex<Idx>] [+ FipIndex<Idx>] [+ FipStrictIndex<Idx>];
    core::ops::Deref => FbipDeref, FipDeref, FipStrictDeref [] [] [] [] [];
    core::ops::DerefMut => FbipDerefMut, FipDerefMut, FipStrictDerefMut [] [] [+ FbipDeref] [+ FipDeref] [+ FipStrictDeref];
    core::cmp::PartialEq => FbipPartialEq, FipPartialEq, FipStrictPartialEq [Rhs: ?Sized = Self] [Rhs] [] [] [];
    core::cmp::PartialOrd => FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd [Rhs: ?Sized = Self] [Rhs] [+ FbipPartialEq<Rhs>] [+ FipPartialEq<Rhs>] [+ FipStrictPartialEq<Rhs>];
    core::cmp::Ord => FbipOrd, FipOrd, FipStrictOrd [] [] [+ FbipPartialOrd + AllocFreeDrop] [+ FipPartialOrd + NoDeallocDrop] [+ FipStrictPartialOrd];
    core::clone::Clone => FbipClone, FipClone, FipStrictClone [] [] [+ AllocFreeDrop] [+ NoDeallocDrop] [];
    core::convert::From => FbipFrom, FipFrom, FipStrictFrom [T] [T] [] [] [];
    core::convert::Into => FbipInto, FipInto, FipStrictInto [T] [T] [] [] [];
}

// vstd's impls for the primitive types (trusted: std's arithmetic, bit operations and comparisons
// of primitives neither allocate nor deallocate, and use bounded stack space)
macro_rules! op_marker_impls {
    ($markers:tt [$($t:ty)*]) => {
        $(op_marker_impls!(@one $t $markers);)*
    };
    (@one $t:ty [$($fbip:ident, $fip:ident, $strict:ident);*]) => {
        verus! {
            $(
                unsafe impl $fbip for $t {}
                unsafe impl $fip for $t {}
                unsafe impl $strict for $t {}
            )*
        }
    };
}

op_marker_impls!([
    FbipAdd, FipAdd, FipStrictAdd; FbipSub, FipSub, FipStrictSub; FbipMul, FipMul, FipStrictMul;
    FbipDiv, FipDiv, FipStrictDiv; FbipRem, FipRem, FipStrictRem;
    FbipBitAnd, FipBitAnd, FipStrictBitAnd; FbipBitOr, FipBitOr, FipStrictBitOr;
    FbipBitXor, FipBitXor, FipStrictBitXor; FbipShl, FipShl, FipStrictShl;
    FbipShr, FipShr, FipStrictShr; FbipNot, FipNot, FipStrictNot;
    FbipAddAssign, FipAddAssign, FipStrictAddAssign; FbipSubAssign, FipSubAssign, FipStrictSubAssign;
    FbipMulAssign, FipMulAssign, FipStrictMulAssign; FbipDivAssign, FipDivAssign, FipStrictDivAssign;
    FbipRemAssign, FipRemAssign, FipStrictRemAssign;
    FbipBitAndAssign, FipBitAndAssign, FipStrictBitAndAssign;
    FbipBitOrAssign, FipBitOrAssign, FipStrictBitOrAssign;
    FbipBitXorAssign, FipBitXorAssign, FipStrictBitXorAssign;
    FbipShlAssign, FipShlAssign, FipStrictShlAssign; FbipShrAssign, FipShrAssign, FipStrictShrAssign;
    FbipPartialEq, FipPartialEq, FipStrictPartialEq; FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd;
    FbipOrd, FipOrd, FipStrictOrd
] [u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize]);

op_marker_impls!([FbipNeg, FipNeg, FipStrictNeg] [i8 i16 i32 i64 i128 isize]);

op_marker_impls!([
    FbipNot, FipNot, FipStrictNot; FbipBitAnd, FipBitAnd, FipStrictBitAnd;
    FbipBitOr, FipBitOr, FipStrictBitOr; FbipBitXor, FipBitXor, FipStrictBitXor;
    FbipBitAndAssign, FipBitAndAssign, FipStrictBitAndAssign;
    FbipBitOrAssign, FipBitOrAssign, FipStrictBitOrAssign;
    FbipBitXorAssign, FipBitXorAssign, FipStrictBitXorAssign;
    FbipPartialEq, FipPartialEq, FipStrictPartialEq; FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd;
    FbipOrd, FipOrd, FipStrictOrd
] [bool]);

op_marker_impls!([
    FbipPartialEq, FipPartialEq, FipStrictPartialEq; FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd;
    FbipOrd, FipOrd, FipStrictOrd
] [char]);

// `From` and `Into`: std's blanket `impl<T, U: From<T>> Into<U> for T` is `U::from(x)`, so a
// `From` marker gives the `Into` marker of the other direction (the markers of an `Into` impl
// that a crate writes itself are checked like the others). The reflexive `impl<T> From<T> for T`
// returns its argument.
verus! {

unsafe impl<T, U: FbipFrom<T>> FbipInto<U> for T {

}

unsafe impl<T, U: FipFrom<T>> FipInto<U> for T {

}

unsafe impl<T, U: FipStrictFrom<T>> FipStrictInto<U> for T {

}

unsafe impl<T> FbipFrom<T> for T {

}

unsafe impl<T> FipFrom<T> for T {

}

unsafe impl<T> FipStrictFrom<T> for T {

}

// fork (fip+float): `From<f16b> for f32` shifts the bits
#[cfg(verus_keep_ghost)]
unsafe impl FbipFrom<core::num::f16b> for f32 {

}

#[cfg(verus_keep_ghost)]
unsafe impl FipFrom<core::num::f16b> for f32 {

}

#[cfg(verus_keep_ghost)]
unsafe impl FipStrictFrom<core::num::f16b> for f32 {

}

} // verus!
// (std's `clone` of these types returns a copy of the value, and so does its `clone_from`; their
// drops do nothing)
op_marker_impls!([FbipClone, FipClone, FipStrictClone] [
    u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize bool char f32 f64
]);
// fork (fip+float)
#[cfg(verus_keep_ghost)]
op_marker_impls!([FbipClone, FipClone, FipStrictClone][f16]);
// fork (fip+float): bfloat16's `clone` copies, and its `eq`/`partial_cmp` (and so the provided
// `ne`/`lt`/..) compare without allocating
#[cfg(verus_keep_ghost)]
op_marker_impls!([
    FbipClone, FipClone, FipStrictClone; FbipPartialEq, FipPartialEq, FipStrictPartialEq;
    FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd
] [core::num::f16b]);
// fork (fip+float): the floats' comparisons are primitive comparisons, with no call (core 1.100
// `core/src/cmp.rs:2170-2186`: `eq` and `ne` are `*self == *other` and `*self != *other`;
// `:2250-2290`: `partial_cmp` matches on `*self <= *other` and `*self >= *other`, and `lt` .. `ge`
// are the primitive `<` .. `>=`)
op_marker_impls!([
    FbipPartialEq, FipPartialEq, FipStrictPartialEq; FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd
] [f32 f64]);
#[cfg(verus_keep_ghost)]
op_marker_impls!([
    FbipPartialEq, FipPartialEq, FipStrictPartialEq; FbipPartialOrd, FipPartialOrd, FipStrictPartialOrd
] [f16]);
// fork (fip+float): `FpCategory`'s derived `clone` copies and its derived `eq` compares the
// variants (`#[derive(Copy, Clone, PartialEq, Eq, Debug)]` on an enum without fields, core 1.100
// `core/src/num/mod.rs:1529-1569`)
op_marker_impls!([
    FbipClone, FipClone, FipStrictClone; FbipPartialEq, FipPartialEq, FipStrictPartialEq
] [core::num::FpCategory]);

verus! {

// The comparison markers at the level of specifications, for the `deallocates_when` conditions
// and `allocates` bounds of std's functions that compare their arguments (`Option::eq`,
// `<[T]>::contains`, `<[T]>::sort_unstable`, ...): such a function deallocates only if a
// comparison it makes does, and allocates only what its comparisons allocate.
/// `T`'s `PartialEq<Rhs>` methods neither allocate nor deallocate (`T: FipPartialEq<Rhs>`)
pub uninterp spec fn partial_eq_is_fip<
    T: core::marker::PointeeSized,
    Rhs: core::marker::PointeeSized,
>() -> bool;

/// `T`'s `PartialOrd<Rhs>` methods neither allocate nor deallocate (`T: FipPartialOrd<Rhs>`)
pub uninterp spec fn partial_ord_is_fip<
    T: core::marker::PointeeSized,
    Rhs: core::marker::PointeeSized,
>() -> bool;

/// `T`'s `Ord` methods neither allocate nor deallocate, and neither does dropping a `T`
/// (`T: FipOrd`)
pub uninterp spec fn ord_is_fip<T: core::marker::PointeeSized>() -> bool;

/// `T`'s `Clone` methods neither allocate nor deallocate, and neither does dropping a `T`
/// (`T: FipClone`). For the `deallocates_when` conditions of std's functions that clone their
/// elements (`<[T]>::to_vec`).
pub uninterp spec fn clone_is_fip<T>() -> bool;

/// `T`'s `Ord` methods (and those of its supertraits) allocate nothing, and neither does dropping
/// a `T` (`T: FbipOrd`)
pub uninterp spec fn ord_is_fbip<T: core::marker::PointeeSized>() -> bool;

pub broadcast axiom fn axiom_partial_eq_is_fip<T: FipPartialEq<Rhs> + ?Sized, Rhs: ?Sized>()
    ensures
        #[trigger] partial_eq_is_fip::<T, Rhs>(),
;

pub broadcast axiom fn axiom_partial_ord_is_fip<T: FipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>()
    ensures
        #[trigger] partial_ord_is_fip::<T, Rhs>(),
;

pub broadcast axiom fn axiom_ord_is_fip<T: FipOrd + ?Sized>()
    ensures
        #[trigger] ord_is_fip::<T>(),
;

pub broadcast axiom fn axiom_ord_is_fbip<T: FbipOrd + ?Sized>()
    ensures
        #[trigger] ord_is_fbip::<T>(),
;

pub broadcast axiom fn axiom_clone_is_fip<T: FipClone>()
    ensures
        #[trigger] clone_is_fip::<T>(),
;

// `FbipOp`: the methods of `T`'s impl allocate nothing (each method the impl defines is bounded
// by a literal `allocates 0`; the others run `core`'s provided bodies, which call only the
// trait's own methods, and, for `Ord::{max, min, clamp}`, drop a `T`, which `AllocFreeDrop`
// bounds)
pub broadcast axiom fn axiom_fbip_eq<T: FbipPartialEq<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialEq<Rhs>>::eq, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_ne<T: FbipPartialEq<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialEq<Rhs>>::ne, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_partial_cmp<T: FbipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>(
    a: &T,
    b: &Rhs,
)
    ensures
        #[trigger] call_allocations(<T as PartialOrd<Rhs>>::partial_cmp, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_lt<T: FbipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialOrd<Rhs>>::lt, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_le<T: FbipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialOrd<Rhs>>::le, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_gt<T: FbipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialOrd<Rhs>>::gt, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_ge<T: FbipPartialOrd<Rhs> + ?Sized, Rhs: ?Sized>(a: &T, b: &Rhs)
    ensures
        #[trigger] call_allocations(<T as PartialOrd<Rhs>>::ge, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_cmp<T: FbipOrd + ?Sized>(a: &T, b: &T)
    ensures
        #[trigger] call_allocations(<T as Ord>::cmp, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_max<T: FbipOrd>(a: T, b: T)
    ensures
        #[trigger] call_allocations(<T as Ord>::max, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_min<T: FbipOrd>(a: T, b: T)
    ensures
        #[trigger] call_allocations(<T as Ord>::min, (a, b)) == 0,
;

pub broadcast axiom fn axiom_fbip_clone<T: FbipClone>(a: &T)
    ensures
        #[trigger] call_allocations(<T as Clone>::clone, (a,)) == 0,
;

pub broadcast axiom fn axiom_fbip_from<T, U: FbipFrom<T>>(v: T)
    ensures
        #[trigger] call_allocations(<U as From<T>>::from, (v,)) == 0,
;

pub broadcast axiom fn axiom_fbip_into<T: FbipInto<U>, U>(v: T)
    ensures
        #[trigger] call_allocations(<T as Into<U>>::into, (v,)) == 0,
;

// vstd's impls for std's impls that compare through their type arguments (trusted: `Option`'s
// comparisons compare the contents by reference, and the impls for references forward to the
// referent's methods; `Option`'s drop is covered by its `AllocFreeDrop`/`NoDeallocDrop` impls)
unsafe impl<T: FbipPartialEq> FbipPartialEq for Option<T> {

}

unsafe impl<T: FipPartialEq> FipPartialEq for Option<T> {

}

unsafe impl<T: FipStrictPartialEq> FipStrictPartialEq for Option<T> {

}

unsafe impl<T: FbipPartialOrd> FbipPartialOrd for Option<T> {

}

unsafe impl<T: FipPartialOrd> FipPartialOrd for Option<T> {

}

unsafe impl<T: FipStrictPartialOrd> FipStrictPartialOrd for Option<T> {

}

unsafe impl<T: FbipOrd> FbipOrd for Option<T> {

}

unsafe impl<T: FipOrd> FipOrd for Option<T> {

}

unsafe impl<T: FipStrictOrd> FipStrictOrd for Option<T> {

}

unsafe impl<'a, 'b, A: ?Sized + FbipPartialEq<B>, B: ?Sized> FbipPartialEq<&'b B> for &'a A {

}

unsafe impl<'a, 'b, A: ?Sized + FipPartialEq<B>, B: ?Sized> FipPartialEq<&'b B> for &'a A {

}

unsafe impl<'a, 'b, A: ?Sized + FipStrictPartialEq<B>, B: ?Sized> FipStrictPartialEq<
    &'b B,
> for &'a A {

}

unsafe impl<'a, 'b, A: ?Sized + FbipPartialOrd<B>, B: ?Sized> FbipPartialOrd<&'b B> for &'a A {

}

unsafe impl<'a, 'b, A: ?Sized + FipPartialOrd<B>, B: ?Sized> FipPartialOrd<&'b B> for &'a A {

}

unsafe impl<'a, 'b, A: ?Sized + FipStrictPartialOrd<B>, B: ?Sized> FipStrictPartialOrd<
    &'b B,
> for &'a A {

}

unsafe impl<'a, A: ?Sized + FbipOrd> FbipOrd for &'a A {

}

unsafe impl<'a, A: ?Sized + FipOrd> FipOrd for &'a A {

}

unsafe impl<'a, A: ?Sized + FipStrictOrd> FipStrictOrd for &'a A {

}

pub broadcast group group_op_marker_axioms {
    axiom_partial_eq_is_fip,
    axiom_partial_ord_is_fip,
    axiom_ord_is_fip,
    axiom_ord_is_fbip,
    axiom_clone_is_fip,
    axiom_fbip_eq,
    axiom_fbip_ne,
    axiom_fbip_partial_cmp,
    axiom_fbip_lt,
    axiom_fbip_le,
    axiom_fbip_gt,
    axiom_fbip_ge,
    axiom_fbip_cmp,
    axiom_fbip_max,
    axiom_fbip_min,
    axiom_fbip_clone,
    axiom_fbip_from,
    axiom_fbip_into,
}

} // verus!
