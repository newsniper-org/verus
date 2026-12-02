use super::super::prelude::*;

use alloc::alloc::AllocatorNightly;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::alloc::{Allocator, AllocatorClone};

verus! {

// TODO
// (std 1.100 `alloc/src/slice.rs`: `Vec::from_raw_parts_in` on the box's buffer and allocator:
// it allocates, frees and drops nothing)
#[verifier::alloc_check_skip_drops]
pub assume_specification<T, A: Allocator>[ <[T]>::into_vec ](b: Box<[T], A>) -> (v: Vec<T, A>)
    ensures
        v@ == b@,
    allocates
        0int,
    deallocates
        0,
;

// std 1.100 `alloc/src/boxed/convert.rs`: `Box::clone_from_ref`, which allocates once (nothing
// for a zero-sized layout) and clones each element into place (`CloneToUninit` for `[T]`, bitwise
// for `TrivialClone` types). On a normal return it drops no `T` (its guards act only on
// unwinding), and it deallocates only if a `clone` does. (std's `fn from(slice: &[T])` takes a
// slice of any lifetime, not only the impl's `'a`.)
#[verifier::alloc_check_skip_drops]
pub assume_specification<'a, T: Clone>[ <Box<[T]> as core::convert::From<&'a [T]>>::from ](
    slice: &[T],
) -> (res: Box<[T]>)
    ensures
        res@.len() == slice@.len(),
        forall|i| #![all_triggers] 0 <= i < slice@.len() ==> cloned::<T>(slice@[i], res@[i]),
        slice@ =~= res@ ==> slice@ == res@,
    allocates
        (if slice@.len() == 0 {
            0int
        } else {
            1int
        }) + super::clone::seq_clone_allocates(slice@, slice@.len()),
    deallocates
        deallocates_when(
            super::clone::seq_clone_deallocations(slice@, slice@.len()),
            !super::super::alloc_check::clone_is_fip::<T>(),
        ),
;

pub assume_specification<T>[ Box::<T>::new ](t: T) -> (v: Box<T>)
    ensures
        *v == t,
    allocates
        1int,
    deallocates
        0,
;

pub assume_specification<T: core::default::Default>[ <Box<
    T,
> as core::default::Default>::default ]() -> (res: Box<T>)
    ensures
        T::default.ensures((), *res),
    allocates
        1 + call_allocations(T::default, ()),
    deallocates
        deallocates_when(call_deallocations(T::default, ()), call_deallocates(T::default, ())),
;

pub assume_specification<T>[ Rc::<T>::new ](t: T) -> (v: Rc<T>)
    ensures
        *v == t,
    allocates
        1,
    deallocates
        0,
;

pub assume_specification<T: core::default::Default>[ <Rc<
    T,
> as core::default::Default>::default ]() -> (res: Rc<T>)
    ensures
        T::default.ensures((), *res),
    allocates
        1 + call_allocations(T::default, ()),
    deallocates
        deallocates_when(call_deallocations(T::default, ()), call_deallocates(T::default, ())),
;

// Verus already special-cases `*` for `Arc` internally, so this is
// mostly for generic code that reaches `deref()` through a `Deref` bound
// rather than the built-in sugar. (This special-casing is why we can write
// `&**a` in the `returns` clause rather than needing to use a view-based spec.)
pub assume_specification<T: ?Sized, A: Allocator>[ <Arc<T, A> as core::ops::Deref>::deref ](
    a: &Arc<T, A>,
) -> (res: &T)
    returns
        &**a,
;

// `AsRef` is the same borrow of the contents as `Deref`.
pub assume_specification<T: ?Sized, A: Allocator>[ <Arc<T, A> as core::convert::AsRef<T>>::as_ref ](
    a: &Arc<T, A>,
) -> (res: &T)
    returns
        &**a,
;

pub assume_specification<T>[ Arc::<T>::new ](t: T) -> (v: Arc<T>)
    ensures
        *v == t,
    allocates
        1,
    deallocates
        0,
;

// `Arc<[T]>` from a slice clones each element into the new allocation.
pub assume_specification<'a, T: Clone>[ <Arc<[T]> as core::convert::From<&'a [T]>>::from ](
    s: &[T],
) -> (r: Arc<[T]>)
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> cloned::<T>(s@[i], #[trigger] r@[i]),
;

// `Arc<[T]>` from a `Vec` moves the elements, in order.
pub assume_specification<T, A: AllocatorNightly>[ <Arc<[T], A> as core::convert::From<
    Vec<T, A>,
>>::from ](v: Vec<T, A>) -> (r: Arc<[T], A>)
    ensures
        (*r)@ == v@,
;

pub assume_specification<T: core::default::Default>[ <Arc<
    T,
> as core::default::Default>::default ]() -> (res: Arc<T>)
    ensures
        T::default.ensures((), *res),
    allocates
        1 + call_allocations(T::default, ()),
    deallocates
        deallocates_when(call_deallocations(T::default, ()), call_deallocates(T::default, ())),
;

// `Rc` mirrors `Arc`'s Deref/AsRef/From feature set (see above for why `&**a`
// needs no separate axiom).
pub assume_specification<T: ?Sized, A: Allocator>[ <Rc<T, A> as core::ops::Deref>::deref ](
    a: &Rc<T, A>,
) -> (res: &T)
    returns
        &**a,
;

pub assume_specification<T: ?Sized, A: Allocator>[ <Rc<T, A> as core::convert::AsRef<T>>::as_ref ](
    a: &Rc<T, A>,
) -> (res: &T)
    returns
        &**a,
;

// `Rc<[T]>` from a slice clones each element into the new allocation.
pub assume_specification<'a, T: Clone>[ <Rc<[T]> as core::convert::From<&'a [T]>>::from ](
    s: &[T],
) -> (r: Rc<[T]>)
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> cloned::<T>(s@[i], #[trigger] r@[i]),
;

// `Rc<[T]>` from a `Vec` moves the elements, in order.
pub assume_specification<T, A: AllocatorNightly>[ <Rc<[T], A> as core::convert::From<
    Vec<T, A>,
>>::from ](v: Vec<T, A>) -> (r: Rc<[T], A>)
    ensures
        (*r)@ == v@,
;

// (fork) cloning an `Rc` increments its reference count and clones its allocator (the runtime's)
pub assume_specification<T: ?Sized, A: AllocatorClone>[ <Rc<T, A> as Clone>::clone ](
    source: &Rc<T, A>,
) -> Rc<T, A>
    returns
        source,
    allocates
        0,
    deallocates
        0,
;

// (fork) cloning an `Arc` increments its reference count and clones its allocator (the runtime's)
pub assume_specification<T: ?Sized, A: AllocatorClone>[ <Arc<T, A> as Clone>::clone ](
    source: &Arc<T, A>,
) -> Arc<T, A>
    returns
        source,
    allocates
        0,
    deallocates
        0,
;

pub assume_specification<T: Clone, A: Allocator + Clone>[ <Box<T, A> as Clone>::clone ](
    b: &Box<T, A>,
) -> (res: Box<T, A>)
    ensures
        cloned::<T>(**b, *res),
    allocates
        1 + call_allocations(T::clone, (&**b,)),
    deallocates
        deallocates_when(
            call_deallocations(T::clone, (&**b,)),
            !super::super::alloc_check::clone_is_fip::<T>(),
        ),
;

pub assume_specification<T, A: Allocator>[ Rc::<T, A>::try_unwrap ](v: Rc<T, A>) -> (result: Result<
    T,
    Rc<T, A>,
>)
    ensures
        match result {
            Ok(t) => t == *v,
            Err(e) => e == v,
        },
    allocates
        0,
    deallocates
        1,
;

pub assume_specification<T, A: Allocator>[ Rc::<T, A>::into_inner ](v: Rc<T, A>) -> (result: Option<
    T,
>)
    ensures
        result matches Some(t) ==> t == *v,
    allocates
        0,
    deallocates
        1,
;

} // verus!
