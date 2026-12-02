use super::super::prelude::*;
use super::super::slice::SliceIndexSpec;
use super::cmp::OrdSpec;
use super::core::IndexSpec;
use super::iter::IteratorSpec;
use super::range::{
    ExRange, RangeBoundsSpec, slice_range_end, slice_range_start, slice_range_valid,
    spec_range_inclusive_is_empty,
};

use core::cmp::Ordering;
use core::ops::{
    Index, IndexMut, Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive,
};
use core::slice::{Chunks, Iter, IterMut, SliceIndex};

use super::iter::{iter_next_back_cost, iter_next_cost, iter_next_deallocations};
use verus as verus_skip_verusfmt;
verus_skip_verusfmt! {

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for usize {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        *self < slice@.len()
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &T) -> bool {
        r == slice@[self as int]
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &T,
        final_output: &T,
    ) -> bool {
        &&& *immediate_output == old_slice@[*self as int]
        &&& final_slice@ == old_slice@.update(*self as int, *final_output)
    }
}

pub assume_specification<T>[ <usize as SliceIndex<[T]>>::get ](i: usize, slice: &[T]) -> Option<&T>  allocates 0 deallocates 0;

pub assume_specification<T>[ <usize as SliceIndex<[T]>>::index ](i: usize, slice: &[T]) -> &T  allocates 0
 deallocates 0;

pub assume_specification<T>[ <usize as SliceIndex<[T]>>::get_mut ](i: usize, slice: &mut [T]) -> Option<&mut T>  allocates 0 deallocates 0;

pub assume_specification<T>[ <usize as SliceIndex<[T]>>::index_mut ](i: usize, slice: &mut [T]) -> (output: &mut T)  allocates 0
 deallocates 0;

pub open spec fn generic_slice_in_bounds<R: RangeBoundsSpec<usize>, T>(
    range: &R,
    s: Seq<T>
) -> bool {
    slice_range_valid(range, s.len())
}

pub open spec fn generic_slice_index_postcondition<R: RangeBoundsSpec<usize>, T>(
    range: &R,
    slice: Seq<T>,
    r: Seq<T>,
) -> bool {
    r == slice[slice_range_start(range)..slice_range_end(range, slice.len())]
}

pub open spec fn generic_slice_index_mut_postcondition<R: RangeBoundsSpec<usize>, T>(
    range: &R,
    old_slice: Seq<T>,
    final_slice: Seq<T>,
    immediate_output: Seq<T>,
    final_output: Seq<T>,
) -> bool {
    &&& immediate_output == old_slice[slice_range_start(range)..slice_range_end(range, old_slice.len())]
    &&& final_slice.len() == old_slice.len()
    &&& final_slice[..slice_range_start(range)] == old_slice[..slice_range_start(range)]
    &&& final_slice[slice_range_start(range)..slice_range_end(range, old_slice.len())] == final_output
    &&& final_slice[slice_range_end(range, old_slice.len())..old_slice.len()] ==
        old_slice[slice_range_end(range, old_slice.len())..old_slice.len()]
    // The following conjunct can be derived from the above four, but
    // it's useful to include anyway.
    &&& final_slice == old_slice[..slice_range_start(range)] + final_output + old_slice[
           slice_range_end(range, old_slice.len())..old_slice.len()]
}

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for Range<usize> {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        generic_slice_in_bounds(self, slice@)
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        generic_slice_index_postcondition(self, slice@, r@)
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
    }
}

pub assume_specification<T>[ <Range<usize> as SliceIndex<[T]>>::get ](i: Range<usize>, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <Range<usize> as SliceIndex<[T]>>::index ](i: Range<usize>, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <Range<usize> as SliceIndex<[T]>>::get_mut ](i: Range<usize>, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <Range<usize> as SliceIndex<[T]>>::index_mut ](i: Range<usize>, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for RangeTo<usize> {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        generic_slice_in_bounds(self, slice@)
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        generic_slice_index_postcondition(self, slice@, r@)
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
    }
}

pub assume_specification<T>[ <RangeTo<usize> as SliceIndex<[T]>>::get ](i: RangeTo<usize>, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeTo<usize> as SliceIndex<[T]>>::index ](i: RangeTo<usize>, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <RangeTo<usize> as SliceIndex<[T]>>::get_mut ](i: RangeTo<usize>, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeTo<usize> as SliceIndex<[T]>>::index_mut ](i: RangeTo<usize>, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for RangeFrom<usize> {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        generic_slice_in_bounds(self, slice@)
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        generic_slice_index_postcondition(self, slice@, r@)
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
    }
}

pub assume_specification<T>[ <RangeFrom<usize> as SliceIndex<[T]>>::get ](i: RangeFrom<usize>, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeFrom<usize> as SliceIndex<[T]>>::index ](i: RangeFrom<usize>, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <RangeFrom<usize> as SliceIndex<[T]>>::get_mut ](i: RangeFrom<usize>, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeFrom<usize> as SliceIndex<[T]>>::index_mut ](i: RangeFrom<usize>, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for RangeToInclusive<usize> {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        generic_slice_in_bounds(self, slice@)
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        generic_slice_index_postcondition(self, slice@, r@)
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
    }
}

pub assume_specification<T>[ <RangeToInclusive<usize> as SliceIndex<[T]>>::get ](i: RangeToInclusive<usize>, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeToInclusive<usize> as SliceIndex<[T]>>::index ](i: RangeToInclusive<usize>, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <RangeToInclusive<usize> as SliceIndex<[T]>>::get_mut ](i: RangeToInclusive<usize>, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeToInclusive<usize> as SliceIndex<[T]>>::index_mut ](i: RangeToInclusive<usize>, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for RangeFull {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        generic_slice_in_bounds(self, slice@)
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        generic_slice_index_postcondition(self, slice@, r@)
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
    }
}

pub assume_specification<T>[ <RangeFull as SliceIndex<[T]>>::get ](i: RangeFull, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeFull as SliceIndex<[T]>>::index ](i: RangeFull, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <RangeFull as SliceIndex<[T]>>::get_mut ](i: RangeFull, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeFull as SliceIndex<[T]>>::index_mut ](i: RangeFull, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

// Indexing with an empty range doesn't verify, since std doesn't say whether it
// panics. `get` still verifies and returns `None` or an empty slice.
pub uninterp spec fn spec_range_inclusive_unspecified_slice_in_bounds<T>(
    range: &RangeInclusive<usize>,
    slice: &[T],
) -> bool;

impl<T> super::super::slice::SliceIndexSpecImpl<[T]> for RangeInclusive<usize> {
    open spec fn in_bounds(&self, slice: &[T]) -> bool {
        if spec_range_inclusive_is_empty(self) {
            spec_range_inclusive_unspecified_slice_in_bounds(self, slice)
        } else {
            generic_slice_in_bounds(self, slice@)
        }
    }

    open spec fn index_postcondition(&self, slice: &[T], r: &[T]) -> bool {
        if spec_range_inclusive_is_empty(self) {
            r@.len() == 0
        } else {
            generic_slice_index_postcondition(self, slice@, r@)
        }
    }

    open spec fn index_mut_postcondition(
        &self,
        old_slice: &[T],
        final_slice: &[T],
        immediate_output: &[T],
        final_output: &[T]
    ) -> bool {
        if spec_range_inclusive_is_empty(self) {
            &&& immediate_output@.len() == 0
            &&& final_slice@ == old_slice@
        } else {
            generic_slice_index_mut_postcondition(self, old_slice@, final_slice@, immediate_output@, final_output@)
        }
    }
}

pub assume_specification<T>[ <RangeInclusive<usize> as SliceIndex<[T]>>::get ](i: RangeInclusive<usize>, slice: &[T]) -> Option<&[T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeInclusive<usize> as SliceIndex<[T]>>::index ](i: RangeInclusive<usize>, slice: &[T]) -> (r: &[T])  allocates 0
 deallocates 0;

pub assume_specification<T>[ <RangeInclusive<usize> as SliceIndex<[T]>>::get_mut ](i: RangeInclusive<usize>, slice: &mut [T]) -> Option<&mut [T]>  allocates 0 deallocates 0;

pub assume_specification<T>[ <RangeInclusive<usize> as SliceIndex<[T]>>::index_mut ](i: RangeInclusive<usize>, slice: &mut [T]) -> (r: &mut [T])  allocates 0
 deallocates 0;

/// -V alloc-check: the sum of the `allocates` bounds of `a[i] != b[i]` for `i < n`. rustc 1.99.1
/// compares slices element by element with `!=` (`SlicePartialEq::equal_same_length`).
#[verifier::prophetic]
pub open spec fn seq_ne_allocates<T: PartialEq<U>, U>(a: Seq<T>, b: Seq<U>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        seq_ne_allocates(a, b, (n - 1) as nat) + call_allocations(
            <T as PartialEq<U>>::ne,
            (&a[n - 1], &b[n - 1]),
        )
    }
}

/// Comparing elements that each allocate nothing allocates nothing in total
pub broadcast proof fn lemma_seq_ne_allocates_zero<T: PartialEq<U>, U>(a: Seq<T>, b: Seq<U>, n: nat)
    ensures
        (forall|i: int|
            0 <= i < n ==> #[trigger] call_allocations(<T as PartialEq<U>>::ne, (&a[i], &b[i])) == 0)
            ==> #[trigger] seq_ne_allocates(a, b, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_seq_ne_allocates_zero(a, b, (n - 1) as nat);
    }
}

/// `[T] == [U]` (also `Vec`, arrays): lengths first, then `!=` per element
#[verifier::prophetic]
pub open spec fn seq_eq_allocates<T: PartialEq<U>, U>(a: Seq<T>, b: Seq<U>) -> int {
    if a.len() == b.len() {
        seq_ne_allocates(a, b, a.len())
    } else {
        0
    }
}

/// `value` against each element: rustc 1.99.1 `slice_contains` is `x.iter().any(|y| *y == *self)`
#[verifier::prophetic]
pub open spec fn seq_contains_allocates<T: PartialEq<T>>(s: Seq<T>, value: &T, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        seq_contains_allocates(s, value, (n - 1) as nat) + call_allocations(
            <T as PartialEq<T>>::eq,
            (&s[n - 1], value),
        )
    }
}

pub broadcast proof fn lemma_seq_contains_allocates_zero<T: PartialEq<T>>(s: Seq<T>, value: &T, n: nat)
    ensures
        (forall|i: int|
            0 <= i < n ==> #[trigger] call_allocations(<T as PartialEq<T>>::eq, (&s[i], value)) == 0)
            ==> #[trigger] seq_contains_allocates(s, value, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_seq_contains_allocates_zero(s, value, (n - 1) as nat);
    }
}

/// -V alloc-check: the sum of the `deallocates` bounds of `a[i] != b[i]` for `i < n`
#[verifier::prophetic]
pub open spec fn seq_ne_deallocations<T: PartialEq<U>, U>(a: Seq<T>, b: Seq<U>, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        seq_ne_deallocations(a, b, (n - 1) as nat) + call_deallocations(
            <T as PartialEq<U>>::ne,
            (&a[n - 1], &b[n - 1]),
        )
    }
}

pub broadcast proof fn lemma_seq_ne_deallocations_zero<T: PartialEq<U>, U>(
    a: Seq<T>,
    b: Seq<U>,
    n: nat,
)
    ensures
        (forall|i: int|
            0 <= i < n ==> #[trigger] call_deallocations(<T as PartialEq<U>>::ne, (&a[i], &b[i]))
                == 0) ==> #[trigger] seq_ne_deallocations(a, b, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_seq_ne_deallocations_zero(a, b, (n - 1) as nat);
    }
}

#[verifier::prophetic]
pub open spec fn seq_eq_deallocations<T: PartialEq<U>, U>(a: Seq<T>, b: Seq<U>) -> int {
    if a.len() == b.len() {
        seq_ne_deallocations(a, b, a.len())
    } else {
        0
    }
}

#[verifier::prophetic]
pub open spec fn seq_contains_deallocations<T: PartialEq<T>>(s: Seq<T>, value: &T, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        seq_contains_deallocations(s, value, (n - 1) as nat) + call_deallocations(
            <T as PartialEq<T>>::eq,
            (&s[n - 1], value),
        )
    }
}

pub broadcast proof fn lemma_seq_contains_deallocations_zero<T: PartialEq<T>>(
    s: Seq<T>,
    value: &T,
    n: nat,
)
    ensures
        (forall|i: int|
            0 <= i < n ==> #[trigger] call_deallocations(<T as PartialEq<T>>::eq, (&s[i], value))
                == 0) ==> #[trigger] seq_contains_deallocations(s, value, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_seq_contains_deallocations_zero(s, value, (n - 1) as nat);
    }
}

pub broadcast group group_std_slice_alloc_axioms {
    axiom_next_cost_chunks,
    axiom_next_deallocations_chunks,
    axiom_aux_alloc_free_chunks,
    axiom_next_cost_slice_iter_mut,
    axiom_next_deallocations_slice_iter_mut,
    axiom_aux_alloc_free_slice_iter_mut,
    axiom_next_back_cost_slice_iter_mut,
    axiom_next_cost_slice_iter,
    axiom_next_deallocations_slice_iter,
    axiom_aux_alloc_free_slice_iter,
    axiom_next_back_cost_slice_iter,
    lemma_seq_ne_allocates_zero,
    lemma_seq_contains_allocates_zero,
    lemma_seq_ne_deallocations_zero,
    lemma_seq_contains_deallocations_zero,
}

// starts_with
// Rust compares `needle == &slice[..needle.len()]`
pub open spec fn spec_slice_starts_with<T: PartialEq>(slice: &[T], needle: &[T]) -> bool {
    &&& needle@.len() <= slice@.len()
    &&& forall|i: int| #![auto]
        0 <= i < needle@.len() ==>
            <T as super::cmp::PartialEqSpec<T>>::eq_spec(
                &needle@[i],
                &slice@[i],
            )
}

#[verifier::when_used_as_spec(spec_slice_starts_with)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T: PartialEq>[ <[T]>::starts_with ](
    slice: &[T],
    needle: &[T],
) -> (result: bool)
    ensures
        needle@.len() > slice@.len() ==> !result,
        <T as super::cmp::PartialEqSpec<T>>::obeys_eq_spec() ==> (result == spec_slice_starts_with(
            slice,
            needle,
        )),
    allocates
        if needle@.len() <= slice@.len() {
            seq_ne_allocates(needle@, slice@.subrange(0, needle@.len() as int), needle@.len())
        } else {
            0
        },
    deallocates
        deallocates_when(
            if needle@.len() <= slice@.len() {
            seq_ne_deallocations(needle@, slice@.subrange(0, needle@.len() as int), needle@.len())
        } else {
            0
        },
            !super::super::alloc_check::partial_eq_is_fip::<T, T>(),
        )
;

// ends_with
// Rust compares `needle == &slice[slice.len() - needle.len()..]`.
pub open spec fn spec_slice_ends_with<T: PartialEq>(slice: &[T], needle: &[T]) -> bool {
    &&& needle@.len() <= slice@.len()
    &&& forall|i: int| #![auto]
        0 <= i < needle@.len() ==>
            <T as super::cmp::PartialEqSpec<T>>::eq_spec(
                &needle@[i],
                &slice@[slice@.len() - needle@.len() + i],
            )
}

#[verifier::when_used_as_spec(spec_slice_ends_with)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T: PartialEq>[ <[T]>::ends_with ](
    slice: &[T],
    needle: &[T],
) -> (result: bool)
    ensures
        needle@.len() > slice@.len() ==> !result,
        <T as super::cmp::PartialEqSpec<T>>::obeys_eq_spec() ==> (result == spec_slice_ends_with(
            slice,
            needle,
        )),
    allocates
        if needle@.len() <= slice@.len() {
            seq_ne_allocates(
                needle@,
                slice@.subrange(slice@.len() - needle@.len(), slice@.len() as int),
                needle@.len(),
            )
        } else {
            0
        },
    deallocates
        deallocates_when(
            if needle@.len() <= slice@.len() {
            seq_ne_deallocations(
                needle@,
                slice@.subrange(slice@.len() - needle@.len(), slice@.len() as int),
                needle@.len(),
            )
        } else {
            0
        },
            !super::super::alloc_check::partial_eq_is_fip::<T, T>(),
        )
;

impl<T, I: SliceIndex<[T]>> super::core::IndexSpecImpl<I> for [T] {
    open spec fn index_req(&self, index: &I) -> bool {
        index.in_bounds(self)
    }
}

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I>[ <[T]>::get::<I> ](slice: &[T], i: I) -> (b: Option<
    &<I as SliceIndex<[T]>>::Output,
>) where I: SliceIndex<[T]>
    ensures
        call_ensures(<I as SliceIndex<[T]>>::get, (i, slice), b),  allocates
            0int,
        deallocates
            0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I>[ <[T]>::get_mut::<I> ](slice: &mut [T], i: I) -> (b: Option<
    &mut <I as SliceIndex<[T]>>::Output,
>) where I: SliceIndex<[T]>
    ensures
        call_ensures(<I as SliceIndex<[T]>>::get_mut, (i, slice), b),  allocates
            0int,
        deallocates
            0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I: SliceIndex<[T]>>[ <[T] as Index<I>>::index ](
    slice: &[T],
    index: I,
) -> (output: &<I as SliceIndex<[T]>>::Output)
    ensures
        call_ensures(<I as SliceIndex<[T]>>::index, (index, slice), output),  allocates
            0int,
        deallocates
            0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I: SliceIndex<[T]>>[ <[T] as IndexMut<I>>::index_mut ](
    slice: &mut [T],
    index: I,
) -> (output: &mut <I as SliceIndex<[T]>>::Output)
    ensures
        call_ensures(<I as SliceIndex<[T]>>::index_mut, (index, slice), output),  allocates
            0int,
        deallocates
            0
;

// `get_unchecked(i)`/`get_unchecked_mut(i)` share the contract of `index`/`index_mut`, with
// the in-bounds check as a safety precondition (UB if violated) rather than a panic.
#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I>[ <[T]>::get_unchecked::<I> ](
    slice: &[T],
    index: I,
) -> (output: &<I as SliceIndex<[T]>>::Output) where I: SliceIndex<[T]>
    requires
        index.in_bounds(slice),
    ensures
        index.index_postcondition(slice, output),  allocates
            0int,
        deallocates
            0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I>[ <[T]>::get_unchecked_mut::<I> ](
    slice: &mut [T],
    index: I,
) -> (output: &mut <I as SliceIndex<[T]>>::Output) where I: SliceIndex<[T]>
    requires
        index.in_bounds(&*old(slice)),
    ensures
        index.index_mut_postcondition(&*old(slice), &*final(slice), output, &*final(output)),  allocates
            0int,
        deallocates
            0
;

impl<T, I, const N: usize> super::core::IndexSpecImpl<I> for [T; N]
where
    [T]: Index<I>,
{
    open spec fn index_req(&self, index: &I) -> bool {
        <[T] as IndexSpec<I>>::index_req(self, index)
    }
}

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I, const N: usize>[ <[T; N]>::index ](array: &[T; N], index: I) -> (output: &<[T; N] as Index<I>>::Output)
    where
        [T]: Index<I>,
    ensures
        call_ensures(<[T]>::index, (array, index), output),  allocates
            0int,
        deallocates
            0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T, I, const N: usize>[ <[T; N]>::index_mut ](array: &mut [T; N], index: I) -> (output: &mut <[T; N] as Index<I>>::Output)
    where
        [T]: IndexMut<I>,
    ensures
        exists|slice: &mut [T]| {
            &&& #[trigger] slice@ == old(array)@
            &&& final(slice)@ == final(array)@
            &&& call_ensures(<[T]>::index_mut, (slice, index), output)
        },  allocates
            0int,
        deallocates
            0
;

pub assume_specification[ core::hint::unreachable_unchecked ]() -> !
    requires
        false,  allocates 0
 deallocates 0;

// slice == slice
pub assume_specification<T: PartialEq<U>, U>[ <[T] as PartialEq<[U]>>::eq ](
    left: &[T],
    right: &[U],
) -> bool
    allocates seq_eq_allocates(left@, right@)
 deallocates deallocates_when(seq_eq_deallocations(left@, right@), !super::super::alloc_check::partial_eq_is_fip::<T, U>());

impl<T, U> super::cmp::PartialEqSpecImpl<[U]> for [T] where T: PartialEq<U> + super::cmp::PartialEqSpec<U> {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &[U]) -> bool {
        &&& self@.len() == other@.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self@.len() ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(&self@[i], &other@[i])
    }
}

// contains
pub open spec fn spec_slice_contains<T: PartialEq<T>>(slice: &[T], value: &T) -> bool {
    exists |i: int| #![auto] 0 <= i < slice@.len()
        && <T as super::cmp::PartialEqSpec<T>>::eq_spec(&slice[i], value)
}

#[verifier::when_used_as_spec(spec_slice_contains)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T>[ <[T]>::contains ] (slice: &[T], value: &T) -> (result: bool)
    where
        T: PartialEq<T>,
        ensures
            <T as super::cmp::PartialEqSpec<T>>::obeys_eq_spec() ==> result == spec_slice_contains(slice, value),
        allocates
            seq_contains_allocates(slice@, value, slice@.len()),
        deallocates
            deallocates_when(
                seq_contains_deallocations(slice@, value, slice@.len()),
                !super::super::alloc_check::partial_eq_is_fip::<T, T>(),
            )
;

// sort_unstable and binary_search (-V alloc-check: they compare their elements with `Ord`'s
// methods, and do nothing else that allocates or deallocates; how many comparisons they make is
// not specified, so their bounds are uninterpreted unless the comparisons allocate nothing)
/// What `<[T]>::sort_unstable` on `s` allocates (0 for `T: FbipOrd`)
pub uninterp spec fn slice_sort_unstable_allocates<T>(s: Seq<T>) -> int;

pub uninterp spec fn slice_sort_unstable_deallocations<T>(s: Seq<T>) -> nat;

/// What `<[T]>::binary_search` on `s` for `x` allocates (0 for `T: FbipOrd`)
pub uninterp spec fn slice_binary_search_allocates<T>(s: Seq<T>, x: &T) -> int;

pub uninterp spec fn slice_binary_search_deallocations<T>(s: Seq<T>, x: &T) -> nat;

/// `s` is sorted by `T`'s `cmp_spec` (each element is not `Greater` than any later one)
pub open spec fn spec_sorted_by_cmp<T: Ord>(s: Seq<T>) -> bool {
    super::super::relations::sorted_by(
        s,
        |a: T, b: T| <T as super::cmp::OrdSpec>::cmp_spec(&a, &b) != core::cmp::Ordering::Greater,
    )
}

// The elements end up permuted (it sorts in place, by `T::lt`), so none is dropped on a normal
// return. They are sorted when `T`'s comparisons are a total order (`laws_cmp::obeys_cmp`); for
// other `Ord`s, std leaves the order unspecified and may panic.
#[verifier::alloc_check_skip_drops]
// (merged with upstream's specification: `requires obeys_cmp` and its `sorted_by_le` ensures)
pub assume_specification<T: Ord>[ <[T]>::sort_unstable ](slice: &mut [T])
    requires
        // std may panic if `Ord` is not a total order (Rust >= 1.81)
        super::super::laws_cmp::obeys_cmp::<T>(),
    ensures
        final(slice)@.len() == old(slice)@.len(),
        final(slice)@.to_multiset() == old(slice)@.to_multiset(),
        super::super::laws_cmp::obeys_cmp::<T>() ==> spec_sorted_by_cmp(final(slice)@),
        <T as OrdSpec>::obeys_cmp_spec() ==> sorted_by_le(
            final(slice)@,
            |a: T, b: T| cmp_le(a, b),
        ),
    allocates
        if super::super::alloc_check::ord_is_fbip::<T>() {
                0
            } else {
                slice_sort_unstable_allocates(old(slice)@)
            },
    deallocates
        deallocates_when(
            if super::super::alloc_check::ord_is_fbip::<T>() {
                0
            } else {
                slice_sort_unstable_deallocations(old(slice)@)
            },
            !super::super::alloc_check::ord_is_fip::<T>(),
        ),
;

// `binary_search(x)` is `binary_search_by(|p| p.cmp(x))`. On a slice sorted by a total order:
// `Ok(i)` for some `i` with `slice[i] == x` (which one, if several, is unspecified), and
// otherwise `Err(i)` for the point where `x` could be inserted keeping the order.
#[verifier::alloc_check_skip_drops]
pub assume_specification<T: Ord>[ <[T]>::binary_search ](slice: &[T], x: &T) -> (r: Result<
    usize,
    usize,
>)
    ensures
        match r {
            Ok(i) => i < slice@.len() && (<T as super::cmp::OrdSpec>::obeys_cmp_spec()
                ==> <T as super::cmp::OrdSpec>::cmp_spec(&slice@[i as int], x)
                == core::cmp::Ordering::Equal),
            Err(i) => i <= slice@.len(),
        },
        super::super::laws_cmp::obeys_cmp::<T>() && spec_sorted_by_cmp(slice@) ==> match r {
            Ok(i) => true,
            Err(i) => {
                &&& forall|j: int|
                    0 <= j < i ==> #[trigger] <T as super::cmp::OrdSpec>::cmp_spec(&slice@[j], x)
                        == core::cmp::Ordering::Less
                &&& forall|j: int|
                    i <= j < slice@.len() ==> #[trigger] <T as super::cmp::OrdSpec>::cmp_spec(
                        &slice@[j],
                        x,
                    ) == core::cmp::Ordering::Greater
            },
        },
    allocates
        if super::super::alloc_check::ord_is_fbip::<T>() {
                0
            } else {
                slice_binary_search_allocates(slice@, x)
            },
    deallocates
        deallocates_when(
            if super::super::alloc_check::ord_is_fbip::<T>() {
                0
            } else {
                slice_binary_search_deallocations(slice@, x)
            },
            !super::super::alloc_check::ord_is_fip::<T>(),
        ),
;

// reverse
pub assume_specification<T>[ <[T]>::reverse ](slice: &mut [T])
    ensures
        final(slice)@ == old(slice)@.reverse(),  allocates 0
 deallocates 0;

// swap
#[verifier::alloc_check_skip_drops]
pub assume_specification<T>[ <[T]>::swap ](slice: &mut [T], a: usize, b: usize)
    requires
        a < old(slice)@.len(),
        b < old(slice)@.len(),
    ensures
        final(slice)@ == old(slice)@.update(a as int, old(slice)@[b as int]).update(b as int, old(slice)@[a as int]),
    no_unwind  allocates
        0int,
    deallocates
        0
;

// rotate_left
pub assume_specification<T>[ <[T]>::rotate_left ](slice: &mut [T], mid: usize)
    requires
        mid <= old(slice)@.len(),
    ensures
        final(slice)@ == old(slice)@[mid as int..] + old(slice)@[..mid as int],
    no_unwind
;

// rotate_right
pub assume_specification<T>[ <[T]>::rotate_right ](slice: &mut [T], k: usize)
    requires
        k <= old(slice)@.len(),
    ensures
        final(slice)@ == old(slice)@[old(slice)@.len() - k..] + old(slice)@[..old(slice)@.len() - k],
    no_unwind
;

// The `iter` method of a `<T>` returns an iterator of type `Iter<'_, T>`,
// so we specify that type here.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExIter<'a, T: 'a>(Iter<'a, T>);

// To allow reasoning about the "contents" of the slice iterator, without using
// a prophecy, we need a function that gives us the underlying sequence of the original slice.
pub uninterp spec fn into_iter_elts<'a, T: 'a>(i: Iter<'a, T>) -> Seq<T>;

pub broadcast axiom fn axiom_next_cost_slice_iter<'a, T: 'a>(i: &Iter<'a, T>)
    ensures
        #[trigger] iter_next_cost(i) == 0,
;

/// -V alloc-check: its `next` frees nothing
pub broadcast axiom fn axiom_next_deallocations_slice_iter<'a, T: 'a>(i: &Iter<'a, T>)
    ensures
        #[trigger] iter_next_deallocations(i) == 0,
;

/// std's other `Iterator` methods for this type (`nth`, `find`, `try_fold`, ...) allocate nothing
pub broadcast axiom fn axiom_aux_alloc_free_slice_iter<'a, T: 'a>()
    ensures
        #[trigger] super::iter::iter_aux_alloc_free::<Iter<'a, T>>(),
;

pub broadcast axiom fn axiom_next_back_cost_slice_iter<'a, T: 'a>(i: &Iter<'a, T>)
    ensures
        #[trigger] iter_next_back_cost(i) == 0,
;

impl <'a, T: 'a> super::iter::IteratorSpecImpl for Iter<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    uninterp spec fn remaining(&self) -> Seq<Self::Item>;
    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(IteratorSpec::remaining(self).len(), |i: int| true)
    }
    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < into_iter_elts(*self).len() {
            Some(&into_iter_elts(*self)[index])
        } else {
            None
        }
    }
}

pub assume_specification<'a, T>[ <[T]>::iter ](s: &'a [T]) -> (iter: Iter<'a, T>)
    ensures
        IteratorSpec::remaining(&iter) == s@.as_ref(),
        // Stated via `len()` so callers learn that the length fits in a `usize`
        // (needed, e.g., by `enumerate` and `position`)
        IteratorSpec::remaining(&iter).len() == s.len(),
        into_iter_elts(iter) == IteratorSpec::remaining(&iter).unref(),
        IteratorSpec::decrease(&iter) is Some,  allocates 0
 deallocates 0;

pub assume_specification<'a, T> [<&'a [T] as core::iter::IntoIterator>::into_iter] (s: &'a [T]) ->
    (iter: Iter<'a, T>)
    ensures
        IteratorSpec::remaining(&iter) == s@.as_ref(),
        IteratorSpec::remaining(&iter).len() == s.len(),
        into_iter_elts(iter) == IteratorSpec::remaining(&iter).unref(),
        IteratorSpec::decrease(&iter) is Some,  allocates 0
 deallocates 0;

/***********************************************************************************************
 * Definitions for `slice::IterMut` (the iterator behind `<[T]>::iter_mut` and `Vec::iter_mut`)
 ***********************************************************************************************/
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExIterMut<'a, T: 'a>(IterMut<'a, T>);

// See exampes/iterators/slice_iter_mut.rs for a verified implementation of this interface.
// Any changes here should first be verified over there.
pub broadcast axiom fn axiom_next_cost_slice_iter_mut<'a, T: 'a>(i: &IterMut<'a, T>)
    ensures
        #[trigger] iter_next_cost(i) == 0,
;

/// -V alloc-check: its `next` frees nothing
pub broadcast axiom fn axiom_next_deallocations_slice_iter_mut<'a, T: 'a>(i: &IterMut<'a, T>)
    ensures
        #[trigger] iter_next_deallocations(i) == 0,
;

/// std's other `Iterator` methods for this type (`nth`, `find`, `try_fold`, ...) allocate nothing
pub broadcast axiom fn axiom_aux_alloc_free_slice_iter_mut<'a, T: 'a>()
    ensures
        #[trigger] super::iter::iter_aux_alloc_free::<IterMut<'a, T>>(),
;

pub broadcast axiom fn axiom_next_back_cost_slice_iter_mut<'a, T: 'a>(i: &IterMut<'a, T>)
    ensures
        #[trigger] iter_next_back_cost(i) == 0,
;

impl<'a, T: 'a> super::iter::IteratorSpecImpl for IterMut<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(IteratorSpec::remaining(self).len(), |i: int| true)
    }

    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

// Also covers `vec.iter_mut(), which reaches this slice fn through `Vec`'s `DerefMut`
pub assume_specification<'a, T>[ <[T]>::iter_mut ](slice: &'a mut [T]) -> (iter: IterMut<'a, T>)
    ensures
        IteratorSpec::remaining(&iter).len() == old(slice)@.len() == final(slice)@.len(),
        IteratorSpec::remaining(&iter).len() == old(slice).len(),
        // Each yielded reference initially points at the corresponding element...
        forall|i: int| #![trigger IteratorSpec::remaining(&iter)[i]]
            0 <= i < old(slice)@.len() ==> *(IteratorSpec::remaining(&iter)[i]) == old(slice)@[i],
        // ...and its eventual value flows back to the corresponding element.
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            #![trigger final(slice)@[i]]
            0 <= i < old(slice)@.len() ==> *final(IteratorSpec::remaining(&iter)[i]) == final(slice)@[i],
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter).all(|p: bool| p),
        IteratorSpec::decrease(&iter) is Some,  allocates 0
 deallocates 0;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::first ](slice: &[T]) -> (res: Option<&T>)
    ensures
        slice.len() == 0 ==> res.is_none(),
        slice.len() != 0 ==> res.is_some() && res.unwrap() == slice[0]
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::last ](slice: &[T]) -> (res: Option<&T>)
    ensures
        slice.len() == 0 ==> res.is_none(),
        slice.len() != 0 ==> res.is_some() && res.unwrap() == slice@.last()
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[doc(hidden)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::first_mut ](slice: &mut [T]) -> (res: Option<&mut T>)
    ensures
        old(slice).len() == 0 ==> res.is_none() && final(slice)@ == seq![],
        old(slice).len() != 0 ==> res.is_some() && *res.unwrap() == old(slice)[0]
            && final(slice)@ == old(slice)@.update(0, *final(res.unwrap()))
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[doc(hidden)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::last_mut ](slice: &mut [T]) -> (res: Option<&mut T>)
    ensures
        old(slice).len() == 0 ==> res.is_none() && final(slice)@ == seq![],
        old(slice).len() != 0 ==> res.is_some() && *res.unwrap() == old(slice)@.last()
            && final(slice)@ == old(slice)@.update(old(slice).len() - 1, *final(res.unwrap()))
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at ](slice: &[T], mid: usize) -> (ret: (&[T], &[T]))
    requires
        0 <= mid <= slice.len(),
    ensures
        ret.0@ == slice@[..mid],
        ret.1@ == slice@[mid..],
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[doc(hidden)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at_mut ](slice: &mut [T], mid: usize) -> (ret: (&mut [T], &mut [T]))
    requires
        0 <= mid <= slice.len(),
    ensures
        ret.0@ == old(slice)@[..mid],
        ret.1@ == old(slice)@[mid..],
        final(ret.0)@.len() == ret.0@.len(),
        final(ret.1)@.len() == ret.1@.len(),
        final(slice)@ == final(ret.0)@ + final(ret.1)@,
    no_unwind  allocates
        0int,
    deallocates
        0
;

// The non-panicking (`Option`-returning) form of `split_at`: `Some((a, b))` split at `mid`
// when `mid <= len`, else `None`.
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at_checked ](slice: &[T], mid: usize) -> (ret: Option<(&[T], &[T])>)
    ensures
        mid <= slice.len() ==> (ret matches Some((a, b))
            && a@ == slice@[..mid]
            && b@ == slice@[mid..]),
        mid > slice.len() ==> ret is None,
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at_unchecked ](slice: &[T], mid: usize) -> (ret: (&[T], &[T]))
    requires
        0 <= mid <= slice.len(),
    ensures
        ret.0@ == slice@[..mid],
        ret.1@ == slice@[mid..],
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[doc(hidden)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at_mut_unchecked ](slice: &mut [T], mid: usize) -> (ret: (&mut [T], &mut [T]))
    requires
        0 <= mid <= slice.len(),
    ensures
        ret.0@ == old(slice)@[..mid],
        ret.1@ == old(slice)@[mid..],
        final(ret.0)@.len() == ret.0@.len(),
        final(ret.1)@.len() == ret.1@.len(),
        final(slice)@ == final(ret.0)@ + final(ret.1)@,
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_first ](slice: &[T]) -> (ret: Option<(&T, &[T])>)
    ensures
        slice.len() == 0 ==> ret.is_none(),
        slice.len() > 0 ==> (ret matches Some((a, b)) && a == slice[0] && b@ == slice@[1..])
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_first_mut ](slice: &mut [T]) -> (ret: Option<(&mut T, &mut [T])>)
    ensures
        old(slice).len() == 0 ==> ret.is_none() && final(slice)@ == seq![],
        old(slice).len() > 0 ==> (ret matches Some((a, b))
            && *a == old(slice)[0]
            && b@ == old(slice)@[1..]
            && b@.len() == final(b)@.len()
            && final(slice)@ == seq![*final(a)] + final(b)@
        )
    no_unwind  allocates
        0int,
    deallocates
        0
;

// The non-panicking form of `split_at_mut` (std 1.100: `split_at_mut_unchecked` when
// `mid <= len`, else `None`).
#[doc(hidden)]
#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_at_mut_checked ](slice: &mut [T], mid: usize) -> (ret: Option<(&mut [T], &mut [T])>)
    ensures
        mid <= old(slice).len() ==> (ret matches Some((a, b))
            && a@ == old(slice)@[..mid as int]
            && b@ == old(slice)@[mid as int..]
            && final(a)@.len() == a@.len()
            && final(b)@.len() == b@.len()
            && final(slice)@ == final(a)@ + final(b)@),
        mid > old(slice).len() ==> ret is None && final(slice)@ == old(slice)@,
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_last ](slice: &[T]) -> (ret: Option<(&T, &[T])>)
    ensures
        slice.len() == 0 ==> ret.is_none(),
        slice.len() > 0 ==> (ret matches Some((a, b)) && a == slice@.last() && b@ == slice@.drop_last())
    no_unwind  allocates
        0int,
    deallocates
        0
;

#[verifier::alloc_check_skip_drops]
pub assume_specification<T> [ <[T]>::split_last_mut ](slice: &mut [T]) -> (ret: Option<(&mut T, &mut [T])>)
    ensures
        old(slice).len() == 0 ==> ret.is_none() && final(slice)@ == seq![],
        old(slice).len() > 0 ==> (ret matches Some((a, b))
            && *a == old(slice)@.last()
            && b@ == old(slice)@.drop_last()
            && b@.len() == final(b)@.len()
            && final(slice)@ == final(b)@ + seq![*final(a)]
        )
    no_unwind  allocates
        0int,
    deallocates
        0
;

/// Copy the contents of `src` into `dst`, which must have the same length.
pub assume_specification<T: Copy>[ <[T]>::copy_from_slice ](dst: &mut [T], src: &[T])
    requires
        old(dst)@.len() == src@.len(),
    ensures
        final(dst)@ == src@,  allocates 0
 deallocates 0;

/// The sequence resulting from copying `old_slice[src_start..src_end]` to start
/// at index `dest`, leaving all other positions unchanged. Reads are taken from
/// `old_slice`, so overlapping source and destination ranges are handled like
/// std's `<[T]>::copy_within` (which uses `ptr::copy`).
pub open spec fn copy_within_result<T>(
    old_slice: Seq<T>,
    src_start: int,
    src_end: int,
    dest: int,
) -> Seq<T> {
    let count = src_end - src_start;
    Seq::new(
        old_slice.len(),
        |i: int|
            if dest <= i && i < dest + count {
                old_slice[src_start + (i - dest)]
            } else {
                old_slice[i]
            },
    )
}

/// Copy the elements in range `src` within the slice to start at index `dest`.
pub assume_specification<T: Copy, R: core::ops::RangeBounds<usize>>[ <[T]>::copy_within::<R> ](
    slice: &mut [T],
    src: R,
    dest: usize,
)
    requires
        slice_range_valid(&src, old(slice)@.len()),
        (dest as int) + (slice_range_end(&src, old(slice)@.len()) - slice_range_start(&src))
            <= old(slice)@.len(),
    ensures
        final(slice)@ == copy_within_result(
            old(slice)@,
            slice_range_start(&src),
            slice_range_end(&src, old(slice)@.len()),
            dest as int,
        ),  allocates 0
 deallocates super::super::alloc_check::drop_deallocations(src) + call_deallocations(<R as core::ops::RangeBounds<usize>>::start_bound, (&src,)) + call_deallocations(<R as core::ops::RangeBounds<usize>>::end_bound, (&src,));

// The `chunks` method of a `[T]` returns an iterator of type `Chunks<'_, T>`,
// so we specify that type here.
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExChunks<'a, T: 'a>(Chunks<'a, T>);

// To allow reasoning about the "chunks" of the slice iterator, without using
// a prophecy, we need a function that gives us the the sequence of chunk slices
// remaining in the iterator.
pub uninterp spec fn after_chunks_elts<'a, T: 'a>(i: Chunks<'a, T>) -> Seq<&'a [T]>;

pub broadcast axiom fn axiom_next_cost_chunks<'a, T: 'a>(i: &Chunks<'a, T>)
    ensures
        #[trigger] iter_next_cost(i) == 0,
;

/// -V alloc-check: its `next` frees nothing
pub broadcast axiom fn axiom_next_deallocations_chunks<'a, T: 'a>(i: &Chunks<'a, T>)
    ensures
        #[trigger] iter_next_deallocations(i) == 0,
;

/// std's other `Iterator` methods for this type (`nth`, `find`, `try_fold`, ...) allocate nothing
pub broadcast axiom fn axiom_aux_alloc_free_chunks<'a, T: 'a>()
    ensures
        #[trigger] super::iter::iter_aux_alloc_free::<Chunks<'a, T>>(),
;

impl<'a, T: 'a> super::iter::IteratorSpecImpl for Chunks<'a, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(IteratorSpec::remaining(self).len(), |i: int| true)
    }

    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < after_chunks_elts(*self).len() {
            Some(after_chunks_elts(*self)[index])
        } else {
            None
        }
    }
}

pub assume_specification<'a, T>[ <[T]>::chunks ](s: &'a [T], chunk_size: usize) -> (iter: Chunks<
    'a,
    T,
>)
    requires
        chunk_size > 0,
    ensures
        IteratorSpec::remaining(&iter) == after_chunks_elts(iter),
        IteratorSpec::remaining(&iter).len() == (s@.len() + chunk_size as int - 1) / (
        chunk_size as int),
        // Each chunk is non-empty, so there are at most `s.len()` of them.
        // This lets callers learn that the length fits in a `usize`
        // (needed, e.g., by `enumerate` and `position`)
        IteratorSpec::remaining(&iter).len() <= s.len(),
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            0 <= i < IteratorSpec::remaining(&iter).len() ==> {
                let start = i * chunk_size as int;
                let end = if start + chunk_size as int <= s@.len() {
                    start + chunk_size as int
                } else {
                    s@.len() as int
                };

                IteratorSpec::remaining(&iter)[i]@ == s@.subrange(start, end)
            },
        IteratorSpec::decrease(&iter) is Some,  allocates 0
 deallocates 0;


// ------------------------------------------------------------------ sorting
//
// Since Rust 1.81, std's sorts may panic if the order is not total ("user-provided comparison
// function does not correctly implement a total order"), so each sort requires one.

/// `a` is not after `b` in `Ord`'s order
pub open spec fn cmp_le<T: Ord>(a: T, b: T) -> bool {
    OrdSpec::cmp_spec(&a, &b) != Ordering::Greater
}

/// `s` is sorted by `le` (as `relations::sorted_by`, with triggers on the elements, so that a
/// fact about `s[i]` and `s[j]` is enough to learn their order)
pub open spec fn sorted_by_le<T>(s: Seq<T>, le: spec_fn(T, T) -> bool) -> bool {
    &&& forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> le(s[i], s[j])
    &&& super::super::relations::sorted_by(s, le)
}

/// `a` is not after `b` in `compare`'s order (for an element pair `compare` was called on)
#[verifier::prophetic]
pub open spec fn compare_le<T, F: FnMut(&T, &T) -> Ordering>(compare: F, a: T, b: T) -> bool {
    forall|o: Ordering| #[trigger] call_ensures(compare, (&a, &b), o) ==> o != Ordering::Greater
}

/// `a`'s key is not after `b`'s in `K`'s order
#[verifier::prophetic]
pub open spec fn key_le<T, K: Ord, F: FnMut(&T) -> K>(f: F, a: T, b: T) -> bool {
    forall|ka: K, kb: K|
        #[trigger] call_ensures(f, (&a,), ka) && #[trigger] call_ensures(f, (&b,), kb)
            ==> OrdSpec::cmp_spec(&ka, &kb) != Ordering::Greater
}

/// `compare` is a total order on the elements of `s` (antisymmetric, transitive, and
/// deterministic), which std's sorts require: since Rust 1.81 they may panic otherwise
/// ("user-provided comparison function does not correctly implement a total order").
#[verifier::prophetic]
pub open spec fn cmp_fn_total_on<T, F: FnMut(&T, &T) -> Ordering>(compare: F, s: Seq<T>) -> bool {
    &&& forall |i: int, j: int, o1: Ordering, o2: Ordering|
        #![trigger call_ensures(compare, (&s[i], &s[j]), o1), call_ensures(compare, (&s[j], &s[i]), o2)]
        0 <= i < s.len() && 0 <= j < s.len()
            && call_ensures(compare, (&s[i], &s[j]), o1) && call_ensures(compare, (&s[j], &s[i]), o2)
            ==> o2 == match o1 { Ordering::Less => Ordering::Greater, Ordering::Equal => Ordering::Equal, Ordering::Greater => Ordering::Less }
    &&& forall |i: int, j: int, o1: Ordering, o2: Ordering|
        #![trigger call_ensures(compare, (&s[i], &s[j]), o1), call_ensures(compare, (&s[i], &s[j]), o2)]
        0 <= i < s.len() && 0 <= j < s.len()
            && call_ensures(compare, (&s[i], &s[j]), o1) && call_ensures(compare, (&s[i], &s[j]), o2)
            ==> o1 == o2
    &&& forall |i: int, j: int, k: int, o1: Ordering, o2: Ordering, o3: Ordering|
        #![trigger call_ensures(compare, (&s[i], &s[j]), o1), call_ensures(compare, (&s[j], &s[k]), o2), call_ensures(compare, (&s[i], &s[k]), o3)]
        0 <= i < s.len() && 0 <= j < s.len() && 0 <= k < s.len()
            && call_ensures(compare, (&s[i], &s[j]), o1) && call_ensures(compare, (&s[j], &s[k]), o2)
            && call_ensures(compare, (&s[i], &s[k]), o3)
            && o1 != Ordering::Greater && o2 != Ordering::Greater
            ==> o3 != Ordering::Greater && (o1 == Ordering::Less || o2 == Ordering::Less ==> o3 == Ordering::Less)
}

/// `f` returns the same key for the same element (std's `sort_by_key` calls it more than once)
#[verifier::prophetic]
pub open spec fn key_fn_deterministic_on<T, K, F: FnMut(&T) -> K>(f: F, s: Seq<T>) -> bool {
    forall |i: int, k1: K, k2: K| #![trigger call_ensures(f, (&s[i],), k1), call_ensures(f, (&s[i],), k2)]
        0 <= i < s.len() && call_ensures(f, (&s[i],), k1) && call_ensures(f, (&s[i],), k2) ==> k1 == k2
}

#[cfg(feature = "alloc")]
pub assume_specification<T: Ord>[ <[T]>::sort ](s: &mut [T])
    requires
        // std may panic if `Ord` is not a total order (Rust >= 1.81)
        super::super::laws_cmp::obeys_cmp::<T>(),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        <T as OrdSpec>::obeys_cmp_spec() ==> sorted_by_le(final(s)@, |a: T, b: T| cmp_le(a, b)),
;

/// The comparator may be called on any two elements.
#[cfg(feature = "alloc")]
pub assume_specification<T, F: FnMut(&T, &T) -> Ordering>[ <[T]>::sort_by::<F> ](s: &mut [T], compare: F)
    requires
        forall |i: int, j: int| 0 <= i < old(s)@.len() && 0 <= j < old(s)@.len() ==>
            call_requires(compare, (#[trigger] &old(s)@[i], #[trigger] &old(s)@[j])),
        // std may panic if `compare` is not a total order (Rust >= 1.81)
        cmp_fn_total_on(compare, old(s)@),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        sorted_by_le(final(s)@, |a: T, b: T| compare_le(compare, a, b)),
;

pub assume_specification<T, F: FnMut(&T, &T) -> Ordering>[ <[T]>::sort_unstable_by::<F> ](s: &mut [T], compare: F)
    requires
        forall |i: int, j: int| 0 <= i < old(s)@.len() && 0 <= j < old(s)@.len() ==>
            call_requires(compare, (#[trigger] &old(s)@[i], #[trigger] &old(s)@[j])),
        // std may panic if `compare` is not a total order (Rust >= 1.81)
        cmp_fn_total_on(compare, old(s)@),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        sorted_by_le(final(s)@, |a: T, b: T| compare_le(compare, a, b)),
;

#[cfg(feature = "alloc")]
pub assume_specification<T, K: Ord, F: FnMut(&T) -> K>[ <[T]>::sort_by_key::<K, F> ](s: &mut [T], f: F)
    requires
        forall |i: int| 0 <= i < old(s)@.len() ==> call_requires(f, (#[trigger] &old(s)@[i],)),
        // std may panic if the keys' `Ord` is not a total order, or if `f` is not deterministic
        super::super::laws_cmp::obeys_cmp::<K>(),
        key_fn_deterministic_on(f, old(s)@),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        <K as OrdSpec>::obeys_cmp_spec() ==> sorted_by_le(final(s)@, |a: T, b: T| key_le(f, a, b)),
;

pub assume_specification<T, K: Ord, F: FnMut(&T) -> K>[ <[T]>::sort_unstable_by_key::<K, F> ](s: &mut [T], f: F)
    requires
        forall |i: int| 0 <= i < old(s)@.len() ==> call_requires(f, (#[trigger] &old(s)@[i],)),
        // std may panic if the keys' `Ord` is not a total order, or if `f` is not deterministic
        super::super::laws_cmp::obeys_cmp::<K>(),
        key_fn_deterministic_on(f, old(s)@),
    ensures
        final(s)@.len() == old(s)@.len(),
        final(s)@.to_multiset() == old(s)@.to_multiset(),
        <K as OrdSpec>::obeys_cmp_spec() ==> sorted_by_le(final(s)@, |a: T, b: T| key_le(f, a, b)),
;

} // verus!
