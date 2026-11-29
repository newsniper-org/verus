//! fork (fip+float): `core::num::f16b`, bfloat16 (1 sign bit, 8 exponent bits, 7 stored mantissa
//! bits; unstable feature `f16b`). In Rust 1.100 it is a library struct, `f16b(u16)`, with no
//! arithmetic: only `from_bits`/`to_bits`, `Copy`/`Clone`/`Default`, `PartialEq`/`PartialOrd` and
//! `From<f16b> for f32`, the last three through `widen(v) = f32::from_bits((v.to_bits() as u32) <<
//! 16)`, which is exact (every bfloat16 value is an f32 value with the same sign, exponent and
//! leading mantissa bits).
//!
//! In Verus it is an opaque type (its field is private) with its bit pattern `f16b_to_bits`, and
//! its widening `f16b_to_f32`, an f32 with the bits shifted 16 to the left. Comparisons are the
//! IEEE comparisons of the widened values, as core computes them. It is not a Verus float type:
//! the ieee operations and `by(bit_vector)` are for f16, f32 and f64 (the IEEE binary16 bits of
//! `f16` would mean something else).
#![allow(unused_imports)]
use super::super::float::FloatBitsProperties;
use super::super::prelude::*;
use super::cmp::{PartialEqSpecImpl, PartialOrdSpecImpl};
use super::convert::FromSpecImpl;
use core::cmp::Ordering;
use core::num::f16b;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExF16b(f16b);

/// The bit pattern of a bfloat16 value.
pub uninterp spec fn f16b_to_bits(x: f16b) -> u16;

/// The bfloat16 value with a bit pattern (every `u16` is one).
pub uninterp spec fn f16b_from_bits(b: u16) -> f16b;

pub broadcast axiom fn axiom_f16b_from_to_bits(x: f16b)
    ensures
        #[trigger] f16b_from_bits(f16b_to_bits(x)) == x,
;

pub broadcast axiom fn axiom_f16b_to_from_bits(b: u16)
    ensures
        #[trigger] f16b_to_bits(f16b_from_bits(b)) == b,
;

/// The f32 with the same value: the bits shifted 16 to the left (core 1.100's `widen`).
pub uninterp spec fn f16b_to_f32(x: f16b) -> f32;

pub broadcast axiom fn axiom_f16b_to_f32(x: f16b)
    ensures
        f32_to_bits(#[trigger] f16b_to_f32(x)) as int == f16b_to_bits(x) as int * 0x10000,
;

pub broadcast group group_f16b_axioms {
    axiom_f16b_from_to_bits,
    axiom_f16b_to_from_bits,
    axiom_f16b_to_f32,
}

// bfloat16: sign bit 0x8000, infinity 0x7f80
impl FloatBitsProperties for f16b {
    type Bits = u16;

    open spec fn to_bits_spec(&self) -> u16 {
        f16b_to_bits(*self)
    }

    open spec fn to_bits_abs_spec(&self) -> u16 {
        let bits = self.to_bits_spec();
        if bits >= 0x8000 {
            (bits - 0x8000) as u16
        } else {
            bits
        }
    }

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    open spec fn is_sign_negative_spec(&self) -> bool {
        self.to_bits_spec() >= 0x8000
    }

    open spec fn is_finite_spec(&self) -> bool {
        self.to_bits_abs_spec() < 0x7f80
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7f80
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7f80
    }

    #[verifier::inline]
    open spec fn bits_eq(self, other: f16b) -> bool {
        self == other
    }

    open spec fn same_value(self, other: f16b) -> bool {
        self.bits_eq(other) || (self.is_nan_spec() && other.is_nan_spec())
    }
}

/// `bits_eq` (spec `==`) is the equality of the bit patterns.
pub proof fn lemma_f16b_bits_eq(a: f16b, b: f16b)
    ensures
        a.bits_eq(b) <==> a.to_bits_spec() == b.to_bits_spec(),
{
    broadcast use group_f16b_axioms;

    assert(f16b_from_bits(f16b_to_bits(a)) == a);
    assert(f16b_from_bits(f16b_to_bits(b)) == b);
}

/// `same_value` is an equivalence relation.
pub proof fn lemma_f16b_same_value_equivalence(a: f16b, b: f16b, c: f16b)
    ensures
        a.same_value(a),
        a.same_value(b) == b.same_value(a),
        a.same_value(b) && b.same_value(c) ==> a.same_value(c),
{
}

/// The widened f32 has the classification of the bfloat16 bits.
pub proof fn lemma_f16b_widen_classification(a: f16b)
    ensures
        a.is_nan_spec() == f16b_to_f32(a).ieee_is_nan(),
        a.is_infinite_spec() == f16b_to_f32(a).ieee_is_infinite(),
        a.is_finite_spec() == !(f16b_to_f32(a).ieee_is_nan() || f16b_to_f32(a).ieee_is_infinite()),
        a.is_sign_negative_spec() == f16b_to_f32(a).is_sign_negative_spec(),
        (f16b_to_bits(a) == 0 || f16b_to_bits(a) == 0x8000) == f16b_to_f32(a).ieee_is_zero(),
{
    broadcast use group_f16b_axioms;

}

/// IEEE `==` of the widened values: neither is a NaN, and the bits are equal or both are zero.
pub proof fn lemma_f16b_widen_eq(a: f16b, b: f16b)
    ensures
        f16b_to_f32(a).ieee_eq(f16b_to_f32(b)) <==> !a.is_nan_spec() && !b.is_nan_spec() && (
        a.bits_eq(b) || ((f16b_to_bits(a) == 0 || f16b_to_bits(a) == 0x8000) && (f16b_to_bits(b)
            == 0 || f16b_to_bits(b) == 0x8000))),
{
    broadcast use group_f16b_axioms;

    lemma_f16b_bits_eq(a, b);
}

// Comparisons: the IEEE comparisons of the widened values, as core computes them. (`ne`, `lt`,
// `le`, `gt` and `ge` are provided methods of the traits; they follow from these through the trait
// specifications.)
impl PartialEqSpecImpl for f16b {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &f16b) -> bool {
        f16b_to_f32(*self).ieee_eq(f16b_to_f32(*other))
    }
}

impl PartialOrdSpecImpl for f16b {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &f16b) -> Option<Ordering> {
        let a = f16b_to_f32(*self);
        let b = f16b_to_f32(*other);
        if a.ieee_lt(b) {
            Some(Ordering::Less)
        } else if a.ieee_gt(b) {
            Some(Ordering::Greater)
        } else if a.ieee_eq(b) {
            Some(Ordering::Equal)
        } else {
            None
        }
    }
}

pub assume_specification[ <f16b as PartialEq>::eq ](x: &f16b, y: &f16b) -> bool
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <f16b as PartialOrd>::partial_cmp ](x: &f16b, y: &f16b) -> Option<
    Ordering,
>
    allocates
        0int,
    deallocates
        0,
;

#[verifier::allow_in_spec]
pub assume_specification[ f16b::from_bits ](bits: u16) -> f16b
    returns
        f16b_from_bits(bits),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

#[verifier::allow_in_spec]
pub assume_specification[ f16b::to_bits ](x: f16b) -> u16
    returns
        f16b_to_bits(x),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <f16b as Clone>::clone ](x: &f16b) -> (r: f16b)
    ensures
        r == *x,
    allocates
        0int,
    deallocates
        0,
;

/// `Default` is +0.0.
pub assume_specification[ <f16b as core::default::Default>::default ]() -> (r: f16b)
    ensures
        f16b_to_bits(r) == 0,
    allocates
        0int,
    deallocates
        0,
;

// Bit-exact: core 1.100 shifts the bits (`widen`), which keeps a signaling NaN signaling. (If core
// moves this to LLVM's `fpext`, as a FIXME there proposes, a NaN's quiet bit may be set, and this
// must become `same_value` plus NaN-ness.)
pub assume_specification[ <f32 as core::convert::From<f16b>>::from ](a: f16b) -> f32
    allocates
        0int,
    deallocates
        0,
;

impl FromSpecImpl<f16b> for f32 {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(v: f16b) -> f32 {
        f16b_to_f32(v)
    }
}

} // verus!
