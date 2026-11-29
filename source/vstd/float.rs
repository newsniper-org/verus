//! Properties of floating point values.
use super::prelude::*;

verus! {

pub trait FloatBitsProperties {
    type Bits;

    spec fn to_bits_spec(&self) -> Self::Bits;

    // All bits except sign bit
    spec fn to_bits_abs_spec(&self) -> Self::Bits;

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    spec fn is_sign_negative_spec(&self) -> bool;

    // Zero, subnormal, or normal (not infinite, not NaN)
    spec fn is_finite_spec(&self) -> bool;

    // Positive or negative infinity (not zero, not subnormal, not normal, not NaN)
    spec fn is_infinite_spec(&self) -> bool;

    // A NaN value (not zero, not subnormal, not normal, not infinity)
    spec fn is_nan_spec(&self) -> bool;

    // The same bit pattern: spec `==` on floats (so `-0.0` and `0.0` differ, and NaNs with
    // different signs or payloads differ). Compare `ieee_eq`, IEEE `==`.
    spec fn bits_eq(self, other: Self) -> bool where Self: Sized;

    // The same value, ignoring how a NaN is represented: the same bit pattern, or both NaN.
    // A NaN that an operation produces has an unspecified sign and payload in Rust (RFC 3514), so
    // this is as far as the result of an operation can be specified.
    spec fn same_value(self, other: Self) -> bool where Self: Sized;
}

impl FloatBitsProperties for f32 {
    type Bits = u32;

    open spec fn to_bits_spec(&self) -> u32 {
        f32_to_bits(*self)
    }

    open spec fn to_bits_abs_spec(&self) -> u32 {
        let bits = self.to_bits_spec();
        if bits >= 0x8000_0000 {
            (bits - 0x8000_0000) as u32
        } else {
            bits
        }
    }

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    open spec fn is_sign_negative_spec(&self) -> bool {
        self.to_bits_spec() >= 0x8000_0000
    }

    open spec fn is_finite_spec(&self) -> bool {
        self.to_bits_abs_spec() < 0x7f80_0000
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7f80_0000
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7f80_0000
    }

    #[verifier::inline]
    open spec fn bits_eq(self, other: f32) -> bool {
        self == other
    }

    open spec fn same_value(self, other: f32) -> bool {
        self.bits_eq(other) || (self.is_nan_spec() && other.is_nan_spec())
    }
}

impl FloatBitsProperties for f64 {
    type Bits = u64;

    open spec fn to_bits_spec(&self) -> u64 {
        f64_to_bits(*self)
    }

    open spec fn to_bits_abs_spec(&self) -> u64 {
        let bits = self.to_bits_spec();
        if bits >= 0x8000_0000_0000_0000 {
            (bits - 0x8000_0000_0000_0000) as u64
        } else {
            bits
        }
    }

    // Sign bit is true (may apply to zero, subnormal, normal, infinite, NaN)
    open spec fn is_sign_negative_spec(&self) -> bool {
        self.to_bits_spec() >= 0x8000_0000_0000_0000
    }

    open spec fn is_finite_spec(&self) -> bool {
        self.to_bits_abs_spec() < 0x7ff0_0000_0000_0000
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7ff0_0000_0000_0000
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7ff0_0000_0000_0000
    }

    #[verifier::inline]
    open spec fn bits_eq(self, other: f64) -> bool {
        self == other
    }

    open spec fn same_value(self, other: f64) -> bool {
        self.bits_eq(other) || (self.is_nan_spec() && other.is_nan_spec())
    }
}

// fork (fip+float): f16 (IEEE binary16: sign bit 0x8000, infinity 0x7c00)
#[cfg(verus_keep_ghost)]
impl FloatBitsProperties for f16 {
    type Bits = u16;

    open spec fn to_bits_spec(&self) -> u16 {
        f16_to_bits(*self)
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
        self.to_bits_abs_spec() < 0x7c00
    }

    open spec fn is_infinite_spec(&self) -> bool {
        self.to_bits_abs_spec() == 0x7c00
    }

    open spec fn is_nan_spec(&self) -> bool {
        self.to_bits_abs_spec() > 0x7c00
    }

    #[verifier::inline]
    open spec fn bits_eq(self, other: f16) -> bool {
        self == other
    }

    open spec fn same_value(self, other: f16) -> bool {
        self.bits_eq(other) || (self.is_nan_spec() && other.is_nan_spec())
    }
}

/// `bits_eq` is the equality of the bit patterns.
pub proof fn lemma_f32_bits_eq(a: f32, b: f32)
    ensures
        a.bits_eq(b) <==> a.to_bits_spec() == b.to_bits_spec(),
{
}

/// `same_value` is an equivalence relation.
pub proof fn lemma_f32_same_value_equivalence(a: f32, b: f32, c: f32)
    ensures
        a.same_value(a),
        a.same_value(b) == b.same_value(a),
        a.same_value(b) && b.same_value(c) ==> a.same_value(c),
{
}

/// The bit-level predicates above are the IEEE classification of `f32`.
pub proof fn lemma_f32_ieee_classification(a: f32)
    ensures
        a.is_nan_spec() == a.ieee_is_nan(),
        a.is_infinite_spec() == a.ieee_is_infinite(),
        a.is_finite_spec() == !(a.ieee_is_nan() || a.ieee_is_infinite()),
{
}

/// IEEE `==` (`ieee_eq`) is `same_value` on non-NaN values, except that `-0.0` equals `0.0`.
pub proof fn lemma_f32_ieee_eq(a: f32, b: f32)
    ensures
        a.ieee_eq(b) <==> !a.is_nan_spec() && !b.is_nan_spec() && (a.bits_eq(b) || (a.ieee_is_zero()
            && b.ieee_is_zero())),
        a.same_value(b) && !a.is_nan_spec() ==> a.ieee_eq(b),
        a.ieee_eq(b) ==> a.same_value(b) || (a.ieee_is_zero() && b.ieee_is_zero()),
{
}

/// `bits_eq` is the equality of the bit patterns.
pub proof fn lemma_f64_bits_eq(a: f64, b: f64)
    ensures
        a.bits_eq(b) <==> a.to_bits_spec() == b.to_bits_spec(),
{
}

/// `same_value` is an equivalence relation.
pub proof fn lemma_f64_same_value_equivalence(a: f64, b: f64, c: f64)
    ensures
        a.same_value(a),
        a.same_value(b) == b.same_value(a),
        a.same_value(b) && b.same_value(c) ==> a.same_value(c),
{
}

/// The bit-level predicates above are the IEEE classification of `f64`.
pub proof fn lemma_f64_ieee_classification(a: f64)
    ensures
        a.is_nan_spec() == a.ieee_is_nan(),
        a.is_infinite_spec() == a.ieee_is_infinite(),
        a.is_finite_spec() == !(a.ieee_is_nan() || a.ieee_is_infinite()),
{
}

/// IEEE `==` (`ieee_eq`) is `same_value` on non-NaN values, except that `-0.0` equals `0.0`.
pub proof fn lemma_f64_ieee_eq(a: f64, b: f64)
    ensures
        a.ieee_eq(b) <==> !a.is_nan_spec() && !b.is_nan_spec() && (a.bits_eq(b) || (a.ieee_is_zero()
            && b.ieee_is_zero())),
        a.same_value(b) && !a.is_nan_spec() ==> a.ieee_eq(b),
        a.ieee_eq(b) ==> a.same_value(b) || (a.ieee_is_zero() && b.ieee_is_zero()),
{
}

/// `bits_eq` is the equality of the bit patterns.
#[cfg(verus_keep_ghost)]
pub proof fn lemma_f16_bits_eq(a: f16, b: f16)
    ensures
        a.bits_eq(b) <==> a.to_bits_spec() == b.to_bits_spec(),
{
}

/// `same_value` is an equivalence relation.
#[cfg(verus_keep_ghost)]
pub proof fn lemma_f16_same_value_equivalence(a: f16, b: f16, c: f16)
    ensures
        a.same_value(a),
        a.same_value(b) == b.same_value(a),
        a.same_value(b) && b.same_value(c) ==> a.same_value(c),
{
}

/// The bit-level predicates above are the IEEE classification of `f16`.
#[cfg(verus_keep_ghost)]
pub proof fn lemma_f16_ieee_classification(a: f16)
    ensures
        a.is_nan_spec() == a.ieee_is_nan(),
        a.is_infinite_spec() == a.ieee_is_infinite(),
        a.is_finite_spec() == !(a.ieee_is_nan() || a.ieee_is_infinite()),
{
}

/// IEEE `==` (`ieee_eq`) is `same_value` on non-NaN values, except that `-0.0` equals `0.0`.
#[cfg(verus_keep_ghost)]
pub proof fn lemma_f16_ieee_eq(a: f16, b: f16)
    ensures
        a.ieee_eq(b) <==> !a.is_nan_spec() && !b.is_nan_spec() && (a.bits_eq(b) || (a.ieee_is_zero()
            && b.ieee_is_zero())),
        a.same_value(b) && !a.is_nan_spec() ==> a.ieee_eq(b),
        a.ieee_eq(b) ==> a.same_value(b) || (a.ieee_is_zero() && b.ieee_is_zero()),
{
}

#[cfg(verus_keep_ghost)]
pub assume_specification[ <f16 as Clone>::clone ](f: &f16) -> (res: f16)
    ensures
        res == f,
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <f32 as Clone>::clone ](f: &f32) -> (res: f32)
    ensures
        res == f,
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <f64 as Clone>::clone ](f: &f64) -> (res: f64)
    ensures
        res == f,
    allocates
        0int,
    deallocates
        0,
;

#[verifier::external_trait_specification]
pub trait ExIeeeFloatCast<To> {
    type ExternalTraitSpecificationFor: IeeeFloatCast<To>;
}

// deterministic IEEE cast
#[verifier::inline]
pub open spec fn ieee_float_cast<From: Copy + IeeeFloatCast<To>, To>(from: From) -> To {
    from.ieee_cast()
}

// (possibly) non-deterministic Rust cast
pub uninterp spec fn float_cast_spec<From, To>(from: From, to: To) -> bool;

// Used only for internal Verus translation of "as" operator;
// this is not meant to be called directly by user code,
// and it is not actually compiled to executable code
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
#[verifier::external_body]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::vstd::float::float_cast")]
#[verifier::when_used_as_spec(ieee_float_cast)]
// An `as` cast to or from a float is an instruction: no allocator call, no drop.
#[verifier::alloc_check_skip_drops]
pub fn float_cast<From: Copy + IeeeFloatCast<To>, To>(from: From) -> (to: To)
    ensures
        float_cast_spec(from, to),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
{
    unimplemented!{}
}

} // verus!
