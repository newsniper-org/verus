//! fork (fip+float): what the executable floating-point operations compute, in terms of the spec
//! IEEE operations of `verus_builtin` (`ieee_add`, `ieee_lt`, `ieee_neg`, .., and casts).
//!
//! Exec `a + b`, `a < b`, .. on `f32`/`f64` assume upstream's uninterpreted predicates
//! (`std_specs::ops::add_ensures`, `std_specs::cmp::lt_ensures`, ..) of a fresh result, and an
//! exec `as` cast assumes `float::float_cast_spec`. The broadcast axioms here (in
//! `group_vstd_default`) say what those predicates mean:
//! * Arithmetic: the result is the IEEE result (round to nearest, ties to even) up to
//!   `same_value`: when the IEEE result is a NaN, the result is some NaN, with a sign and payload
//!   that Rust leaves non-deterministic (RFC 3514). Each operation gets its own result, so two
//!   runs of the same NaN-producing operation need not give the same bits.
//! * Comparisons and `partial_cmp`: exactly the IEEE comparisons (no NaN is involved in a `bool`
//!   or an `Option<Ordering>`). The floats also implement `PartialEqSpecImpl` and
//!   `PartialOrdSpecImpl` (`obeys_eq_spec()` and `obeys_partial_cmp_spec()` are true, `eq_spec`
//!   is `ieee_eq`, `partial_cmp_spec` the IEEE comparisons), so the generic specifications see them
//!   too: the comparisons of references (`a < b` for `a, b: &f32`), `Option<f32>`, slices and
//!   `Vec`s of floats, `Range::contains`. This is not structural equality: `eq_spec(NaN, NaN)` is
//!   false and `eq_spec(0.0, -0.0)` true, and the floats are not in `laws_eq`'s
//!   `obeys_concrete_eq`.
//! * The operators of core's impls for references (`&a + b`, `a + &b`, `&a + &b`, `-&a`,
//!   `a += &b`, and `-`, `*`, `/`): those of the values, which these impls apply to the
//!   dereferenced operands.
//! * `-x`: exactly `ieee_neg`, the sign bit flipped (also of a NaN; `ieee_neg` is defined that way
//!   in both encodings).
//! * `as`: integer to float exactly (round to nearest, ties to even); float to float up to
//!   `same_value`; float to integer saturating, with NaN to 0, and otherwise rounded toward zero.
//! * Methods: those that only look at or change the bits exactly (`to_bits`, `from_bits`,
//!   `is_nan`, `is_sign_negative`, `abs`, `copysign`, `total_cmp`, ..); `max`, `min`, `clamp` and
//!   `signum` as Rust documents them (which leaves the sign of some zeros and NaNs open); and
//!   the rounding methods of std (`floor`, `ceil`, `round`, `round_ties_even`, `trunc`), `recip`
//!   and `fract` up to `same_value`; `next_up`, `next_down` and the byte conversions
//!   (`to_le_bytes`, `from_be_bytes`, ..) exactly, by the bits; `classify` by the classification
//!   predicates (`classify_spec`), which are core's tests of the bits. `sqrt` and `mul_add` are
//!   specified in `float_model` (`sqrt_ensures` and `axiom_sqrt`, `mul_add_ensures` and
//!   `axiom_mul_add`).
//! * `%` (the truncated remainder, not IEEE's `fp.rem`): accepted, with the uninterpreted
//!   `std_specs::ops::rem_ensures` and no axiom yet. (Rust documents it as
//!   `x - (x / y).trunc() * y`, which is not what core computes when the quotient is rounded; the
//!   exact remainder is the model's `rem`.)
//! * `From`: the lossless conversions to f16, f32 and f64 (and from f16 to f64) are `as` casts
//!   (`std_specs::convert`), so the cast axioms below say what they give; `f16: From<bool>` is
//!   0.0 or 1.0. (`f32: From<f16>` takes the feature `f32_from_f16` and is not specified.)
//! * Methods whose precision Rust does not specify (`exp`, `sin`, `powf`, `to_degrees`, .., at the
//!   end of this file): callable, with nothing said about the result.
//!
//! Each axiom also carries the operator trait's own contract (`obeys_add_spec() ==> o ==
//! x.add_spec(y)`, ..), which holds for `x.add(y)` already, so that a module assuming
//! `obeys_add_spec()` for floats (`contrib::assume_ieee_float`) also covers `x + y`.
#![allow(unused_imports)]
use super::float::FloatBitsProperties;
#[cfg(verus_keep_ghost)]
use super::float::{float_cast_spec, ieee_float_cast};
use super::prelude::*;
#[cfg(verus_keep_ghost)]
use super::std_specs::cmp::{PartialEqSpec, PartialOrdSpec};
#[cfg(verus_keep_ghost)]
use super::std_specs::cmp::{PartialEqSpecImpl, PartialOrdSpecImpl};
#[cfg(verus_keep_ghost)]
use super::std_specs::cmp::{
    eq_ensures, ge_ensures, gt_ensures, le_ensures, lt_ensures, ne_ensures, partial_cmp_ensures,
};
#[cfg(verus_keep_ghost)]
use super::std_specs::ops::{AddAssignSpec, DivAssignSpec, MulAssignSpec, SubAssignSpec};
#[cfg(verus_keep_ghost)]
use super::std_specs::ops::{
    AddSpec, DivSpec, MulSpec, NegSpec, RemSpec, SubSpec, add_ensures, div_ensures, mul_ensures,
    neg_ensures, rem_ensures, sub_ensures,
};
use core::cmp::Ordering;
use core::num::FpCategory;

// `$inf` is the bits of +inf. A value has `$n` bytes; for each byte index `$i`, `$le` and `$be` are
// the byte's place value (a power of 256) in little-endian and in big-endian order.
macro_rules! float_exec_specs {
    (
        $fN:ty,
        $uN:ty,
        $mod:ident,
        $sign:literal,
        $max_bits:literal,
        $inf:literal,
        $one:literal,
        $round_cfg:meta,
        $n:literal,
        [$(($i:literal, $le:literal, $be:literal)),*]
    ) => {
        verus! {

        pub mod $mod {
            use super::*;

            // arithmetic: the IEEE result up to `same_value`

            pub broadcast axiom fn axiom_add_ensures(x: $fN, y: $fN, o: $fN)
                ensures
                    #[trigger] add_ensures::<$fN>(x, y, o) ==> o.same_value(x.ieee_add(y))
                        && (<$fN as AddSpec>::obeys_add_spec() ==> o == x.add_spec(y)),
            ;

            pub broadcast axiom fn axiom_sub_ensures(x: $fN, y: $fN, o: $fN)
                ensures
                    #[trigger] sub_ensures::<$fN>(x, y, o) ==> o.same_value(x.ieee_sub(y))
                        && (<$fN as SubSpec>::obeys_sub_spec() ==> o == x.sub_spec(y)),
            ;

            pub broadcast axiom fn axiom_mul_ensures(x: $fN, y: $fN, o: $fN)
                ensures
                    #[trigger] mul_ensures::<$fN>(x, y, o) ==> o.same_value(x.ieee_mul(y))
                        && (<$fN as MulSpec>::obeys_mul_spec() ==> o == x.mul_spec(y)),
            ;

            pub broadcast axiom fn axiom_div_ensures(x: $fN, y: $fN, o: $fN)
                ensures
                    #[trigger] div_ensures::<$fN>(x, y, o) ==> o.same_value(x.ieee_div(y))
                        && (<$fN as DivSpec>::obeys_div_spec() ==> o == x.div_spec(y)),
            ;

            // negation: exactly the sign bit flipped

            pub broadcast axiom fn axiom_neg_ensures(x: $fN, o: $fN)
                ensures
                    #[trigger] neg_ensures::<$fN>(x, o) ==> o == x.ieee_neg()
                        && (<$fN as NegSpec>::obeys_neg_spec() ==> o == x.neg_spec()),
            ;

            // The operator methods have no precondition on floats (`x.add(y)`, `x.neg()`, ..,
            // with both operands `$fN`; the impls for `&$fN` are not specified here).

            pub broadcast axiom fn axiom_add_req(x: $fN, y: $fN)
                ensures
                    #[trigger] x.add_req(y),
            ;

            pub broadcast axiom fn axiom_sub_req(x: $fN, y: $fN)
                ensures
                    #[trigger] x.sub_req(y),
            ;

            pub broadcast axiom fn axiom_mul_req(x: $fN, y: $fN)
                ensures
                    #[trigger] x.mul_req(y),
            ;

            pub broadcast axiom fn axiom_div_req(x: $fN, y: $fN)
                ensures
                    #[trigger] x.div_req(y),
            ;

            pub broadcast axiom fn axiom_neg_req(x: $fN)
                ensures
                    #[trigger] x.neg_req(),
            ;

            // `x.rem(y)` (`%`) does not panic on floats either: a zero divisor gives a NaN. What it
            // computes, `rem_ensures`, has no axiom yet.
            pub broadcast axiom fn axiom_rem_req(x: $fN, y: $fN)
                ensures
                    #[trigger] x.rem_req(y),
            ;

            // comparisons: exactly the IEEE comparisons

            pub broadcast axiom fn axiom_eq_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] eq_ensures::<$fN>(x, y, o) ==> o == x.ieee_eq(y),
            ;

            pub broadcast axiom fn axiom_ne_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] ne_ensures::<$fN>(x, y, o) ==> o == !x.ieee_eq(y),
            ;

            pub broadcast axiom fn axiom_lt_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] lt_ensures::<$fN>(x, y, o) ==> o == x.ieee_lt(y),
            ;

            pub broadcast axiom fn axiom_le_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] le_ensures::<$fN>(x, y, o) ==> o == x.ieee_le(y),
            ;

            pub broadcast axiom fn axiom_gt_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] gt_ensures::<$fN>(x, y, o) ==> o == x.ieee_gt(y),
            ;

            pub broadcast axiom fn axiom_ge_ensures(x: $fN, y: $fN, o: bool)
                ensures
                    #[trigger] ge_ensures::<$fN>(x, y, o) ==> o == x.ieee_ge(y),
            ;

            pub broadcast axiom fn axiom_partial_cmp_ensures(x: $fN, y: $fN, o: Option<Ordering>)
                ensures
                    #[trigger] partial_cmp_ensures::<$fN>(x, y, o) ==> o == (if x.ieee_lt(y) {
                        Some(Ordering::Less)
                    } else if x.ieee_gt(y) {
                        Some(Ordering::Greater)
                    } else if x.ieee_eq(y) {
                        Some(Ordering::Equal)
                    } else {
                        None
                    }),
            ;

            pub broadcast group group_float_exec_ops {
                axiom_add_ensures,
                axiom_sub_ensures,
                axiom_mul_ensures,
                axiom_div_ensures,
                axiom_neg_ensures,
                axiom_add_req,
                axiom_sub_req,
                axiom_mul_req,
                axiom_div_req,
                axiom_neg_req,
                axiom_rem_req,
                axiom_eq_ensures,
                axiom_ne_ensures,
                axiom_lt_ensures,
                axiom_le_ensures,
                axiom_gt_ensures,
                axiom_ge_ensures,
                axiom_partial_cmp_ensures,
            }

            // The comparisons at the level of specifications: IEEE `==` (`eq`, and `ne` is its
            // negation) and the IEEE comparisons (`partial_cmp`, `lt`, ..), which is what core
            // 1.100's impls compute (`core/src/cmp.rs:2170-2186`: `*self == *other`; `:2250-2290`:
            // `partial_cmp` from `<=` and `>=`, `lt` .. `ge` the primitive comparisons), and what
            // the axioms above already say of `eq_ensures` .. `partial_cmp_ensures`. A NaN equals
            // nothing, not even itself, and `0.0` equals `-0.0`: so these are not spec `==`.
            #[cfg(verus_keep_ghost)]
            impl PartialEqSpecImpl for $fN {
                open spec fn obeys_eq_spec() -> bool {
                    true
                }

                open spec fn eq_spec(&self, other: &$fN) -> bool {
                    (*self).ieee_eq(*other)
                }
            }

            #[cfg(verus_keep_ghost)]
            impl PartialOrdSpecImpl for $fN {
                open spec fn obeys_partial_cmp_spec() -> bool {
                    true
                }

                open spec fn partial_cmp_spec(&self, other: &$fN) -> Option<Ordering> {
                    if (*self).ieee_lt(*other) {
                        Some(Ordering::Less)
                    } else if (*self).ieee_gt(*other) {
                        Some(Ordering::Greater)
                    } else if (*self).ieee_eq(*other) {
                        Some(Ordering::Equal)
                    } else {
                        None
                    }
                }
            }

            // `classify`: core 1.100 tests the bits (`core/src/num/f32.rs:796-803`, `f64.rs:795-802`,
            // `f16.rs:573-580`: a zero mantissa with all exponent bits set is `Infinite`, the
            // other patterns with all exponent bits set are `Nan`, a zero exponent is `Zero` or
            // `Subnormal` by the mantissa, and the rest is `Normal`), which are the IEEE
            // classification predicates as the default encoding defines them on the bits.
            pub open spec fn classify_spec(x: $fN) -> FpCategory {
                if x.ieee_is_nan() {
                    FpCategory::Nan
                } else if x.ieee_is_infinite() {
                    FpCategory::Infinite
                } else if x.ieee_is_zero() {
                    FpCategory::Zero
                } else if x.ieee_is_subnormal() {
                    FpCategory::Subnormal
                } else {
                    FpCategory::Normal
                }
            }

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::classify ](x: $fN) -> FpCategory
                returns
                    classify_spec(x),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // methods that only look at or change the bits: exact

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::to_bits ](x: $fN) -> $uN
                returns
                    x.to_bits_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::from_bits ](v: $uN) -> (r: $fN)
                ensures
                    r.to_bits_spec() == v,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_nan ](x: $fN) -> bool
                returns
                    x.is_nan_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_infinite ](x: $fN) -> bool
                returns
                    x.is_infinite_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_finite ](x: $fN) -> bool
                returns
                    x.is_finite_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_normal ](x: $fN) -> bool
                returns
                    x.ieee_is_normal(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_subnormal ](x: $fN) -> bool
                returns
                    x.ieee_is_subnormal(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // The sign bit, also of a zero or a NaN (not `ieee_is_negative`, false on a NaN).
            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_sign_negative ](x: $fN) -> bool
                returns
                    x.is_sign_negative_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[verifier::allow_in_spec]
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::is_sign_positive ](x: $fN) -> bool
                returns
                    !x.is_sign_negative_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // The sign bit cleared, also of a NaN.
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::abs ](x: $fN) -> (r: $fN)
                ensures
                    r.to_bits_spec() == x.to_bits_abs_spec(),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // The bits of `x` with the sign bit of `sign`, also for NaNs.
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::copysign ](x: $fN, sign: $fN) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == x.to_bits_abs_spec() as int
                        + if sign.is_sign_negative_spec() { $sign as int } else { 0int },
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `max`/`min`: if one argument is a NaN, the other is returned; two NaNs give some NaN;
            // of two equal values (`0.0` and `-0.0`), either may be returned.
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::max ](x: $fN, y: $fN) -> (r: $fN)
                ensures
                    x.is_nan_spec() && y.is_nan_spec() ==> r.is_nan_spec(),
                    x.is_nan_spec() && !y.is_nan_spec() ==> r == y,
                    !x.is_nan_spec() && y.is_nan_spec() ==> r == x,
                    !x.is_nan_spec() && !y.is_nan_spec() ==> (r == x || r == y) && r.ieee_eq(
                        if x.ieee_lt(y) {
                            y
                        } else {
                            x
                        },
                    ),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::min ](x: $fN, y: $fN) -> (r: $fN)
                ensures
                    x.is_nan_spec() && y.is_nan_spec() ==> r.is_nan_spec(),
                    x.is_nan_spec() && !y.is_nan_spec() ==> r == y,
                    !x.is_nan_spec() && y.is_nan_spec() ==> r == x,
                    !x.is_nan_spec() && !y.is_nan_spec() ==> (r == x || r == y) && r.ieee_eq(
                        if y.ieee_lt(x) {
                            y
                        } else {
                            x
                        },
                    ),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `clamp` panics if a bound is a NaN or `min > max`. A NaN `x` gives a NaN; a zero
            // result may have either sign when the inputs have zeros of both signs.
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::clamp ](x: $fN, min: $fN, max: $fN) -> (r: $fN)
                requires
                    !min.is_nan_spec(),
                    !max.is_nan_spec(),
                    min.ieee_le(max),
                ensures
                    x.is_nan_spec() ==> r.is_nan_spec(),
                    !x.is_nan_spec() ==> r.ieee_eq(
                        if x.ieee_lt(min) {
                            min
                        } else if x.ieee_gt(max) {
                            max
                        } else {
                            x
                        },
                    ),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `signum` of a NaN is `NAN`, whose bits Rust does not specify.
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::signum ](x: $fN) -> (r: $fN)
                ensures
                    x.is_nan_spec() ==> r.is_nan_spec(),
                    !x.is_nan_spec() ==> r == if x.is_sign_negative_spec() {
                        -$one
                    } else {
                        $one
                    },
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            /// The position of `x` in IEEE 754's totalOrder (`total_cmp`): by the bits, with the
            /// order of the values with the sign bit set reversed, so that
            /// -NaN < -inf < .. < -0.0 < 0.0 < .. < inf < NaN.
            pub open spec fn total_order_key(x: $fN) -> int {
                if (x.to_bits_spec() as int) < ($sign as int) {
                    x.to_bits_spec() as int + $sign as int
                } else {
                    $max_bits as int - x.to_bits_spec() as int
                }
            }

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::total_cmp ](x: &$fN, y: &$fN) -> (r: Ordering)
                ensures
                    r == (if total_order_key(*x) < total_order_key(*y) {
                        Ordering::Less
                    } else if total_order_key(*x) > total_order_key(*y) {
                        Ordering::Greater
                    } else {
                        Ordering::Equal
                    }),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // rounding to an integral value (std): the IEEE result up to `same_value` (`round`
            // rounds half-way cases away from zero, `round_ties_even` to even)

            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::floor ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_floor()),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::ceil ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_ceil()),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::round ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_round()),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::round_ties_even ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_round_ties_even()),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::trunc ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_trunc()),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `fract` is `x - x.trunc()` (core's `fract` and std's `core::fN::math::fract`), which
            // "always returns the precise result": the difference is exact. An integer gives +0.0
            // (also a negative one), an infinity a NaN.
            #[cfg($round_cfg)]
            pub assume_specification[ <$fN>::fract ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value(x.ieee_sub(x.ieee_trunc())),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `recip` is `1.0 / x` (core).
            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::recip ](x: $fN) -> (r: $fN)
                ensures
                    r.same_value($one.ieee_div(x)),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            // `next_up`, `next_down`: core computes them on the bits (also on targets that flush
            // subnormals): a NaN, and +inf for `next_up` (-inf for `next_down`), are returned
            // unchanged; a zero of either sign goes to the smallest subnormal of the direction;
            // otherwise the bits step by one, up for `next_up` of a positive value.
            // `lemma_next_up` and `lemma_next_down` prove that this is IEEE's nextUp and nextDown.

            /// The bits of `x.next_up()`.
            pub open spec fn next_up_bits(x: $fN) -> int {
                let b = x.to_bits_spec() as int;
                if x.is_nan_spec() || b == $inf as int {
                    b
                } else if x.to_bits_abs_spec() as int == 0 {
                    1
                } else if b < $sign as int {
                    b + 1
                } else {
                    b - 1
                }
            }

            /// The bits of `x.next_down()`.
            pub open spec fn next_down_bits(x: $fN) -> int {
                let b = x.to_bits_spec() as int;
                if x.is_nan_spec() || b == $sign as int + $inf as int {
                    b
                } else if x.to_bits_abs_spec() as int == 0 {
                    $sign as int + 1
                } else if b < $sign as int {
                    b - 1
                } else {
                    b + 1
                }
            }

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::next_up ](x: $fN) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == next_up_bits(x),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::next_down ](x: $fN) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == next_down_bits(x),
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            /// `next_up_bits` is IEEE 754's nextUp: a NaN and +inf are returned unchanged, and
            /// for any other `x` the result is the least value greater than `x` (by `ieee_lt`).
            pub proof fn lemma_next_up(x: $fN, r: $fN)
                requires
                    r.to_bits_spec() as int == next_up_bits(x),
                ensures
                    x.is_nan_spec() ==> r == x,
                    x.is_infinite_spec() && !x.is_sign_negative_spec() ==> r == x,
                    !x.is_nan_spec() && !(x.is_infinite_spec() && !x.is_sign_negative_spec()) ==> {
                        &&& x.ieee_lt(r)
                        &&& forall|y: $fN| #[trigger] x.ieee_lt(y) ==> r.ieee_le(y)
                    },
            {
            }

            /// `next_down_bits` is IEEE 754's nextDown: a NaN and -inf are returned unchanged,
            /// and for any other `x` the result is the greatest value less than `x`.
            pub proof fn lemma_next_down(x: $fN, r: $fN)
                requires
                    r.to_bits_spec() as int == next_down_bits(x),
                ensures
                    x.is_nan_spec() ==> r == x,
                    x.is_infinite_spec() && x.is_sign_negative_spec() ==> r == x,
                    !x.is_nan_spec() && !(x.is_infinite_spec() && x.is_sign_negative_spec()) ==> {
                        &&& r.ieee_lt(x)
                        &&& forall|y: $fN| #[trigger] y.ieee_lt(x) ==> y.ieee_le(r)
                    },
            {
            }

            // The byte conversions are `to_bits`/`from_bits` and the integer's bytes: the bits
            // are the number whose base-256 digits are the bytes, least significant first (`le`)
            // or most significant first (`be`); `ne` is the target's order. (Stated as one sum, a
            // byte of a symbolic value follows by `/` and `%`, and `from_le_bytes(x.to_le_bytes())`
            // is `x` by linear arithmetic.)

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::to_le_bytes ](x: $fN) -> (r: [u8; $n])
                ensures
                    x.to_bits_spec() as int == $( r@[$i] as int * $le + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::to_be_bytes ](x: $fN) -> (r: [u8; $n])
                ensures
                    x.to_bits_spec() as int == $( r@[$i] as int * $be + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(all(not(verus_verify_core), target_endian = "little"))]
            pub assume_specification[ <$fN>::to_ne_bytes ](x: $fN) -> (r: [u8; $n])
                ensures
                    x.to_bits_spec() as int == $( r@[$i] as int * $le + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(all(not(verus_verify_core), target_endian = "big"))]
            pub assume_specification[ <$fN>::to_ne_bytes ](x: $fN) -> (r: [u8; $n])
                ensures
                    x.to_bits_spec() as int == $( r@[$i] as int * $be + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::from_le_bytes ](bytes: [u8; $n]) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == $( bytes@[$i] as int * $le + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(not(verus_verify_core))]
            pub assume_specification[ <$fN>::from_be_bytes ](bytes: [u8; $n]) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == $( bytes@[$i] as int * $be + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(all(not(verus_verify_core), target_endian = "little"))]
            pub assume_specification[ <$fN>::from_ne_bytes ](bytes: [u8; $n]) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == $( bytes@[$i] as int * $le + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

            #[cfg(all(not(verus_verify_core), target_endian = "big"))]
            pub assume_specification[ <$fN>::from_ne_bytes ](bytes: [u8; $n]) -> (r: $fN)
                ensures
                    r.to_bits_spec() as int == $( bytes@[$i] as int * $be + )* 0,
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;

        }

        } // verus!
    };
}

float_exec_specs!(
    f32,
    u32,
    f32_exec,
    0x8000_0000u32,
    0xffff_ffffu32,
    0x7f80_0000u32,
    1.0f32,
    feature = "std",
    4,
    [(0, 0x1, 0x100_0000), (1, 0x100, 0x1_0000), (2, 0x1_0000, 0x100), (3, 0x100_0000, 0x1)]
);
float_exec_specs!(
    f64,
    u64,
    f64_exec,
    0x8000_0000_0000_0000u64,
    0xffff_ffff_ffff_ffffu64,
    0x7ff0_0000_0000_0000u64,
    1.0f64,
    feature = "std",
    8,
    [
        (0, 0x1, 0x100_0000_0000_0000),
        (1, 0x100, 0x1_0000_0000_0000),
        (2, 0x1_0000, 0x100_0000_0000),
        (3, 0x100_0000, 0x1_0000_0000),
        (4, 0x1_0000_0000, 0x100_0000),
        (5, 0x100_0000_0000, 0x1_0000),
        (6, 0x1_0000_0000_0000, 0x100),
        (7, 0x100_0000_0000_0000, 0x1)
    ]
);
// f16 (its rounding methods, `fract` included, are in core)
#[cfg(verus_keep_ghost)]
float_exec_specs!(
    f16,
    u16,
    f16_exec,
    0x8000u16,
    0xffffu16,
    0x7c00u16,
    1.0f16,
    verus_keep_ghost,
    2,
    [(0, 0x1, 0x100), (1, 0x100, 0x1)]
);

// The operator methods of f16 (`x.add(y)`, `x.lt(&y)`, ..): as upstream's for f32/f64 in
// std_specs::ops and std_specs::cmp, with the same uninterpreted predicates, which the axioms above
// give their meaning. (The operators themselves, `x + y`, need no specification.)
#[cfg(verus_keep_ghost)]
pub mod f16_operator_methods {
    use super::*;

    verus! {

pub assume_specification[ <f16 as core::ops::Neg>::neg ](x: f16) -> (o: f16)
    ensures
        neg_ensures::<f16>(x, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as core::ops::Add>::add ](x: f16, y: f16) -> (o: f16)
    ensures
        add_ensures::<f16>(x, y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as core::ops::Sub>::sub ](x: f16, y: f16) -> (o: f16)
    ensures
        sub_ensures::<f16>(x, y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as core::ops::Mul>::mul ](x: f16, y: f16) -> (o: f16)
    ensures
        mul_ensures::<f16>(x, y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as core::ops::Div>::div ](x: f16, y: f16) -> (o: f16)
    ensures
        div_ensures::<f16>(x, y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as core::ops::Rem>::rem ](x: f16, y: f16) -> (o: f16)
    ensures
        rem_ensures::<f16>(x, y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialEq<f16>>::eq ](x: &f16, y: &f16) -> (o: bool)
    ensures
        eq_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialEq<f16>>::ne ](x: &f16, y: &f16) -> (o: bool)
    ensures
        ne_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialOrd<f16>>::partial_cmp ](x: &f16, y: &f16) -> (o: Option<
    Ordering,
>)
    ensures
        partial_cmp_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialOrd<f16>>::lt ](x: &f16, y: &f16) -> (o: bool)
    ensures
        lt_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialOrd<f16>>::le ](x: &f16, y: &f16) -> (o: bool)
    ensures
        le_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialOrd<f16>>::gt ](x: &f16, y: &f16) -> (o: bool)
    ensures
        gt_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

pub assume_specification[ <f16 as PartialOrd<f16>>::ge ](x: &f16, y: &f16) -> (o: bool)
    ensures
        ge_ensures::<f16>(*x, *y, o),
    allocates
        0,
    deallocates
        0,
;

} // verus!
}

// The operators of core's impls for references: `&x + y`, `x + &y`, `&x + &y`, `-&x` and
// `x += &y` (and `-`, `*`, `/`). core 1.100 generates them for every float type
// (`core/src/ops/arith.rs:107, 219, 353, 518, 722, 793, 864, 926, 987`) with
// `forward_ref_binop!`, `forward_ref_unop!` and `forward_ref_op_assign!`
// (`core/src/internal_macros.rs:3-15, 19-54, 58-69`), whose bodies apply the operator of the
// values to the dereferenced operands (`$imp::$method(*self, other)`, ..). So each has the
// specification of the operator of the values, with the same uninterpreted predicate (which the
// axioms above give its meaning), and no precondition. (Operator syntax with both operands `&fN`,
// `&a + &b`, is lowered like `a + b` by Verus; its spec here is for explicit calls,
// `Add::add(&a, &b)`.)
macro_rules! float_ref_op_specs {
    ($fN:ty, $mod:ident, [$(($Op:ident, $op:ident, $OpSpec:ident, $req:ident, $OpAssign:ident,
        $op_assign:ident, $OpAssignSpec:ident, $assign_req:ident, $ens:ident, $ax_rv:ident,
        $ax_vr:ident, $ax_rr:ident, $ax_assign:ident)),*]) => {
        verus! {

        pub mod $mod {
            use super::*;

            $(
            pub assume_specification<'_0>[ <&'_0 $fN as core::ops::$Op<$fN>>::$op ](
                x: &'_0 $fN,
                y: $fN,
            ) -> (o: <$fN as core::ops::$Op>::Output)
                ensures
                    $ens::<$fN>(*x, y, o),
                allocates
                    0,
                deallocates
                    0,
            ;

            pub assume_specification<'_0>[ <$fN as core::ops::$Op<&'_0 $fN>>::$op ](
                x: $fN,
                y: &$fN,
            ) -> (o: <$fN as core::ops::$Op>::Output)
                ensures
                    $ens::<$fN>(x, *y, o),
                allocates
                    0,
                deallocates
                    0,
            ;

            pub assume_specification<'_0, '_1>[ <&'_1 $fN as core::ops::$Op<&'_0 $fN>>::$op ](
                x: &'_1 $fN,
                y: &$fN,
            ) -> (o: <$fN as core::ops::$Op>::Output)
                ensures
                    $ens::<$fN>(*x, *y, o),
                allocates
                    0,
                deallocates
                    0,
            ;

            pub assume_specification<'_0>[ <$fN as core::ops::$OpAssign<&'_0 $fN>>::$op_assign ](
                x: &mut $fN,
                y: &$fN,
            )
                ensures
                    $ens::<$fN>(*old(x), *y, *final(x)),
                allocates
                    0,
                deallocates
                    0,
            ;

            pub broadcast axiom fn $ax_rv(x: &$fN, y: $fN)
                ensures
                    #[trigger] <&$fN as $OpSpec<$fN>>::$req(x, y),
            ;

            pub broadcast axiom fn $ax_vr(x: $fN, y: &$fN)
                ensures
                    #[trigger] <$fN as $OpSpec<&$fN>>::$req(x, y),
            ;

            pub broadcast axiom fn $ax_rr(x: &$fN, y: &$fN)
                ensures
                    #[trigger] <&$fN as $OpSpec<&$fN>>::$req(x, y),
            ;

            pub broadcast axiom fn $ax_assign(x: $fN, y: &$fN)
                ensures
                    #[trigger] <$fN as $OpAssignSpec<&$fN>>::$assign_req(&x, y),
            ;
            )*

            pub assume_specification<'_0>[ <&'_0 $fN as core::ops::Neg>::neg ](x: &'_0 $fN) -> (o: <
                $fN as core::ops::Neg
            >::Output)
                ensures
                    neg_ensures::<$fN>(*x, o),
                allocates
                    0,
                deallocates
                    0,
            ;

            pub broadcast axiom fn axiom_ref_neg_req(x: &$fN)
                ensures
                    #[trigger] <&$fN as NegSpec>::neg_req(x),
            ;

            pub broadcast group group_float_ref_ops {
                $($ax_rv, $ax_vr, $ax_rr, $ax_assign,)*
                axiom_ref_neg_req,
            }
        }

        } // verus!
    };
}

macro_rules! float_ref_op_specs_all {
    ($fN:ty, $mod:ident) => {
        float_ref_op_specs!(
            $fN,
            $mod,
            [
                (
                    Add,
                    add,
                    AddSpec,
                    add_req,
                    AddAssign,
                    add_assign,
                    AddAssignSpec,
                    add_assign_req,
                    add_ensures,
                    axiom_ref_add_req,
                    axiom_add_ref_req,
                    axiom_ref_add_ref_req,
                    axiom_add_assign_ref_req
                ),
                (
                    Sub,
                    sub,
                    SubSpec,
                    sub_req,
                    SubAssign,
                    sub_assign,
                    SubAssignSpec,
                    sub_assign_req,
                    sub_ensures,
                    axiom_ref_sub_req,
                    axiom_sub_ref_req,
                    axiom_ref_sub_ref_req,
                    axiom_sub_assign_ref_req
                ),
                (
                    Mul,
                    mul,
                    MulSpec,
                    mul_req,
                    MulAssign,
                    mul_assign,
                    MulAssignSpec,
                    mul_assign_req,
                    mul_ensures,
                    axiom_ref_mul_req,
                    axiom_mul_ref_req,
                    axiom_ref_mul_ref_req,
                    axiom_mul_assign_ref_req
                ),
                (
                    Div,
                    div,
                    DivSpec,
                    div_req,
                    DivAssign,
                    div_assign,
                    DivAssignSpec,
                    div_assign_req,
                    div_ensures,
                    axiom_ref_div_req,
                    axiom_div_ref_req,
                    axiom_ref_div_ref_req,
                    axiom_div_assign_ref_req
                )
            ]
        );
    };
}

float_ref_op_specs_all!(f32, f32_ref_ops);
float_ref_op_specs_all!(f64, f64_ref_ops);
#[cfg(verus_keep_ghost)]
float_ref_op_specs_all!(f16, f16_ref_ops);

verus! {

broadcast use super::seq::group_seq_axioms;

/// The number whose base-256 digits are `a`, most significant first. The byte conversions'
/// specifications are this sum written out (`to_be_bytes`: `a = r@`; `to_le_bytes`:
/// `a = r@.reverse()`).
pub open spec fn base256(a: Seq<int>) -> int
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        base256(a.take(a.len() - 1)) * 256 + a[a.len() - 1]
    }
}

/// Base-256 digits are unique: two sequences of digits in `0..256` that give the same number
/// are the same. So `x.to_be_bytes()` of `x = f32::from_be_bytes(a)` is `a`, and so on. (This is
/// linear integer arithmetic, but Z3 5.x does not find it unaided for 4 or 8 digits.) One digit
/// at a time, from the last: the difference of the last digits is a multiple of 256 and smaller
/// than 256 in size, so 0.
pub proof fn lemma_base256_unique(a: Seq<int>, b: Seq<int>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> 0 <= #[trigger] a[i] < 256,
        forall|i: int| 0 <= i < b.len() ==> 0 <= #[trigger] b[i] < 256,
        base256(a) == base256(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        let n = a.len() - 1;
        let (ah, bh) = (a.take(n), b.take(n));
        assert(base256(a) == base256(ah) * 256 + a[n]);
        assert(base256(b) == base256(bh) * 256 + b[n]);
        assert(a[n] == b[n] && base256(ah) == base256(bh)) by {
            let d = base256(ah) - base256(bh);
            assert(a[n] - b[n] == -256 * d) by (nonlinear_arith)
                requires
                    base256(a) == base256(ah) * 256 + a[n],
                    base256(b) == base256(bh) * 256 + b[n],
                    base256(a) == base256(b),
                    d == base256(ah) - base256(bh),
            ;
        }
        lemma_base256_unique(ah, bh);
        assert(a =~= ah.push(a[n]));
        assert(b =~= bh.push(b[n]));
    } else {
        assert(a =~= b);
    }
}

// `core::num::FpCategory`, the result of `classify`: an enum with five variants and no fields,
// `#[derive(Copy, Clone, PartialEq, Eq, Debug)]` (core 1.100 `core/src/num/mod.rs:1529-1569`).
// The derived `eq` compares the variants ("When `derive`d on enums, two instances are equal if
// they are the same variant and all fields are equal", `core/src/cmp.rs:107-110`), and the derived
// `clone` of a `Copy` type is a copy (`core/src/clone.rs:82-83`).
#[verifier::external_type_specification]
pub struct ExFpCategory(FpCategory);

#[cfg(verus_keep_ghost)]
impl PartialEqSpecImpl for FpCategory {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &FpCategory) -> bool {
        *self == *other
    }
}

pub assume_specification[ <FpCategory as PartialEq>::eq ](x: &FpCategory, y: &FpCategory) -> (r:
    bool)
    ensures
        r == (*x == *y),
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <FpCategory as Clone>::clone ](x: &FpCategory) -> (r: FpCategory)
    ensures
        r == *x,
    allocates
        0int,
    deallocates
        0,
;

} // verus!
// Casts. `ieee_float_cast` is spec `x as ..`, which the verus macro cannot tell from an integer
// cast when the type is a macro parameter. `$lo`/`$hi` are floats that are exactly representable:
// an `x <= $lo` saturates to the minimum, an `x >= $hi` to the maximum, and every `x` strictly
// between them rounds toward zero to a value of the integer type (where `ieee_cast`,
// `fp.to_sbv`/`fp.to_ubv` in `by(bit_vector)`, is specified). Spec `<=` and `>=` on floats are the
// IEEE comparisons.
macro_rules! float_int_casts {
    ($fN:ty, $iN:ty, $to:ident, $from:ident, $lo:expr, $hi:expr) => {
        verus! {

        pub broadcast axiom fn $to(x: $fN, o: $iN)
            ensures
                #[trigger] float_cast_spec::<$fN, $iN>(x, o) ==> o == (if x.ieee_is_nan() {
                    0
                } else if x <= $lo {
                    <$iN>::MIN
                } else if x >= $hi {
                    <$iN>::MAX
                } else {
                    ieee_float_cast::<$fN, $iN>(x)
                }),
        ;

        pub broadcast axiom fn $from(x: $iN, o: $fN)
            ensures
                #[trigger] float_cast_spec::<$iN, $fN>(x, o)
                    ==> o == ieee_float_cast::<$iN, $fN>(x),
        ;

        } // verus!
    };
}

pub mod f32_casts {
    use super::*;

    float_int_casts!(f32, u8, axiom_to_u8, axiom_from_u8, -1.0f32, 256.0f32);
    float_int_casts!(f32, u16, axiom_to_u16, axiom_from_u16, -1.0f32, 65536.0f32);
    float_int_casts!(f32, u32, axiom_to_u32, axiom_from_u32, -1.0f32, 4294967296.0f32);
    float_int_casts!(f32, u64, axiom_to_u64, axiom_from_u64, -1.0f32, 18446744073709551616.0f32);
    float_int_casts!(f32, i8, axiom_to_i8, axiom_from_i8, -128.0f32, 128.0f32);
    float_int_casts!(f32, i16, axiom_to_i16, axiom_from_i16, -32768.0f32, 32768.0f32);
    float_int_casts!(f32, i32, axiom_to_i32, axiom_from_i32, -2147483648.0f32, 2147483648.0f32);
    float_int_casts!(
        f32,
        i64,
        axiom_to_i64,
        axiom_from_i64,
        -9223372036854775808.0f32,
        9223372036854775808.0f32
    );
    float_int_casts!(
        f32,
        i128,
        axiom_to_i128,
        axiom_from_i128,
        -170141183460469231731687303715884105728.0f32,
        170141183460469231731687303715884105728.0f32
    );

    verus! {

// 2^128 is not an f32: every f32 below +inf is in range of u128.
pub broadcast axiom fn axiom_to_u128(x: f32, o: u128)
    ensures
        #[trigger] float_cast_spec::<f32, u128>(x, o) ==> o == (if x.ieee_is_nan() {
            0
        } else if x <= -1.0f32 {
            u128::MIN
        } else if x.ieee_is_infinite() {
            u128::MAX
        } else {
            x as u128
        }),
;

pub broadcast axiom fn axiom_from_u128(x: u128, o: f32)
    ensures
        #[trigger] float_cast_spec::<u128, f32>(x, o) ==> o == x as f32,
;

pub broadcast axiom fn axiom_to_usize(x: f32, o: usize)
    ensures
        #[trigger] float_cast_spec::<f32, usize>(x, o) ==> {
            &&& x.ieee_is_nan() ==> o == 0
            &&& x <= -1.0f32 ==> o == 0
            &&& usize::BITS == 32 ==> (x >= 4294967296.0f32 ==> o == usize::MAX) && (-1.0f32 < x
                && x < 4294967296.0f32 ==> o == x as usize)
            &&& usize::BITS == 64 ==> (x >= 18446744073709551616.0f32 ==> o == usize::MAX) && (
            -1.0f32 < x && x < 18446744073709551616.0f32 ==> o == x as usize)
        },
;

pub broadcast axiom fn axiom_from_usize(x: usize, o: f32)
    ensures
        #[trigger] float_cast_spec::<usize, f32>(x, o) ==> o == x as f32,
;

pub broadcast axiom fn axiom_to_isize(x: f32, o: isize)
    ensures
        #[trigger] float_cast_spec::<f32, isize>(x, o) ==> {
            &&& x.ieee_is_nan() ==> o == 0
            &&& usize::BITS == 32 ==> (x <= -2147483648.0f32 ==> o == isize::MIN) && (x
                >= 2147483648.0f32 ==> o == isize::MAX) && (-2147483648.0f32 < x && x
                < 2147483648.0f32 ==> o == x as isize)
            &&& usize::BITS == 64 ==> (x <= -9223372036854775808.0f32 ==> o == isize::MIN) && (x
                >= 9223372036854775808.0f32 ==> o == isize::MAX) && (-9223372036854775808.0f32 < x
                && x < 9223372036854775808.0f32 ==> o == x as isize)
        },
;

pub broadcast axiom fn axiom_from_isize(x: isize, o: f32)
    ensures
        #[trigger] float_cast_spec::<isize, f32>(x, o) ==> o == x as f32,
;

// f32 to f64 is exact, f64 to f32 rounds to nearest (ties to even); a NaN becomes some NaN,
// and nothing else does (an f64 too large for f32 becomes an infinity).
pub broadcast axiom fn axiom_to_f64(x: f32, o: f64)
    ensures
        #[trigger] float_cast_spec::<f32, f64>(x, o) ==> o.same_value(x as f64) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast group group_f32_casts {
    axiom_to_u8,
    axiom_from_u8,
    axiom_to_u16,
    axiom_from_u16,
    axiom_to_u32,
    axiom_from_u32,
    axiom_to_u64,
    axiom_from_u64,
    axiom_to_u128,
    axiom_from_u128,
    axiom_to_usize,
    axiom_from_usize,
    axiom_to_i8,
    axiom_from_i8,
    axiom_to_i16,
    axiom_from_i16,
    axiom_to_i32,
    axiom_from_i32,
    axiom_to_i64,
    axiom_from_i64,
    axiom_to_i128,
    axiom_from_i128,
    axiom_to_isize,
    axiom_from_isize,
    axiom_to_f64,
}

} // verus!
}

pub mod f64_casts {
    use super::*;

    float_int_casts!(f64, u8, axiom_to_u8, axiom_from_u8, -1.0f64, 256.0f64);
    float_int_casts!(f64, u16, axiom_to_u16, axiom_from_u16, -1.0f64, 65536.0f64);
    float_int_casts!(f64, u32, axiom_to_u32, axiom_from_u32, -1.0f64, 4294967296.0f64);
    float_int_casts!(f64, u64, axiom_to_u64, axiom_from_u64, -1.0f64, 18446744073709551616.0f64);
    float_int_casts!(
        f64,
        u128,
        axiom_to_u128,
        axiom_from_u128,
        -1.0f64,
        340282366920938463463374607431768211456.0f64
    );
    float_int_casts!(f64, i8, axiom_to_i8, axiom_from_i8, -128.0f64, 128.0f64);
    float_int_casts!(f64, i16, axiom_to_i16, axiom_from_i16, -32768.0f64, 32768.0f64);
    float_int_casts!(f64, i32, axiom_to_i32, axiom_from_i32, -2147483648.0f64, 2147483648.0f64);
    float_int_casts!(
        f64,
        i64,
        axiom_to_i64,
        axiom_from_i64,
        -9223372036854775808.0f64,
        9223372036854775808.0f64
    );
    float_int_casts!(
        f64,
        i128,
        axiom_to_i128,
        axiom_from_i128,
        -170141183460469231731687303715884105728.0f64,
        170141183460469231731687303715884105728.0f64
    );

    verus! {

pub broadcast axiom fn axiom_to_usize(x: f64, o: usize)
    ensures
        #[trigger] float_cast_spec::<f64, usize>(x, o) ==> {
            &&& x.ieee_is_nan() ==> o == 0
            &&& x <= -1.0f64 ==> o == 0
            &&& usize::BITS == 32 ==> (x >= 4294967296.0f64 ==> o == usize::MAX) && (-1.0f64 < x
                && x < 4294967296.0f64 ==> o == x as usize)
            &&& usize::BITS == 64 ==> (x >= 18446744073709551616.0f64 ==> o == usize::MAX) && (
            -1.0f64 < x && x < 18446744073709551616.0f64 ==> o == x as usize)
        },
;

pub broadcast axiom fn axiom_from_usize(x: usize, o: f64)
    ensures
        #[trigger] float_cast_spec::<usize, f64>(x, o) ==> o == x as f64,
;

pub broadcast axiom fn axiom_to_isize(x: f64, o: isize)
    ensures
        #[trigger] float_cast_spec::<f64, isize>(x, o) ==> {
            &&& x.ieee_is_nan() ==> o == 0
            &&& usize::BITS == 32 ==> (x <= -2147483648.0f64 ==> o == isize::MIN) && (x
                >= 2147483648.0f64 ==> o == isize::MAX) && (-2147483648.0f64 < x && x
                < 2147483648.0f64 ==> o == x as isize)
            &&& usize::BITS == 64 ==> (x <= -9223372036854775808.0f64 ==> o == isize::MIN) && (x
                >= 9223372036854775808.0f64 ==> o == isize::MAX) && (-9223372036854775808.0f64 < x
                && x < 9223372036854775808.0f64 ==> o == x as isize)
        },
;

pub broadcast axiom fn axiom_from_isize(x: isize, o: f64)
    ensures
        #[trigger] float_cast_spec::<isize, f64>(x, o) ==> o == x as f64,
;

pub broadcast axiom fn axiom_to_f32(x: f64, o: f32)
    ensures
        #[trigger] float_cast_spec::<f64, f32>(x, o) ==> o.same_value(x as f32) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast group group_f64_casts {
    axiom_to_u8,
    axiom_from_u8,
    axiom_to_u16,
    axiom_from_u16,
    axiom_to_u32,
    axiom_from_u32,
    axiom_to_u64,
    axiom_from_u64,
    axiom_to_u128,
    axiom_from_u128,
    axiom_to_usize,
    axiom_from_usize,
    axiom_to_i8,
    axiom_from_i8,
    axiom_to_i16,
    axiom_from_i16,
    axiom_to_i32,
    axiom_from_i32,
    axiom_to_i64,
    axiom_from_i64,
    axiom_to_i128,
    axiom_from_i128,
    axiom_to_isize,
    axiom_from_isize,
    axiom_to_f32,
}

} // verus!
}

// f16: every finite f16 is at most 65504 in magnitude, so toward the top only +inf saturates for
// u16 and wider, and only the infinities for the signed types from i32 up (65536 and the larger
// bounds are not f16 values); toward the bottom, an unsigned cast gives 0 for every value at most
// -1, as for every float type. The u8, i8 and i16 bounds are exact f16 values, as in
// `float_int_casts!`.
macro_rules! f16_wide_uint_casts {
    ($fN:ty, $iN:ty, $to:ident, $from:ident) => {
        verus! {

        pub broadcast axiom fn $to(x: $fN, o: $iN)
            ensures
                #[trigger] float_cast_spec::<$fN, $iN>(x, o) ==> o == (if x.ieee_is_nan() {
                    0
                } else if x.ieee_le(-1.0f16) {
                    <$iN>::MIN
                } else if x.ieee_is_infinite() {
                    <$iN>::MAX
                } else {
                    ieee_float_cast::<$fN, $iN>(x)
                }),
        ;

        pub broadcast axiom fn $from(x: $iN, o: $fN)
            ensures
                #[trigger] float_cast_spec::<$iN, $fN>(x, o)
                    ==> o == ieee_float_cast::<$iN, $fN>(x),
        ;

        } // verus!
    };
}

macro_rules! f16_wide_sint_casts {
    ($fN:ty, $iN:ty, $to:ident, $from:ident) => {
        verus! {

        pub broadcast axiom fn $to(x: $fN, o: $iN)
            ensures
                #[trigger] float_cast_spec::<$fN, $iN>(x, o) ==> o == (if x.ieee_is_nan() {
                    0
                } else if x.ieee_is_infinite() && x.ieee_is_negative() {
                    <$iN>::MIN
                } else if x.ieee_is_infinite() {
                    <$iN>::MAX
                } else {
                    ieee_float_cast::<$fN, $iN>(x)
                }),
        ;

        pub broadcast axiom fn $from(x: $iN, o: $fN)
            ensures
                #[trigger] float_cast_spec::<$iN, $fN>(x, o)
                    ==> o == ieee_float_cast::<$iN, $fN>(x),
        ;

        } // verus!
    };
}

#[cfg(verus_keep_ghost)]
pub mod f16_casts {
    use super::*;

    float_int_casts!(f16, u8, axiom_to_u8, axiom_from_u8, -1.0f16, 256.0f16);
    float_int_casts!(f16, i8, axiom_to_i8, axiom_from_i8, -128.0f16, 128.0f16);
    float_int_casts!(f16, i16, axiom_to_i16, axiom_from_i16, -32768.0f16, 32768.0f16);
    f16_wide_uint_casts!(f16, u16, axiom_to_u16, axiom_from_u16);
    f16_wide_uint_casts!(f16, u32, axiom_to_u32, axiom_from_u32);
    f16_wide_uint_casts!(f16, u64, axiom_to_u64, axiom_from_u64);
    f16_wide_uint_casts!(f16, u128, axiom_to_u128, axiom_from_u128);
    f16_wide_uint_casts!(f16, usize, axiom_to_usize, axiom_from_usize);
    f16_wide_sint_casts!(f16, i32, axiom_to_i32, axiom_from_i32);
    f16_wide_sint_casts!(f16, i64, axiom_to_i64, axiom_from_i64);
    f16_wide_sint_casts!(f16, i128, axiom_to_i128, axiom_from_i128);
    f16_wide_sint_casts!(f16, isize, axiom_to_isize, axiom_from_isize);

    verus! {

// f16 to f32 and f64 is exact; f32 and f64 to f16 round to nearest (ties to even). A NaN
// becomes some NaN, and nothing else does.
pub broadcast axiom fn axiom_to_f32(x: f16, o: f32)
    ensures
        #[trigger] float_cast_spec::<f16, f32>(x, o) ==> o.same_value(x as f32) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast axiom fn axiom_to_f64(x: f16, o: f64)
    ensures
        #[trigger] float_cast_spec::<f16, f64>(x, o) ==> o.same_value(x as f64) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast axiom fn axiom_from_f32(x: f32, o: f16)
    ensures
        #[trigger] float_cast_spec::<f32, f16>(x, o) ==> o.same_value(x as f16) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast axiom fn axiom_from_f64(x: f64, o: f16)
    ensures
        #[trigger] float_cast_spec::<f64, f16>(x, o) ==> o.same_value(x as f16) && o.is_nan_spec()
            == x.is_nan_spec(),
;

pub broadcast group group_f16_casts {
    axiom_to_u8,
    axiom_from_u8,
    axiom_to_i8,
    axiom_from_i8,
    axiom_to_i16,
    axiom_from_i16,
    axiom_to_u16,
    axiom_from_u16,
    axiom_to_u32,
    axiom_from_u32,
    axiom_to_u64,
    axiom_from_u64,
    axiom_to_u128,
    axiom_from_u128,
    axiom_to_usize,
    axiom_from_usize,
    axiom_to_i32,
    axiom_from_i32,
    axiom_to_i64,
    axiom_from_i64,
    axiom_to_i128,
    axiom_from_i128,
    axiom_to_isize,
    axiom_from_isize,
    axiom_to_f32,
    axiom_to_f64,
    axiom_from_f32,
    axiom_from_f64,
}

} // verus!
}

verus! {

pub broadcast group group_float_exec {
    f32_exec::group_float_exec_ops,
    f64_exec::group_float_exec_ops,
    f32_ref_ops::group_float_ref_ops,
    f64_ref_ops::group_float_ref_ops,
    f32_casts::group_f32_casts,
    f64_casts::group_f64_casts,
    #[cfg(verus_keep_ghost)]
    f16_exec::group_float_exec_ops,
    #[cfg(verus_keep_ghost)]
    f16_ref_ops::group_float_ref_ops,
    #[cfg(verus_keep_ghost)]
    f16_casts::group_f16_casts,
}

} // verus!
// ---------------------------------------------------------------------------------------------
// The methods whose precision Rust does not specify: callable, with no value
// ---------------------------------------------------------------------------------------------
// Rust 1.100 documents each method below under "# Unspecified precision": "The precision of this
// function is non-deterministic. This means it varies by platform, Rust version, and can even
// differ within the same execution from one invocation to the next." (std/src/num/f64.rs:311-314,
// and the same words at each of the others). So no specification here says anything about a
// result. A call returns a value of its own, which is not a function of the arguments: two calls
// of `x.exp()` need not agree, and `x.sin()` need not lie in [-1, 1]. To learn something about a
// result, test it at run time (`if r >= -1.0 && r <= 1.0 { .. }`).
//
// The specifications assume only what the implementations show:
// * no invariant is opened and nothing unwinds: each method is a `#[rustc_nounwind]` intrinsic,
//   a C function declared in an `unsafe extern "C"` block (std's `sys/cmath.rs`, core's
//   `num/imp/libm.rs`), or float arithmetic on those;
// * no call into an allocator: the Rust code makes none, and the C math functions are assumed not
//   to call Rust's allocator either.
macro_rules! unspecified_precision_specs {
    ($fN:ty, $cfg:meta, unary: $($u:ident)*) => {
        verus! { $(
            #[cfg($cfg)]
            pub assume_specification[ <$fN>::$u ](x: $fN) -> $fN
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        )* } // verus!
    };
    ($fN:ty, $cfg:meta, binary: $($b:ident)*) => {
        verus! { $(
            #[cfg($cfg)]
            pub assume_specification[ <$fN>::$b ](x: $fN, y: $fN) -> $fN
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        )* } // verus!
    };
    ($fN:ty, $cfg:meta, powi) => {
        verus! {
            #[cfg($cfg)]
            pub assume_specification[ <$fN>::powi ](x: $fN, n: i32) -> $fN
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        } // verus!
    };
    ($fN:ty, $cfg:meta, sin_cos) => {
        verus! {
            #[cfg($cfg)]
            pub assume_specification[ <$fN>::sin_cos ](x: $fN) -> ($fN, $fN)
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        } // verus!
    };
    ($fN:ty, $cfg:meta, ln_gamma) => {
        verus! {
            #[cfg($cfg)]
            pub assume_specification[ <$fN>::ln_gamma ](x: $fN) -> ($fN, i32)
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        } // verus!
    };
    // deprecated since Rust 1.10, but still a std method with unspecified precision
    ($fN:ty, $cfg:meta, abs_sub) => {
        verus! {
            #[cfg($cfg)]
            #[allow(deprecated)]
            pub assume_specification[ <$fN>::abs_sub ](x: $fN, y: $fN) -> $fN
                opens_invariants none
                no_unwind
                allocates
                    0int,
                deallocates
                    0,
            ;
        } // verus!
    };
}

// f32 and f64: all in std except `to_degrees` and `to_radians` (core). `gamma` and `ln_gamma`
// are unstable (`float_gamma`), and so are `erf` and `erfc` (`float_erf`).
macro_rules! unspecified_precision_std_specs {
    ($fN:ty, $mod:ident) => {
        pub mod $mod {
            use super::*;

            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), unary:
                exp exp2 ln log2 log10 cbrt sin cos tan asin acos atan exp_m1 ln_1p sinh cosh tanh
                asinh acosh atanh gamma erf erfc);
            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), binary:
                powf log hypot atan2);
            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), powi);
            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), sin_cos);
            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), ln_gamma);
            unspecified_precision_specs!($fN, all(feature = "std", not(verus_verify_core)), abs_sub);
            unspecified_precision_specs!($fN, not(verus_verify_core), unary: to_degrees to_radians);
        }
    };
}

unspecified_precision_std_specs!(f32, f32_unspecified_precision);
unspecified_precision_std_specs!(f64, f64_unspecified_precision);

// f16 (unstable `f16`): `powi`, `cbrt`, `to_degrees` and `to_radians` are in core, the others in
// std. f16 has no `abs_sub`.
#[cfg(verus_keep_ghost)]
pub mod f16_unspecified_precision {
    use super::*;

    unspecified_precision_specs!(f16, all(feature = "std", not(verus_verify_core)), unary:
        exp exp2 ln log2 log10 sin cos tan asin acos atan exp_m1 ln_1p sinh cosh tanh asinh acosh
        atanh gamma erf erfc);
    unspecified_precision_specs!(f16, all(feature = "std", not(verus_verify_core)), binary:
        powf log hypot atan2);
    unspecified_precision_specs!(f16, all(feature = "std", not(verus_verify_core)), sin_cos);
    unspecified_precision_specs!(f16, all(feature = "std", not(verus_verify_core)), ln_gamma);
    unspecified_precision_specs!(f16, not(verus_verify_core), powi);
    unspecified_precision_specs!(f16, not(verus_verify_core), unary: cbrt to_degrees to_radians);
}
