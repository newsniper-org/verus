//! fork (fip+float): a generic model of IEEE 754 binary floating point (spec only).
//!
//! `GenericFloat<EXPONENT, MANTISSA>` is a value of the binary format with `EXPONENT` exponent
//! bits and `MANTISSA` stored mantissa bits (f16: 5, 10; bfloat16: 8, 7; f32: 8, 23; f64: 11,
//! 52), as its bit pattern. On it: the fields, the classification, the real `value()` of a
//! finite value, the three equalities, the comparisons, `round_real(r, rm)` (a real rounded to the
//! format in one of the five IEEE rounding modes), and the operations `add`, `sub`, `mul`, `div`,
//! `mul_add`, `sqrt`, `rem` (truncated), `round_to_integral`, `from_int` and `convert` (to another
//! format), each with a rounding mode. NaN results are one quiet NaN; relate them only up to
//! `same_value`.
//!
//! `Float<E, M>` maps a type to its format: f16, f32, f64, `core::num::f16b` and GenericFloat
//! itself, by the bits.
//!
//! Proved here, with no trust:
//! * `lemma_f16_model`, `lemma_f32_model`, `lemma_f64_model`, `lemma_f16b_model`: the model's
//!   classification, equalities, comparisons and negation are the builtin `ieee_*`;
//! * `lemma_compare_ieee`: the comparisons on every pair of bit patterns, in three classes: with a
//!   NaN all are false, between finite values they are those of the values, and -inf and +inf are
//!   below and above every other value;
//! * `lemma_round_real_rne`, `lemma_round_real_nearest`: `round_real` with `NearestTiesToEven`
//!   is IEEE's rounding to nearest (no finite float is nearer; ties to an even significand;
//!   +inf exactly from the overflow threshold);
//! * `lemma_round_representable`: a representable value rounds to itself, in every mode;
//! * `lemma_convert_widening`: a widening conversion is exact and does not depend on the mode;
//!   `lemma_f16b_widen_is_convert`: bfloat16's widening to f32 is that conversion;
//! * `lemma_round_sqrt`: `round_sqrt`, which needs no real square root, is the square root
//!   rounded once; `lemma_sqrt_ieee`: `sqrt` on every bit pattern, in five classes, is IEEE's
//!   squareRoot;
//! * `lemma_round_int`, `lemma_round_nonneg_to_int`: the integer each rounding mode gives (floor,
//!   ceil, toward zero, nearest with ties away from zero or to even);
//!   `lemma_round_to_integral_ieee`: `round_to_integral` on every bit pattern, in five classes, is
//!   IEEE's roundToIntegral (that integer, with the operand's sign).
//!
//! Trusted, and only when called: `f16_axioms::axiom_add` and the others say that the builtin
//! ieee operations of f16, f32 and f64 (which round to nearest, ties to even) are the model's;
//! `axiom_sqrt` says the same of the executable `sqrt` (Rust documents it as IEEE's squareRoot),
//! and `f32_axioms::axiom_mul_add`/`f64_axioms::axiom_mul_add` of the executable `mul_add` (IEEE's
//! fusedMultiplyAdd; f16 has none yet).
#![allow(unused_imports)]
use super::arithmetic::div_mod::*;
use super::arithmetic::power2::*;
use super::float::*;
use super::prelude::*;
use super::std_specs::bfloat::*;

verus! {

// ---------------------------------------------------------------------------------------------
// Powers of two as reals, and floor(log2) of a positive real
// ---------------------------------------------------------------------------------------------
/// 2^e as a real, for any integer e.
pub open spec fn pow2r(e: int) -> real {
    if e >= 0 {
        pow2(e as nat) as real
    } else {
        1real / (pow2((-e) as nat) as real)
    }
}

/// floor(log2(n)) for an integer n >= 1 (0 below that).
pub open spec fn ilog2_int(n: int) -> int
    decreases n,
{
    if n < 2 {
        0
    } else {
        1 + ilog2_int(n / 2)
    }
}

/// floor(log2(x)) for a real x > 0: the e with 2^e <= x < 2^(e+1) (lemma_ilog2r).
pub open spec fn ilog2r(x: real) -> int {
    if x >= 1real {
        ilog2_int(x.floor())
    } else {
        let k = ilog2_int((1real / x).floor());
        if pow2r(-k) == x {
            -k
        } else {
            -(k + 1)
        }
    }
}

pub proof fn lemma_ilog2_int(n: int)
    requires
        n >= 1,
    ensures
        ilog2_int(n) >= 0,
        pow2(ilog2_int(n) as nat) <= n < pow2((ilog2_int(n) + 1) as nat),
    decreases n,
{
    reveal(pow2);
    if n < 2 {
        lemma2_to64();
    } else {
        lemma_ilog2_int(n / 2);
        let k = ilog2_int(n / 2);
        lemma_pow2_unfold((k + 1) as nat);
        lemma_pow2_unfold((k + 2) as nat);
    }
}

pub proof fn lemma_pow2r_neg(k: int)
    requires
        k >= 0,
    ensures
        pow2r(-k) == 1real / (pow2(k as nat) as real),
        pow2(k as nat) > 0,
{
    lemma_pow2_pos(k as nat);
    if k == 0 {
        lemma2_to64();
        assert(1real / 1real == 1real);
    } else {
        assert(-(-k) == k);
    }
}

pub proof fn lemma_ilog2r(x: real)
    requires
        x > 0real,
    ensures
        pow2r(ilog2r(x)) <= x,
        x < 2real * pow2r(ilog2r(x)),
{
    if x >= 1real {
        let n = x.floor();
        lemma_ilog2_int(n);
        let k = ilog2_int(n);
        lemma_pow2_unfold((k + 1) as nat);
        assert((n as real) <= x && x < (n + 1) as real);
        assert(n + 1 <= pow2((k + 1) as nat));
    } else {
        let y = 1real / x;
        assert(y > 1real) by (nonlinear_arith)
            requires
                0real < x < 1real,
                y == 1real / x,
        ;
        let n = y.floor();
        lemma_ilog2_int(n);
        let k = ilog2_int(n);
        lemma_pow2_unfold((k + 1) as nat);
        let p = pow2(k as nat) as real;
        lemma_pow2r_neg(k);
        lemma_pow2r_neg(k + 1);
        assert(p <= y && y < 2real * p);
        assert(1real / (2real * p) < x && x <= 1real / p) by (nonlinear_arith)
            requires
                p > 0real,
                p <= y,
                y < 2real * p,
                y == 1real / x,
                x > 0real,
        ;
        if pow2r(-k) == x {
            assert(x < 2real * (1real / p)) by (nonlinear_arith)
                requires
                    p > 0real,
                    x == 1real / p,
            ;
        } else {
            assert(2real * (1real / (2real * p)) == 1real / p) by (nonlinear_arith)
                requires
                    p > 0real,
            ;
        }
    }
}

pub proof fn lemma_pow2r_pos(e: int)
    ensures
        pow2r(e) > 0real,
{
    if e >= 0 {
        lemma_pow2_pos(e as nat);
    } else {
        lemma_pow2r_neg(-e);
        let p = pow2((-e) as nat) as real;
        assert(1real / p > 0real) by (nonlinear_arith)
            requires
                p > 0real,
        ;
    }
}

/// pow2r(e + 1) == 2 * pow2r(e).
pub proof fn lemma_pow2r_succ(e: int)
    ensures
        pow2r(e + 1) == 2real * pow2r(e),
{
    if e >= 0 {
        lemma_pow2_unfold((e + 1) as nat);
    } else {
        lemma_pow2r_neg(-e);
        lemma_pow2r_neg(-(e + 1));
        lemma_pow2_unfold((-e) as nat);
        let k = -(e + 1);
        assert(pow2((k + 1) as nat) == 2 * pow2(k as nat));
        let p = pow2(k as nat) as real;
        assert(p > 0real);
        if k == 0 {
            lemma2_to64();
            assert(pow2r(e + 1) == 1real);
            assert(pow2r(e) == 1real / 2real);
        } else {
            assert(pow2r(e + 1) == 1real / p);
        }
        assert(1real / p == 2real * (1real / (2real * p))) by (nonlinear_arith)
            requires
                p > 0real,
        ;
    }
}

/// pow2r(a) <= pow2r(b) for a <= b.
pub proof fn lemma_pow2r_monotone(a: int, b: int)
    requires
        a <= b,
    ensures
        pow2r(a) <= pow2r(b),
    decreases b - a,
{
    if a < b {
        lemma_pow2r_monotone(a, b - 1);
        lemma_pow2r_succ(b - 1);
        lemma_pow2r_pos(b - 1);
    }
}

/// The e of lemma_ilog2r is the only one.
pub proof fn lemma_ilog2r_unique(x: real, e: int)
    requires
        pow2r(e) <= x,
        x < 2real * pow2r(e),
    ensures
        ilog2r(x) == e,
{
    lemma_pow2r_pos(e);
    let k = ilog2r(x);
    lemma_ilog2r(x);
    if k < e {
        lemma_pow2r_succ(k);
        lemma_pow2r_monotone(k + 1, e);
    } else if k > e {
        lemma_pow2r_succ(e);
        lemma_pow2r_monotone(e + 1, k);
    }
}

/// floor(sqrt(n)) for an integer n >= 0 (0 below that), digit by digit.
pub open spec fn isqrt_int(n: int) -> int
    decreases n,
{
    if n < 2 {
        if n < 0 {
            0
        } else {
            n
        }
    } else {
        let r = 2 * isqrt_int(n / 4);
        if (r + 1) * (r + 1) <= n {
            r + 1
        } else {
            r
        }
    }
}

pub proof fn lemma_isqrt_int(n: int)
    requires
        n >= 0,
    ensures
        isqrt_int(n) >= 0,
        isqrt_int(n) * isqrt_int(n) <= n < (isqrt_int(n) + 1) * (isqrt_int(n) + 1),
    decreases n,
{
    if n >= 2 {
        let h = n / 4;
        lemma_isqrt_int(h);
        let t = isqrt_int(h);
        let r = 2 * t;
        assert(r * r <= n && n < (r + 2) * (r + 2)) by (nonlinear_arith)
            requires
                h == n / 4,
                n >= 2,
                t >= 0,
                t * t <= h,
                h < (t + 1) * (t + 1),
                r == 2 * t,
        ;
        let f = isqrt_int(n);
        if (r + 1) * (r + 1) <= n {
            assert(f == r + 1);
            assert(f * f <= n < (f + 1) * (f + 1)) by (nonlinear_arith)
                requires
                    f == r + 1,
                    (r + 1) * (r + 1) <= n,
                    n < (r + 2) * (r + 2),
            ;
        } else {
            assert(f == r);
            assert(f * f <= n < (f + 1) * (f + 1)) by (nonlinear_arith)
                requires
                    f == r,
                    r * r <= n,
                    n < (r + 1) * (r + 1),
            ;
        }
        assert(t >= 0 && f >= 0);
    } else {
        let f = isqrt_int(n);
        assert(f == n);
        assert(f * f <= n < (f + 1) * (f + 1)) by (nonlinear_arith)
            requires
                f == n,
                0 <= n < 2,
        ;
    }
}

/// floor(sqrt(w)) for a real w >= 0.
pub open spec fn isqrt_real(w: real) -> int {
    isqrt_int(w.floor())
}

pub proof fn lemma_isqrt_real(w: real)
    requires
        w >= 0real,
    ensures
        isqrt_real(w) >= 0,
        ((isqrt_real(w) * isqrt_real(w)) as real) <= w,
        w < ((isqrt_real(w) + 1) * (isqrt_real(w) + 1)) as real,
{
    let n = w.floor();
    assert(n >= 0);
    lemma_isqrt_int(n);
    let f = isqrt_int(n);
    assert((n as real) <= w && w < (n + 1) as real);
    assert(n + 1 <= (f + 1) * (f + 1));
}

// ---------------------------------------------------------------------------------------------
// Rounding modes
// ---------------------------------------------------------------------------------------------
/// The IEEE 754 rounding-direction attributes (roundTiesToEven, roundTiesToAway,
/// roundTowardPositive, roundTowardNegative, roundTowardZero).
pub enum RoundingMode {
    NearestTiesToEven,
    NearestTiesToAway,
    TowardPositive,
    TowardNegative,
    TowardZero,
}

impl RoundingMode {
    /// The mode that rounds -x as this mode rounds x (the directed modes swap).
    pub open spec fn neg(self) -> RoundingMode {
        match self {
            RoundingMode::TowardPositive => RoundingMode::TowardNegative,
            RoundingMode::TowardNegative => RoundingMode::TowardPositive,
            _ => self,
        }
    }
}

/// Round a real s >= 0 to an integer, for a value whose sign is `negative` (the directed modes
/// depend on it).
pub open spec fn round_nonneg_to_int(s: real, rm: RoundingMode, negative: bool) -> int {
    let f = s.floor();
    let fr = s - f as real;
    match rm {
        RoundingMode::TowardZero => f,
        RoundingMode::TowardPositive => if negative || fr == 0real {
            f
        } else {
            f + 1
        },
        RoundingMode::TowardNegative => if !negative || fr == 0real {
            f
        } else {
            f + 1
        },
        RoundingMode::NearestTiesToAway => if fr < 0.5real {
            f
        } else {
            f + 1
        },
        RoundingMode::NearestTiesToEven => if fr < 0.5real {
            f
        } else if fr > 0.5real {
            f + 1
        } else if f % 2 == 0 {
            f
        } else {
            f + 1
        },
    }
}

/// A real v rounded to an integer by rm: the integer that IEEE roundToIntegral gives for a value
/// v (lemma_round_int says which one it is in each mode).
pub open spec fn round_int(v: real, rm: RoundingMode) -> int {
    if v < 0real {
        -round_nonneg_to_int(0real - v, rm, true)
    } else {
        round_nonneg_to_int(v, rm, false)
    }
}

// ---------------------------------------------------------------------------------------------
// GenericFloat
// ---------------------------------------------------------------------------------------------
/// An IEEE 754 binary floating-point format with `EXPONENT` exponent bits and `MANTISSA` stored
/// mantissa bits (f16: 5, 10; bfloat16: 8, 7; f32: 8, 23; f64: 11, 52), as a value: its bit
/// pattern, sign bit first. Spec only.
pub ghost struct GenericFloat<const EXPONENT: usize, const MANTISSA: usize> {
    pub bits: u128,
}

impl<const EXPONENT: usize, const MANTISSA: usize> GenericFloat<EXPONENT, MANTISSA> {
    // --- the format ---
    /// Exponent bits E.
    pub open spec fn exponent_bits() -> int {
        EXPONENT as int
    }

    /// Stored mantissa bits M (without the hidden bit).
    pub open spec fn mantissa_bits() -> int {
        MANTISSA as int
    }

    /// M + 1: Rust's `MANTISSA_DIGITS`, SMT-LIB's `sb`.
    pub open spec fn precision() -> int {
        MANTISSA as int + 1
    }

    pub open spec fn total_bits() -> int {
        1 + EXPONENT as int + MANTISSA as int
    }

    /// 2^(E-1) - 1.
    pub open spec fn bias() -> int {
        pow2((EXPONENT as int - 1) as nat) - 1
    }

    /// The largest exponent of a finite value (IEEE emax; Rust's MAX_EXP is emax + 1).
    pub open spec fn emax() -> int {
        Self::bias()
    }

    /// The smallest exponent of a normal value (IEEE emin; Rust's MIN_EXP is emin + 1).
    pub open spec fn emin() -> int {
        1 - Self::bias()
    }

    /// The biased exponent of the infinities and NaNs (all ones).
    pub open spec fn max_biased_exponent() -> int {
        pow2(EXPONENT as nat) - 1
    }

    /// The exponent of the unit in the last place of the subnormals: emin - M.
    pub open spec fn min_quantum() -> int {
        Self::emin() - MANTISSA as int
    }

    /// The formats this model covers. M <= emax holds in every IEEE format (f16: 10 <= 15,
    /// bfloat16: 7 <= 127, f32: 23 <= 127, f64: 52 <= 1023); with it every integer of magnitude at
    /// most 2^M is a finite value, so `round_to_integral` is exact (lemma_round_to_integral_ieee).
    pub open spec fn wf_format() -> bool {
        &&& 2 <= EXPONENT
        &&& 1 <= MANTISSA
        &&& 1 + EXPONENT + MANTISSA <= 128
        &&& MANTISSA as int <= Self::emax()
    }

    pub open spec fn wf(self) -> bool {
        Self::wf_format() && (self.bits as int) < pow2(Self::total_bits() as nat)
    }

    // --- fields ---
    pub open spec fn mantissa_field(self) -> int {
        self.bits as int % pow2(MANTISSA as nat) as int
    }

    pub open spec fn biased_exponent(self) -> int {
        (self.bits as int / pow2(MANTISSA as nat) as int) % pow2(EXPONENT as nat) as int
    }

    /// The sign bit (also of a zero or a NaN).
    pub open spec fn sign_bit(self) -> bool {
        (self.bits as int / pow2((EXPONENT + MANTISSA) as nat) as int) % 2 == 1
    }

    pub open spec fn from_fields(sign: bool, biased_exponent: int, mantissa: int) -> Self {
        GenericFloat {
            bits: ((if sign {
                pow2((EXPONENT + MANTISSA) as nat) as int
            } else {
                0
            }) + biased_exponent * pow2(MANTISSA as nat) + mantissa) as u128,
        }
    }

    // --- classification (as SMT-LIB's fp.isNaN, fp.isInfinite, ..) ---
    pub open spec fn is_nan(self) -> bool {
        self.biased_exponent() == Self::max_biased_exponent() && self.mantissa_field() != 0
    }

    pub open spec fn is_infinite(self) -> bool {
        self.biased_exponent() == Self::max_biased_exponent() && self.mantissa_field() == 0
    }

    pub open spec fn is_finite(self) -> bool {
        self.biased_exponent() < Self::max_biased_exponent()
    }

    pub open spec fn is_zero(self) -> bool {
        self.biased_exponent() == 0 && self.mantissa_field() == 0
    }

    pub open spec fn is_subnormal(self) -> bool {
        self.biased_exponent() == 0 && self.mantissa_field() != 0
    }

    pub open spec fn is_normal(self) -> bool {
        0 < self.biased_exponent() < Self::max_biased_exponent()
    }

    /// SMT-LIB's fp.isNegative: false on a NaN, true on -0.
    pub open spec fn is_negative(self) -> bool {
        !self.is_nan() && self.sign_bit()
    }

    /// SMT-LIB's fp.isPositive: false on a NaN, true on +0.
    pub open spec fn is_positive(self) -> bool {
        !self.is_nan() && !self.sign_bit()
    }

    // --- the value of a finite float ---
    /// The integer significand: the mantissa field, with the hidden bit for a normal value.
    pub open spec fn significand(self) -> int {
        if self.biased_exponent() == 0 {
            self.mantissa_field()
        } else {
            pow2(MANTISSA as nat) + self.mantissa_field()
        }
    }

    /// The exponent of the unit in the last place: the value is significand * 2^quantum.
    pub open spec fn quantum(self) -> int {
        (if self.biased_exponent() == 0 {
            1
        } else {
            self.biased_exponent()
        }) - Self::bias() - MANTISSA as int
    }

    /// The real value of a finite float (both zeros are 0).
    pub open spec fn value(self) -> real {
        let v = self.significand() as real * pow2r(self.quantum());
        if self.sign_bit() {
            0real - v
        } else {
            v
        }
    }

    // --- the three equalities and the comparisons ---
    /// The same bit pattern (spec `==`).
    pub open spec fn bits_eq(self, other: Self) -> bool {
        self.bits == other.bits
    }

    /// The same bit pattern, or both NaN.
    pub open spec fn same_value(self, other: Self) -> bool {
        self.bits_eq(other) || (self.is_nan() && other.is_nan())
    }

    /// IEEE `==`: neither is a NaN, and the same bits or both zero.
    pub open spec fn ieee_eq(self, other: Self) -> bool {
        !self.is_nan() && !other.is_nan() && (self.bits == other.bits || (self.is_zero()
            && other.is_zero()))
    }

    /// The magnitude bits (the bits without the sign bit), which order non-NaN values of one sign.
    pub open spec fn magnitude(self) -> int {
        self.bits as int % pow2((EXPONENT + MANTISSA) as nat) as int
    }

    /// IEEE `<`: neither is a NaN, not both zero, and by sign, then by magnitude.
    pub open spec fn ieee_lt(self, other: Self) -> bool {
        &&& !self.is_nan()
        &&& !other.is_nan()
        &&& !(self.is_zero() && other.is_zero())
        &&& {
            ||| (!self.sign_bit() && !other.sign_bit() && self.magnitude() < other.magnitude())
            ||| (self.sign_bit() && other.sign_bit() && self.magnitude() > other.magnitude())
            ||| (self.sign_bit() && !other.sign_bit())
        }
    }

    pub open spec fn ieee_le(self, other: Self) -> bool {
        self.ieee_lt(other) || self.ieee_eq(other)
    }

    /// IEEE `>`: `other < self`.
    pub open spec fn ieee_gt(self, other: Self) -> bool {
        other.ieee_lt(self)
    }

    /// IEEE `>=`: `other <= self`.
    pub open spec fn ieee_ge(self, other: Self) -> bool {
        other.ieee_le(self)
    }

    // --- special values ---
    pub open spec fn zero(negative: bool) -> Self {
        Self::from_fields(negative, 0, 0)
    }

    pub open spec fn infinity(negative: bool) -> Self {
        Self::from_fields(negative, Self::max_biased_exponent(), 0)
    }

    /// The largest finite magnitude, with a sign.
    pub open spec fn max_finite(negative: bool) -> Self {
        Self::from_fields(negative, Self::max_biased_exponent() - 1, pow2(MANTISSA as nat) - 1)
    }

    /// A quiet NaN (results that are NaN are specified only up to `same_value`).
    pub open spec fn nan() -> Self {
        Self::from_fields(false, Self::max_biased_exponent(), pow2((MANTISSA - 1) as nat) as int)
    }

    /// The sign bit flipped (IEEE negate), also of a NaN.
    pub open spec fn neg(self) -> Self {
        Self::from_fields(!self.sign_bit(), self.biased_exponent(), self.mantissa_field())
    }

    pub open spec fn abs(self) -> Self {
        Self::from_fields(false, self.biased_exponent(), self.mantissa_field())
    }

    // --- rounding a real ---
    /// The result of rounding the integer significand n at quantum q (n * 2^q, n >= 0) of a value
    /// with the given sign: the carry into the next binade, the overflow, and the encoding.
    pub open spec fn encode(negative: bool, n: int, q: int, rm: RoundingMode) -> Self {
        let (n, q) = if n == pow2((MANTISSA + 1) as nat) {
            (pow2(MANTISSA as nat) as int, q + 1)
        } else {
            (n, q)
        };
        if n == 0 {
            Self::zero(negative)
        } else if n < pow2(MANTISSA as nat) {
            // subnormal (q is the minimum quantum)
            Self::from_fields(negative, 0, n)
        } else {
            let be = q + Self::bias() + MANTISSA as int;
            if be >= Self::max_biased_exponent() {
                Self::overflow(negative, rm)
            } else {
                Self::from_fields(negative, be, n - pow2(MANTISSA as nat))
            }
        }
    }

    /// IEEE 754's result of an overflow: an infinity, or the largest finite value of the sign for
    /// the modes that round toward zero.
    pub open spec fn overflow(negative: bool, rm: RoundingMode) -> Self {
        match rm {
            RoundingMode::NearestTiesToEven | RoundingMode::NearestTiesToAway => Self::infinity(
                negative,
            ),
            RoundingMode::TowardZero => Self::max_finite(negative),
            RoundingMode::TowardPositive => if negative {
                Self::max_finite(true)
            } else {
                Self::infinity(false)
            },
            RoundingMode::TowardNegative => if negative {
                Self::infinity(true)
            } else {
                Self::max_finite(false)
            },
        }
    }

    /// The real r rounded to this format by rm (IEEE 754 §4.3; overflow §7.4). A zero r gives +0
    /// (the operations choose the sign of an exact zero); a nonzero r that rounds to zero keeps
    /// its sign.
    pub open spec fn round_real(r: real, rm: RoundingMode) -> Self {
        if r == 0real {
            Self::zero(false)
        } else {
            let negative = r < 0real;
            let a = if negative {
                0real - r
            } else {
                r
            };
            let e = ilog2r(a);
            let q = if e - (MANTISSA as int) < Self::min_quantum() {
                Self::min_quantum()
            } else {
                e - MANTISSA as int
            };
            let n = round_nonneg_to_int(a * pow2r(-q), rm, negative);
            Self::encode(negative, n, q, rm)
        }
    }

    /// The quantum `round_real` rounds a nonzero real of magnitude a at: the binade's, or the
    /// subnormals' for a magnitude below the normal range.
    pub open spec fn round_quantum(a: real) -> int {
        let e = ilog2r(a);
        if e - (MANTISSA as int) < Self::min_quantum() {
            Self::min_quantum()
        } else {
            e - MANTISSA as int
        }
    }

    /// The magnitude from which rounding to nearest overflows (IEEE 754 §4.3.1): the largest
    /// finite value plus half its ulp, 2^emax * (2 - 2^-(M+1)).
    pub open spec fn overflow_threshold() -> real {
        pow2r(Self::emax() + 1) - pow2r(Self::emax() - MANTISSA as int - 1)
    }

    /// The square root of a real v > 0 rounded to this format by rm, without a real square root:
    /// rounding only compares the root with format values and midpoints, and for nonnegative a,
    /// a <= sqrt(v) exactly when a * a <= v. The root's binade is floor(ilog2r(v) / 2); scaled by
    /// 2^-q it is sqrt(w), w = v * 2^(-2q), whose integer part is isqrt_real(w).
    pub open spec fn round_sqrt(v: real, rm: RoundingMode) -> Self {
        let es = ilog2r(v) / 2;
        let q = if es - (MANTISSA as int) < Self::min_quantum() {
            Self::min_quantum()
        } else {
            es - MANTISSA as int
        };
        let w = v * pow2r(-2 * q);
        let f = isqrt_real(w);
        let exact = ((f * f) as real) == w;
        // sqrt(w) vs f + 1/2: w vs (f + 1/2)^2 = f^2 + f + 1/4
        let half = (f * f + f) as real + 0.25real;
        let n = match rm {
            RoundingMode::TowardZero | RoundingMode::TowardNegative => f,
            RoundingMode::TowardPositive => if exact {
                f
            } else {
                f + 1
            },
            RoundingMode::NearestTiesToAway => if w < half {
                f
            } else {
                f + 1
            },
            RoundingMode::NearestTiesToEven => if w < half {
                f
            } else if w > half {
                f + 1
            } else if f % 2 == 0 {
                f
            } else {
                f + 1
            },
        };
        Self::encode(false, n, q, rm)
    }

    // --- operations (arguments wf; NaN results are `nan()`, specified up to same_value) ---
    /// The sign of an exact zero sum x + y (IEEE 754 §6.3): the common sign of two zeros of the
    /// same sign; otherwise -0 only when rounding toward negative.
    pub open spec fn zero_sum_sign(x_negative: bool, y_negative: bool, rm: RoundingMode) -> bool {
        if x_negative == y_negative {
            x_negative
        } else {
            rm == RoundingMode::TowardNegative
        }
    }

    pub open spec fn add(self, other: Self, rm: RoundingMode) -> Self {
        if self.is_nan() || other.is_nan() {
            Self::nan()
        } else if self.is_infinite() && other.is_infinite() {
            if self.sign_bit() == other.sign_bit() {
                self
            } else {
                Self::nan()
            }
        } else if self.is_infinite() {
            self
        } else if other.is_infinite() {
            other
        } else {
            let s = self.value() + other.value();
            if s == 0real {
                Self::zero(
                    if self.is_zero() && other.is_zero() {
                        Self::zero_sum_sign(self.sign_bit(), other.sign_bit(), rm)
                    } else {
                        rm == RoundingMode::TowardNegative
                    },
                )
            } else {
                Self::round_real(s, rm)
            }
        }
    }

    pub open spec fn sub(self, other: Self, rm: RoundingMode) -> Self {
        self.add(other.neg(), rm)
    }

    pub open spec fn mul(self, other: Self, rm: RoundingMode) -> Self {
        let negative = self.sign_bit() != other.sign_bit();
        if self.is_nan() || other.is_nan() {
            Self::nan()
        } else if (self.is_infinite() && other.is_zero()) || (self.is_zero()
            && other.is_infinite()) {
            Self::nan()
        } else if self.is_infinite() || other.is_infinite() {
            Self::infinity(negative)
        } else if self.is_zero() || other.is_zero() {
            Self::zero(negative)
        } else {
            Self::round_real(self.value() * other.value(), rm)
        }
    }

    pub open spec fn div(self, other: Self, rm: RoundingMode) -> Self {
        let negative = self.sign_bit() != other.sign_bit();
        if self.is_nan() || other.is_nan() {
            Self::nan()
        } else if (self.is_infinite() && other.is_infinite()) || (self.is_zero()
            && other.is_zero()) {
            Self::nan()
        } else if self.is_infinite() || other.is_zero() {
            Self::infinity(negative)
        } else if other.is_infinite() || self.is_zero() {
            Self::zero(negative)
        } else {
            Self::round_real(self.value() / other.value(), rm)
        }
    }

    /// The square root (IEEE squareRoot): sqrt(-0) = -0, sqrt(+inf) = +inf, and a NaN for a NaN
    /// or a value below zero.
    pub open spec fn sqrt(self, rm: RoundingMode) -> Self {
        if self.is_nan() {
            Self::nan()
        } else if self.is_zero() {
            self
        } else if self.sign_bit() {
            Self::nan()
        } else if self.is_infinite() {
            self
        } else {
            Self::round_sqrt(self.value(), rm)
        }
    }

    /// Fused multiply-add self * a + b with one rounding (IEEE fusedMultiplyAdd).
    pub open spec fn mul_add(self, a: Self, b: Self, rm: RoundingMode) -> Self {
        let p_negative = self.sign_bit() != a.sign_bit();
        if self.is_nan() || a.is_nan() || b.is_nan() {
            Self::nan()
        } else if (self.is_infinite() && a.is_zero()) || (self.is_zero() && a.is_infinite()) {
            Self::nan()
        } else if self.is_infinite() || a.is_infinite() {
            if b.is_infinite() && b.sign_bit() != p_negative {
                Self::nan()
            } else {
                Self::infinity(p_negative)
            }
        } else if b.is_infinite() {
            b
        } else {
            let s = self.value() * a.value() + b.value();
            if s == 0real {
                Self::zero(
                    if (self.is_zero() || a.is_zero()) && b.is_zero() {
                        Self::zero_sum_sign(p_negative, b.sign_bit(), rm)
                    } else {
                        rm == RoundingMode::TowardNegative
                    },
                )
            } else {
                Self::round_real(s, rm)
            }
        }
    }

    /// The remainder of truncated division (Rust's `%`, C's fmod): self - trunc(self / other) *
    /// other, which is exact, with the sign of self. (Not IEEE's remainder, which rounds the
    /// quotient to nearest.)
    pub open spec fn rem(self, other: Self) -> Self {
        if self.is_nan() || other.is_nan() || self.is_infinite() || other.is_zero() {
            Self::nan()
        } else if other.is_infinite() || self.is_zero() {
            self
        } else {
            let q = self.value() / other.value();
            let t = if q >= 0real {
                q.floor()
            } else {
                -((0real - q).floor())
            };
            let r = self.value() - (t as real) * other.value();
            if r == 0real {
                Self::zero(self.sign_bit())
            } else {
                Self::round_real(r, RoundingMode::TowardZero)
            }
        }
    }

    /// Round to an integral value in this format (IEEE roundToIntegral; Rust's floor, ceil,
    /// round, round_ties_even and trunc are the five modes). A result zero keeps the sign. The
    /// rounded integer is representable because `wf_format` has M <= emax
    /// (lemma_round_to_integral_ieee).
    pub open spec fn round_to_integral(self, rm: RoundingMode) -> Self {
        if self.is_nan() {
            Self::nan()
        } else if self.is_infinite() || self.is_zero() {
            self
        } else {
            let negative = self.sign_bit();
            let a = if negative {
                0real - self.value()
            } else {
                self.value()
            };
            let n = round_nonneg_to_int(a, rm, negative);
            if n == 0 {
                Self::zero(negative)
            } else {
                Self::round_real(
                    if negative {
                        0real - (n as real)
                    } else {
                        n as real
                    },
                    RoundingMode::TowardZero,
                )
            }
        }
    }

    /// An integer rounded to this format (+0 for 0).
    pub open spec fn from_int(i: int, rm: RoundingMode) -> Self {
        Self::round_real(i as real, rm)
    }

    /// Conversion to another format (IEEE convertFormat): NaN to NaN, infinities and zeros keep
    /// their sign, other values are rounded.
    pub open spec fn convert<const E2: usize, const M2: usize>(
        self,
        rm: RoundingMode,
    ) -> GenericFloat<E2, M2> {
        if self.is_nan() {
            GenericFloat::<E2, M2>::nan()
        } else if self.is_infinite() {
            GenericFloat::<E2, M2>::infinity(self.sign_bit())
        } else if self.is_zero() {
            GenericFloat::<E2, M2>::zero(self.sign_bit())
        } else {
            GenericFloat::<E2, M2>::round_real(self.value(), rm)
        }
    }
}

/// The fields of `from_fields` are the given ones.
pub proof fn lemma_from_fields<const E: usize, const M: usize>(sign: bool, be: int, m: int)
    requires
        GenericFloat::<E, M>::wf_format(),
        0 <= be < pow2(E as nat),
        0 <= m < pow2(M as nat),
    ensures
        GenericFloat::<E, M>::from_fields(sign, be, m).biased_exponent() == be,
        GenericFloat::<E, M>::from_fields(sign, be, m).mantissa_field() == m,
        GenericFloat::<E, M>::from_fields(sign, be, m).sign_bit() == sign,
        GenericFloat::<E, M>::from_fields(sign, be, m).wf(),
{
    let pe = pow2(E as nat) as int;
    let pm = pow2(M as nat) as int;
    let pem = pow2((E + M) as nat) as int;
    lemma_pow2_pos(E as nat);
    lemma_pow2_pos(M as nat);
    lemma_pow2_adds(E as nat, M as nat);
    assert(pem == pe * pm);
    lemma_pow2_adds(1, (E + M) as nat);
    lemma2_to64();
    assert(pow2(1) == 2);
    let s: int = if sign {
        1
    } else {
        0
    };
    let x = s * pem + be * pm + m;
    assert(x == (s * pe + be) * pm + m) by (nonlinear_arith)
        requires
            x == s * pem + be * pm + m,
            pem == pe * pm,
    ;
    lemma_fundamental_div_mod_converse(x, pm, s * pe + be, m);
    lemma_fundamental_div_mod_converse(s * pe + be, pe, s, be);
    assert(be * pm + m < pem) by (nonlinear_arith)
        requires
            0 <= be < pe,
            0 <= m < pm,
            pem == pe * pm,
    ;
    assert(0 <= be * pm + m) by (nonlinear_arith)
        requires
            0 <= be,
            0 <= m,
            0 < pm,
    ;
    lemma_fundamental_div_mod_converse(x, pem, s, be * pm + m);
    assert(0 <= x < 2 * pem) by (nonlinear_arith)
        requires
            x == s * pem + be * pm + m,
            0 <= be * pm + m < pem,
            0 <= s <= 1,
            pem > 0,
    ;
    let n = (1 + E + M) as nat;
    assert(n == 1 + ((E + M) as nat));
    lemma_pow2_adds(1, (E + M) as nat);
    assert(pow2(n) == 2 * pem);
    lemma2_to64_rest();
    lemma_pow2_adds(64, 64);
    assert(pow2(128) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000);
    if n < 128 {
        lemma_pow2_strictly_increases(n, 128);
    }
    assert(x < 0x1_0000_0000_0000_0000_0000_0000_0000_0000);
    assert((x as u128) as int == x);
    let f = GenericFloat::<E, M>::from_fields(sign, be, m);
    assert(s * pem == (if sign {
        pem
    } else {
        0
    })) by (nonlinear_arith)
        requires
            s == (if sign {
                1int
            } else {
                0int
            }),
    ;
    if sign {
        assert(f.bits as int == pem + be * pm + m);
    } else {
        assert(f.bits as int == be * pm + m);
    }
    assert(f.bits as int == x);
    assert(f.bits as int / pm == s * pe + be);
    assert((s * pe + be) % pe == be);
    assert(f.biased_exponent() == ((f.bits as int / pm) % pe));
}

/// The fields of any value are in range.
pub proof fn lemma_field_ranges<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        0 <= x.biased_exponent() < pow2(E as nat),
        0 <= x.mantissa_field() < pow2(M as nat),
{
    lemma_pow2_pos(E as nat);
    lemma_pow2_pos(M as nat);
    lemma_mod_bound(x.bits as int, pow2(M as nat) as int);
    lemma_mod_bound(x.bits as int / pow2(M as nat) as int, pow2(E as nat) as int);
}

/// Negation flips the sign of the value.
pub proof fn lemma_neg_value<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        x.neg().biased_exponent() == x.biased_exponent(),
        x.neg().mantissa_field() == x.mantissa_field(),
        x.neg().sign_bit() == !x.sign_bit(),
        x.neg().wf(),
        x.is_finite() ==> x.neg().value() == 0real - x.value(),
{
    lemma_field_ranges(x);
    lemma_from_fields::<E, M>(!x.sign_bit(), x.biased_exponent(), x.mantissa_field());
}

/// pow2r(a + b) == pow2r(a) * pow2r(b).
pub proof fn lemma_pow2r_add(a: int, b: int)
    ensures
        pow2r(a + b) == pow2r(a) * pow2r(b),
    decreases
            (if b >= 0 {
                b
            } else {
                -b
            }),
{
    if b == 0 {
        lemma2_to64();
        assert(pow2r(0) == 1real);
    } else if b > 0 {
        lemma_pow2r_add(a, b - 1);
        lemma_pow2r_succ(a + b - 1);
        lemma_pow2r_succ(b - 1);
        let x = pow2r(a);
        let y = pow2r(b - 1);
        assert(2real * (x * y) == x * (2real * y)) by (nonlinear_arith);
    } else {
        lemma_pow2r_add(a, b + 1);
        lemma_pow2r_succ(a + b);
        lemma_pow2r_succ(b);
        let x = pow2r(a);
        let y = pow2r(b);
        assert(x * (2real * y) == 2real * (x * y)) by (nonlinear_arith);
    }
}

/// Both zeros have the value 0.
pub proof fn lemma_value_zero<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    ensures
        x.is_zero() ==> x.significand() == 0 && x.value() == 0real,
{
    if x.is_zero() {
        let p = pow2r(x.quantum());
        assert((0 as real) * p == 0real) by (nonlinear_arith);
    }
}

/// A value's fields put back together give its bits.
pub proof fn lemma_fields_roundtrip<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    requires
        x.wf(),
    ensures
        GenericFloat::<E, M>::from_fields(x.sign_bit(), x.biased_exponent(), x.mantissa_field())
            == x,
{
    let pe = pow2(E as nat) as int;
    let pm = pow2(M as nat) as int;
    let pem = pow2((E + M) as nat) as int;
    lemma_pow2_pos(E as nat);
    lemma_pow2_pos(M as nat);
    lemma_pow2_adds(E as nat, M as nat);
    let n = (1 + E + M) as nat;
    assert(n == 1 + ((E + M) as nat));
    lemma_pow2_adds(1, (E + M) as nat);
    lemma2_to64();
    let b = x.bits as int;
    assert(b < 2 * pem);
    let hi = b / pm;
    let m = b % pm;
    lemma_fundamental_div_mod(b, pm);
    lemma_mod_bound(b, pm);
    assert(b == hi * pm + m);
    let s = hi / pe;
    let be = hi % pe;
    lemma_fundamental_div_mod(hi, pe);
    lemma_mod_bound(hi, pe);
    assert(hi == s * pe + be);
    lemma_div_denominator(b, pm, pe);
    assert(s == b / (pm * pe));
    assert(pm * pe == pem) by (nonlinear_arith)
        requires
            pem == pe * pm,
    ;
    assert(s == b / pem);
    assert(0 <= s < 2) by (nonlinear_arith)
        requires
            s == b / pem,
            0 <= b < 2 * pem,
            pem > 0,
    ;
    assert(x.sign_bit() == (s == 1));
    assert(b == s * pem + be * pm + m) by (nonlinear_arith)
        requires
            b == hi * pm + m,
            hi == s * pe + be,
            pem == pe * pm,
    ;
    let f = GenericFloat::<E, M>::from_fields(x.sign_bit(), be, m);
    lemma_from_fields::<E, M>(x.sign_bit(), be, m);
    assert(s * pem == (if x.sign_bit() {
        pem
    } else {
        0
    })) by (nonlinear_arith)
        requires
            0 <= s < 2,
            x.sign_bit() == (s == 1),
    ;
    assert(f.bits as int == b);
}

/// A finite, nonzero value rounds to itself, in every rounding mode.
pub proof fn lemma_round_representable<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    rm: RoundingMode,
)
    requires
        x.wf(),
        x.is_finite(),
        !x.is_zero(),
    ensures
        GenericFloat::<E, M>::round_real(x.value(), rm) == x,
{
    let be = x.biased_exponent();
    let m = x.mantissa_field();
    let neg = x.sign_bit();
    lemma_field_ranges(x);
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(M as nat);
    lemma_pow2_unfold((M + 1) as nat);
    assert(pow2((M + 1) as nat) == 2 * pm);
    let sig = x.significand();
    let q = x.quantum();
    assert(0 < sig < 2 * pm);
    lemma_pow2r_pos(q);
    let v = sig as real * pow2r(q);
    assert(v > 0real) by (nonlinear_arith)
        requires
            sig > 0,
            pow2r(q) > 0real,
            v == sig as real * pow2r(q),
    ;
    assert(x.value() == (if neg {
        0real - v
    } else {
        v
    }));
    // the binade of v: 2^(k+q) <= v < 2^(k+q+1), k = floor(log2(sig))
    let k = ilog2_int(sig);
    lemma_ilog2_int(sig);
    let pk = pow2(k as nat) as int;
    let pk1 = pow2((k + 1) as nat) as int;
    assert(pow2r(k) == pk as real);
    assert(pow2r(k + 1) == pk1 as real);
    lemma_pow2r_add(k, q);
    lemma_pow2r_add(k + 1, q);
    assert(pow2r(k + q) <= v && v < pow2r(k + 1 + q)) by (nonlinear_arith)
        requires
            pk <= sig < pk1,
            pow2r(q) > 0real,
            v == sig as real * pow2r(q),
            pow2r(k + q) == pk as real * pow2r(q),
            pow2r(k + 1 + q) == pk1 as real * pow2r(q),
    ;
    lemma_pow2r_succ(k + q);
    lemma_ilog2r_unique(v, k + q);
    let e = k + q;
    // the quantum that round_real picks is x's
    if be == 0 {
        assert(sig == m && sig < pm);
        if k >= M as int {
            lemma_pow2_strictly_increases(M as nat, k as nat);
            if k > M as int {
            } else {
            }
        }
        assert(k < M as int);
        assert(q == GenericFloat::<E, M>::min_quantum());
    } else {
        assert(sig == pm + m && pm <= sig);
        if k < M as int {
            lemma_pow2_strictly_increases((k + 1) as nat, M as nat);
            if k + 1 < M as int {
            } else {
            }
        }
        if k > M as int {
            lemma_pow2_strictly_increases((M + 1) as nat, k as nat);
            if k > M as int + 1 {
            } else {
            }
        }
        assert(k == M as int);
        assert(q >= GenericFloat::<E, M>::min_quantum());
    }
    let qq = if e - (M as int) < GenericFloat::<E, M>::min_quantum() {
        GenericFloat::<E, M>::min_quantum()
    } else {
        e - M as int
    };
    assert(qq == q);
    // scaled, the value is the significand, an integer: every mode keeps it
    lemma_pow2r_add(q, -q);
    lemma2_to64();
    assert(pow2r(0) == 1real);
    assert(v * pow2r(-q) == sig as real) by (nonlinear_arith)
        requires
            v == sig as real * pow2r(q),
            pow2r(q + -q) == pow2r(q) * pow2r(-q),
            pow2r(0) == 1real,
    ;
    assert((sig as real).floor() == sig);
    assert(round_nonneg_to_int(sig as real, rm, neg) == sig);
    // and encode gives x back
    lemma_fields_roundtrip(x);
    if be == 0 {
        assert(GenericFloat::<E, M>::encode(neg, sig, q, rm) == GenericFloat::<E, M>::from_fields(
            neg,
            0,
            m,
        ));
    } else {
        assert(q + GenericFloat::<E, M>::bias() + M as int == be);
        assert(GenericFloat::<E, M>::encode(neg, sig, q, rm) == GenericFloat::<E, M>::from_fields(
            neg,
            be,
            m,
        ));
    }
}

/// In a format with at least as many exponent and mantissa bits, every finite nonzero value has a
/// representation with the same value and sign.
pub proof fn lemma_representable_in_wider<
    const E1: usize,
    const M1: usize,
    const E2: usize,
    const M2: usize,
>(x: GenericFloat<E1, M1>) -> (y: GenericFloat<E2, M2>)
    requires
        x.wf(),
        x.is_finite(),
        !x.is_zero(),
        GenericFloat::<E2, M2>::wf_format(),
        E1 <= E2,
        M1 <= M2,
    ensures
        y.wf(),
        y.is_finite(),
        !y.is_zero(),
        y.value() == x.value(),
        y.sign_bit() == x.sign_bit(),
{
    lemma_field_ranges(x);
    let neg = x.sign_bit();
    let sig = x.significand();
    let q = x.quantum();
    let pm1 = pow2(M1 as nat) as int;
    let pm2 = pow2(M2 as nat) as int;
    lemma_pow2_pos(M1 as nat);
    lemma_pow2_pos(M2 as nat);
    lemma_pow2_unfold((M1 + 1) as nat);
    assert(0 < sig < 2 * pm1);
    let k = ilog2_int(sig);
    lemma_ilog2_int(sig);
    if k > M1 as int {
        lemma_pow2_strictly_increases((M1 + 1) as nat, k as nat);
        if k > M1 as int + 1 {
        } else {
        }
    }
    assert(0 <= k <= M1 as int);
    let e = k + q;
    // the exponent ranges: bias1 <= bias2, so emin2 <= emin1, emax1 <= emax2, qmin2 <= qmin1
    lemma_pow2_pos((E1 - 1) as nat);
    if E1 < E2 {
        lemma_pow2_strictly_increases((E1 - 1) as nat, (E2 - 1) as nat);
    }
    let bias1 = GenericFloat::<E1, M1>::bias();
    let bias2 = GenericFloat::<E2, M2>::bias();
    assert(bias1 <= bias2);
    let qmin2 = GenericFloat::<E2, M2>::min_quantum();
    assert(q >= GenericFloat::<E1, M1>::min_quantum());
    assert(q >= qmin2);
    lemma_pow2r_pos(q);
    // the value's magnitude, sig * 2^q
    let s2: int;
    let be2: int;
    let q2: int;
    let shift: nat;
    if e >= 1 - bias2 {
        // normal in the target: significand sig * 2^(M2 - k), quantum e - M2
        shift = (M2 as int - k) as nat;
        lemma_pow2_pos(shift);
        s2 = sig * pow2(shift);
        q2 = e - M2 as int;
        be2 = q2 + bias2 + M2 as int;
        lemma_pow2_adds(k as nat, shift);
        lemma_pow2_adds((k + 1) as nat, shift);
        assert(pow2(k as nat) * pow2(shift) == pm2);
        lemma_pow2_unfold((M2 + 1) as nat);
        assert((k + 1) as nat + shift == (M2 + 1) as nat);
        assert(pow2((k + 1) as nat) * pow2(shift) == 2 * pm2);
        assert(pm2 <= s2 < 2 * pm2) by (nonlinear_arith)
            requires
                pow2(k as nat) <= sig < pow2((k + 1) as nat),
                s2 == sig * pow2(shift),
                pow2(shift) > 0,
                pow2(k as nat) * pow2(shift) == pm2,
                pow2((k + 1) as nat) * pow2(shift) == 2 * pm2,
        ;
        // be2 < max: e <= emax1 = bias1 <= bias2, so be2 = e + bias2 <= 2 bias2 < 2^E2 - 1
        assert(x.biased_exponent() < GenericFloat::<E1, M1>::max_biased_exponent());
        lemma_pow2_unfold((E1 - 1 + 1) as nat);
        lemma_pow2_unfold((E2 - 1 + 1) as nat);
        assert(GenericFloat::<E1, M1>::max_biased_exponent() == 2 * bias1 + 1);
        assert(GenericFloat::<E2, M2>::max_biased_exponent() == 2 * bias2 + 1);
        assert(1 <= be2 < GenericFloat::<E2, M2>::max_biased_exponent());
        // value: s2 * 2^q2 == sig * 2^shift * 2^(q - shift) == sig * 2^q
        lemma_pow2r_add(shift as int, q2);
        assert(shift as int + q2 == q);
        assert(pow2r(shift as int) == pow2(shift) as real);
    } else {
        // subnormal in the target: quantum qmin2, significand sig * 2^(q - qmin2)
        shift = (q - qmin2) as nat;
        lemma_pow2_pos(shift);
        s2 = sig * pow2(shift);
        q2 = qmin2;
        be2 = 0;
        lemma_pow2r_add(shift as int, qmin2);
        assert(shift as int + qmin2 == q);
        assert(pow2r(shift as int) == pow2(shift) as real);
        // s2 < 2^M2: sig * 2^q < 2^(k+1+q) <= 2^emin2 = 2^(qmin2 + M2)
        lemma_pow2_adds((k + 1) as nat, shift);
        assert(e + 1 <= 1 - bias2);
        assert(k + 1 + shift as int <= M2 as int);
        if k + 1 + (shift as int) < M2 as int {
            lemma_pow2_strictly_increases((k + 1 + shift as int) as nat, M2 as nat);
        }
        assert(0 < s2 < pm2) by (nonlinear_arith)
            requires
                0 < sig < pow2((k + 1) as nat),
                s2 == sig * pow2(shift),
                pow2(shift) > 0,
                pow2((k + 1 + shift as int) as nat) == pow2((k + 1) as nat) * pow2(shift),
                pow2((k + 1 + shift as int) as nat) <= pm2,
        ;
    }
    let mant2 = if be2 == 0 {
        s2
    } else {
        s2 - pm2
    };
    lemma_pow2_pos(E2 as nat);
    lemma_pow2_strictly_increases(0, E2 as nat);
    lemma2_to64();
    assert(be2 < GenericFloat::<E2, M2>::max_biased_exponent());
    assert(be2 < pow2(E2 as nat));
    lemma_from_fields::<E2, M2>(neg, be2, mant2);
    let y = GenericFloat::<E2, M2>::from_fields(neg, be2, mant2);
    assert(y.significand() == s2);
    assert(y.quantum() == q2);
    assert((s2 as real) * pow2r(q2) == (sig as real) * pow2r(q)) by (nonlinear_arith)
        requires
            s2 == sig * pow2(shift),
            pow2r(shift as int) == pow2(shift) as real,
            pow2r(shift as int + q2) == pow2r(shift as int) * pow2r(q2),
            shift as int + q2 == q,
    ;
    y
}

/// A widening conversion (at least as many exponent and mantissa bits) is exact and does not
/// depend on the rounding mode: NaN to NaN, infinities and zeros keep their sign, and a finite
/// value keeps its value and sign.
pub proof fn lemma_convert_widening<
    const E1: usize,
    const M1: usize,
    const E2: usize,
    const M2: usize,
>(x: GenericFloat<E1, M1>, rm: RoundingMode)
    requires
        x.wf(),
        GenericFloat::<E2, M2>::wf_format(),
        E1 <= E2,
        M1 <= M2,
    ensures
        x.convert::<E2, M2>(rm) == x.convert::<E2, M2>(RoundingMode::NearestTiesToEven),
        x.convert::<E2, M2>(rm).wf(),
        x.is_nan() ==> x.convert::<E2, M2>(rm).is_nan(),
        x.is_infinite() ==> x.convert::<E2, M2>(rm).is_infinite(),
        x.is_zero() ==> x.convert::<E2, M2>(rm).is_zero(),
        x.is_finite() ==> x.convert::<E2, M2>(rm).is_finite() && x.convert::<E2, M2>(rm).value()
            == x.value(),
        !x.is_nan() ==> x.convert::<E2, M2>(rm).sign_bit() == x.sign_bit(),
{
    lemma_field_ranges(x);
    lemma_pow2_pos(E2 as nat);
    lemma_pow2_pos(M2 as nat);
    lemma_pow2_strictly_increases(0, E2 as nat);
    lemma_pow2_strictly_increases(0, E1 as nat);
    lemma2_to64();
    assert(GenericFloat::<E1, M1>::max_biased_exponent() >= 1);
    let max2 = GenericFloat::<E2, M2>::max_biased_exponent();
    if x.is_nan() {
        lemma_pow2_strictly_increases((M2 - 1) as nat, M2 as nat);
        lemma_pow2_pos((M2 - 1) as nat);
        lemma_from_fields::<E2, M2>(false, max2, pow2((M2 - 1) as nat) as int);
    } else if x.is_infinite() {
        lemma_from_fields::<E2, M2>(x.sign_bit(), max2, 0);
    } else if x.is_zero() {
        lemma_from_fields::<E2, M2>(x.sign_bit(), 0, 0);
        assert(x.significand() == 0);
        assert((x.significand() as real) * pow2r(x.quantum()) == 0real) by (nonlinear_arith)
            requires
                x.significand() == 0,
        ;
        assert(x.value() == 0real);
        let z = GenericFloat::<E2, M2>::zero(x.sign_bit());
        assert(z.biased_exponent() == 0 && z.mantissa_field() == 0);
        assert(z.significand() == 0);
        assert((z.significand() as real) * pow2r(z.quantum()) == 0real) by (nonlinear_arith)
            requires
                z.significand() == 0,
        ;
        assert(z.value() == 0real);
        assert(z.is_zero());
    } else {
        let y = lemma_representable_in_wider::<E1, M1, E2, M2>(x);
        lemma_round_representable(y, rm);
        lemma_round_representable(y, RoundingMode::NearestTiesToEven);
    }
}

/// bfloat16 widened to f32 (core's `widen`, the bits shifted 16 to the left) is the model's exact
/// conversion to the f32 format, in every rounding mode (bit for bit, except that a NaN is only
/// some NaN).
pub proof fn lemma_f16b_widen_is_convert(x: core::num::f16b, rm: RoundingMode)
    ensures
        f16b_to_f32(x).model().same_value(x.model().convert::<8, 23>(rm)),
        !x.is_nan_spec() ==> f16b_to_f32(x).model() == x.model().convert::<8, 23>(rm),
{
    broadcast use group_f16b_axioms;

    lemma2_to64();
    let gx = x.model();
    let gy = f16b_to_f32(x).model();
    let b = f16b_to_bits(x) as int;
    assert(gx.bits as int == b);
    assert(gy.bits as int == b * 0x10000);
    // the fields: the same sign and exponent, the mantissa shifted 16 to the left
    let hi = b / 128;
    let lo = b % 128;
    assert(b == hi * 128 + lo && 0 <= lo < 128);
    assert((b * 0x10000) / 0x80_0000 == hi && (b * 0x10000) % 0x80_0000 == lo * 0x10000)
        by (nonlinear_arith)
        requires
            b == hi * 128 + lo,
            0 <= lo < 128,
    ;
    assert(gx.biased_exponent() == hi % 256 && gx.mantissa_field() == lo);
    assert(gy.biased_exponent() == hi % 256 && gy.mantissa_field() == lo * 0x10000);
    assert(b / 0x8000 == (b * 0x10000) / 0x8000_0000) by (nonlinear_arith)
        requires
            0 <= b < 0x10000,
    ;
    assert(gx.sign_bit() == gy.sign_bit());
    lemma_f16b_model(x, x);
    lemma_f32_model(f16b_to_f32(x), f16b_to_f32(x));
    lemma_f16b_widen_classification(x);
    lemma_convert_widening::<8, 7, 8, 23>(gx, rm);
    if gx.is_nan() {
    } else if gx.is_infinite() || gx.is_zero() {
        lemma_fields_roundtrip(gy);
        lemma_field_ranges(gx);
        lemma_from_fields::<8, 23>(gx.sign_bit(), gx.biased_exponent(), 0);
    } else {
        // the same value, so gy is what the conversion rounds to
        let be = gx.biased_exponent();
        if be == 0 {
            assert(gx.significand() == lo && gx.quantum() == -133);
            assert(gy.significand() == lo * 0x10000 && gy.quantum() == -149);
        } else {
            assert(gx.significand() == 128 + lo && gx.quantum() == be - 134);
            assert(gy.significand() == 0x80_0000 + lo * 0x10000 && gy.quantum() == be - 150);
        }
        lemma_pow2r_add(16, gy.quantum());
        assert(pow2r(16) == 0x10000 as real);
        assert(gy.significand() == gx.significand() * 0x10000);
        assert(gy.quantum() + 16 == gx.quantum());
        assert((gy.significand() as real) * pow2r(gy.quantum()) == (gx.significand() as real)
            * pow2r(gx.quantum())) by (nonlinear_arith)
            requires
                gy.significand() == gx.significand() * 0x10000,
                pow2r(16 + gy.quantum()) == pow2r(16) * pow2r(gy.quantum()),
                pow2r(16) == 0x10000 as real,
                16 + gy.quantum() == gx.quantum(),
        ;
        assert(gy.value() == gx.value());
        lemma_round_representable(gy, rm);
    }
}

/// The binade of a square root: if s * s == v, floor(log2(s)) == floor(log2(v) / 2).
pub proof fn lemma_ilog2r_sqrt(v: real, s: real)
    requires
        v > 0real,
        s > 0real,
        s * s == v,
    ensures
        ilog2r(s) == ilog2r(v) / 2,
{
    let e = ilog2r(s);
    lemma_ilog2r(s);
    let p = pow2r(e);
    lemma_pow2r_pos(e);
    lemma_pow2r_add(e, e);
    lemma_pow2r_succ(e + e);
    lemma_pow2r_succ(e + e + 1);
    assert(p * p <= v && v < 4real * (p * p)) by (nonlinear_arith)
        requires
            p > 0real,
            p <= s,
            s < 2real * p,
            s * s == v,
    ;
    assert(pow2r(e + e) == p * p);
    if v < pow2r(e + e + 1) {
        lemma_ilog2r_unique(v, e + e);
        assert((e + e) / 2 == e);
    } else {
        assert(pow2r(e + e + 2) == 4real * (p * p));
        lemma_ilog2r_unique(v, e + e + 1);
        assert((e + e + 1) / 2 == e);
    }
}

/// `round_sqrt` is the square root rounded: for any s >= 0 with s * s == v, rounding s gives the
/// same float (in every mode). So `sqrt` is IEEE's squareRoot, the exact root rounded once.
pub proof fn lemma_round_sqrt<const E: usize, const M: usize>(v: real, s: real, rm: RoundingMode)
    requires
        v > 0real,
        s >= 0real,
        s * s == v,
    ensures
        GenericFloat::<E, M>::round_sqrt(v, rm) == GenericFloat::<E, M>::round_real(s, rm),
{
    assert(s != 0real);
    lemma_ilog2r_sqrt(v, s);
    let e = ilog2r(s);
    let q = if e - (M as int) < GenericFloat::<E, M>::min_quantum() {
        GenericFloat::<E, M>::min_quantum()
    } else {
        e - M as int
    };
    let k = pow2r(-q);
    lemma_pow2r_pos(-q);
    lemma_pow2r_add(-q, -q);
    assert(-q + -q == -2 * q);
    let t = s * k;
    let w = v * pow2r(-2 * q);
    assert(t >= 0real && t * t == w && w >= 0real) by (nonlinear_arith)
        requires
            s >= 0real,
            k > 0real,
            t == s * k,
            s * s == v,
            w == v * pow2r(-2 * q),
            pow2r(-2 * q) == k * k,
    ;
    lemma_isqrt_real(w);
    let f = isqrt_real(w);
    let fr = (f as real);
    assert(((f * f) as real) == fr * fr) by (nonlinear_arith)
        requires
            fr == f as real,
    ;
    assert((((f + 1) * (f + 1)) as real) == (fr + 1real) * (fr + 1real)) by (nonlinear_arith)
        requires
            fr == f as real,
    ;
    assert(fr <= t && t < fr + 1real) by (nonlinear_arith)
        requires
            t >= 0real,
            fr >= 0real,
            fr * fr <= w,
            w < (fr + 1real) * (fr + 1real),
            t * t == w,
    ;
    assert(t.floor() == f);
    let frac = t - fr;
    let exact = ((f * f) as real) == w;
    let half = (f * f + f) as real + 0.25real;
    assert(half == fr * fr + fr + 0.25real);
    assert(exact == (frac == 0real)) by (nonlinear_arith)
        requires
            t >= 0real,
            fr >= 0real,
            t * t == w,
            frac == t - fr,
            exact == (fr * fr == w),
    ;
    assert((w < half) == (frac < 0.5real)) by (nonlinear_arith)
        requires
            t >= 0real,
            fr >= 0real,
            t * t == w,
            frac == t - fr,
            half == fr * fr + fr + 0.25real,
    ;
    assert((w > half) == (frac > 0.5real)) by (nonlinear_arith)
        requires
            t >= 0real,
            fr >= 0real,
            t * t == w,
            frac == t - fr,
            half == fr * fr + fr + 0.25real,
    ;
}

/// |a - b|.
pub open spec fn real_dist(a: real, b: real) -> real {
    if a >= b {
        a - b
    } else {
        b - a
    }
}

/// Rounding to nearest, ties to even, of t >= 0 to an integer: no integer j is nearer, and a j
/// as near (another one) means a tie, where the result is even.
pub proof fn lemma_rne_int(t: real, j: int)
    requires
        t >= 0real,
    ensures
        round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false) >= 0,
        real_dist(round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false) as real, t)
            <= 0.5real,
        real_dist(round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false) as real, t)
            <= real_dist(j as real, t),
        real_dist(round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false) as real, t)
            == real_dist(j as real, t) && j != round_nonneg_to_int(
            t,
            RoundingMode::NearestTiesToEven,
            false,
        ) ==> real_dist(j as real, t) == 0.5real && round_nonneg_to_int(
            t,
            RoundingMode::NearestTiesToEven,
            false,
        ) % 2 == 0,
{
    let f = t.floor();
    let fr = t - f as real;
    assert(0real <= fr < 1real);
    assert(f >= 0);
    if j <= f {
        assert(real_dist(j as real, t) == fr + (f - j) as real);
    } else {
        assert(real_dist(j as real, t) == (j - f - 1) as real + (1real - fr));
    }
}

/// Every finite float's value is an integer multiple of 2^q, for q at most its quantum.
pub proof fn lemma_value_on_grid<const E: usize, const M: usize>(
    z: GenericFloat<E, M>,
    q: int,
) -> (j: int)
    requires
        z.quantum() >= q,
    ensures
        z.value() == j as real * pow2r(q),
        z.sign_bit() ==> j <= 0,
        !z.sign_bit() ==> j >= 0,
{
    let d = (z.quantum() - q) as nat;
    lemma_pow2_pos(d);
    lemma_pow2r_add(d as int, q);
    assert(d as int + q == z.quantum());
    assert(pow2r(d as int) == pow2(d) as real);
    let sig = z.significand();
    assert(sig >= 0) by {
        lemma_pow2_pos(M as nat);
        lemma_mod_bound(z.bits as int, pow2(M as nat) as int);
    }
    let jj = sig * pow2(d);
    assert(jj >= 0) by (nonlinear_arith)
        requires
            sig >= 0,
            pow2(d) > 0,
            jj == sig * pow2(d),
    ;
    assert((sig as real) * pow2r(z.quantum()) == (jj as real) * pow2r(q)) by (nonlinear_arith)
        requires
            jj == sig * pow2(d),
            pow2r(d as int) == pow2(d) as real,
            pow2r(z.quantum()) == pow2r(d as int) * pow2r(q),
    ;
    let p = pow2r(q);
    assert(((-jj) as real) * p == 0real - (jj as real) * p) by (nonlinear_arith);
    if z.sign_bit() {
        -jj
    } else {
        jj
    }
}

/// A finite float with a quantum below q has a magnitude below 2^(M + q).
pub proof fn lemma_value_below<const E: usize, const M: usize>(z: GenericFloat<E, M>, q: int)
    requires
        GenericFloat::<E, M>::wf_format(),
        z.quantum() < q,
    ensures
        real_dist(z.value(), 0real) < pow2r(M as int + q),
{
    let qz = z.quantum();
    let sig = z.significand();
    lemma_field_ranges(z);
    lemma_pow2_unfold((M + 1) as nat);
    assert(0 <= sig < pow2((M + 1) as nat));
    lemma_pow2r_pos(qz);
    lemma_pow2r_add(M as int + 1, qz);
    assert(pow2r(M as int + 1) == pow2((M + 1) as nat) as real);
    let a = (sig as real) * pow2r(qz);
    assert(0real <= a < pow2r(M as int + 1 + qz)) by (nonlinear_arith)
        requires
            0 <= sig < pow2((M + 1) as nat),
            pow2r(qz) > 0real,
            a == (sig as real) * pow2r(qz),
            pow2r(M as int + 1 + qz) == pow2r(M as int + 1) * pow2r(qz),
            pow2r(M as int + 1) == pow2((M + 1) as nat) as real,
    ;
    lemma_pow2r_monotone(M as int + 1 + qz, M as int + q);
}

pub proof fn lemma_overflow_threshold<const E: usize, const M: usize>()
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        GenericFloat::<E, M>::emax() >= 1,
        GenericFloat::<E, M>::max_biased_exponent() == 2 * GenericFloat::<E, M>::bias() + 1,
        GenericFloat::<E, M>::overflow_threshold() == pow2r(GenericFloat::<E, M>::emax() - M as int)
            * ((2 * pow2(M as nat)) as real - 0.5real),
        pow2r(GenericFloat::<E, M>::emax()) < GenericFloat::<E, M>::overflow_threshold(),
{
    let emax = GenericFloat::<E, M>::emax();
    lemma_pow2_unfold(E as nat);
    lemma_pow2_strictly_increases(0, (E - 1) as nat);
    lemma2_to64();
    assert(emax >= 1);
    let p = pow2r(emax - M as int);
    lemma_pow2r_pos(emax - M as int);
    lemma_pow2r_add(M as int + 1, emax - M as int);
    lemma_pow2r_add(M as int, emax - M as int);
    lemma_pow2r_succ(emax - M as int - 1);
    lemma_pow2_unfold((M + 1) as nat);
    lemma_pow2_strictly_increases(0, M as nat);
    let pm = pow2(M as nat) as real;
    assert(pow2r(M as int + 1) == 2real * pm);
    assert(pow2r(M as int) == pm);
    assert(pow2r(emax + 1) == (2real * pm) * p);
    assert(pow2r(emax) == pm * p);
    assert(pow2r(emax - M as int - 1) * 2real == p);
    assert(((2 * pow2(M as nat)) as real) == 2real * pm);
    assert(pm >= 2real);
    assert((2real * pm) * p - pow2r(emax - M as int - 1) == p * (2real * pm - 0.5real))
        by (nonlinear_arith)
        requires
            pow2r(emax - M as int - 1) * 2real == p,
    ;
    assert(pm * p < p * (2real * pm - 0.5real)) by (nonlinear_arith)
        requires
            p > 0real,
            pm >= 2real,
    ;
}

/// Rounding a real a > 0 to nearest, ties to even: the result is finite exactly below the overflow
/// threshold, and then it is n * 2^q, for the quantum q and the integer n nearest to a / 2^q.
pub proof fn lemma_round_real_rne<const E: usize, const M: usize>(a: real)
    requires
        GenericFloat::<E, M>::wf_format(),
        a > 0real,
    ensures
        ({
            let y = GenericFloat::<E, M>::round_real(a, RoundingMode::NearestTiesToEven);
            let q = GenericFloat::<E, M>::round_quantum(a);
            let n = round_nonneg_to_int(a * pow2r(-q), RoundingMode::NearestTiesToEven, false);
            &&& y.wf()
            &&& !y.sign_bit()
            &&& !y.is_nan()
            &&& y.is_finite() == (a < GenericFloat::<E, M>::overflow_threshold())
            &&& y.is_finite() ==> y.value() == n as real * pow2r(q)
            &&& y.is_finite() && n % 2 == 0 ==> y.significand() % 2 == 0
            &&& q >= GenericFloat::<E, M>::min_quantum()
            &&& q == GenericFloat::<E, M>::min_quantum() || pow2r(ilog2r(a)) == pow2r(M as int + q)
        }),
{
    let y = GenericFloat::<E, M>::round_real(a, RoundingMode::NearestTiesToEven);
    let e = ilog2r(a);
    let q = GenericFloat::<E, M>::round_quantum(a);
    let qmin = GenericFloat::<E, M>::min_quantum();
    let bias = GenericFloat::<E, M>::bias();
    let emax = GenericFloat::<E, M>::emax();
    let maxbe = GenericFloat::<E, M>::max_biased_exponent();
    let pm = pow2(M as nat) as int;
    let pm1 = pow2((M + 1) as nat) as int;
    lemma_pow2_unfold((M + 1) as nat);
    lemma_pow2_strictly_increases(0, M as nat);
    lemma2_to64();
    assert(pm1 == 2 * pm && pm >= 2);
    lemma_pow2_unfold(M as nat);
    assert(pm % 2 == 0);
    lemma_overflow_threshold::<E, M>();
    let thr = GenericFloat::<E, M>::overflow_threshold();
    lemma_ilog2r(a);
    lemma_pow2r_pos(e);
    lemma_pow2r_pos(q);
    lemma_pow2r_pos(-q);
    let k = pow2r(-q);
    let t = a * k;
    // 2^e * 2^-q == 2^(e - q), 2^q * 2^-q == 1
    lemma_pow2r_add(e, -q);
    lemma_pow2r_add(q, -q);
    assert(pow2r(0) == 1real);
    assert(pow2r(q) * k == 1real);
    lemma_pow2r_succ(e);
    lemma_pow2r_add(e + 1, -q);
    let lo = pow2r(e - q);
    let hi = pow2r(e + 1 - q);
    assert(lo <= t && t < hi) by (nonlinear_arith)
        requires
            pow2r(e) <= a,
            a < pow2r(e + 1),
            k > 0real,
            t == a * k,
            lo == pow2r(e) * k,
            hi == pow2r(e + 1) * k,
    ;
    let n = round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false);
    let f = t.floor();
    lemma_pow2r_pos(e - q);
    assert(t >= 0real);
    assert(f <= n <= f + 1);
    assert(pow2r(M as int) == pm as real);
    assert(pow2r(M as int + 1) == pm1 as real);
    if q == e - M as int {
        assert(lo == pm as real && hi == pm1 as real);
        assert(pm <= f < pm1);
        assert(pm <= n <= pm1);
        assert(pow2r(e) == pow2r(M as int + q));
    } else {
        assert(q == qmin && e - (M as int) < qmin);
        lemma_pow2r_monotone(e + 1 - q, M as int);
        assert(hi <= pm as real);
        assert(f < pm);
        assert(0 <= n <= pm);
    }
    // a == t * 2^q, and the threshold at quantum emax - M
    assert(a == t * pow2r(q)) by (nonlinear_arith)
        requires
            t == a * k,
            pow2r(q) * k == 1real,
    ;
    let fr = t - f as real;
    assert(n == f + 1 ==> fr >= 0.5real);
    assert(f == 2 * pm - 1 && fr >= 0.5real ==> n == 2 * pm);
    lemma_pow2r_monotone(M as int + qmin, emax);
    // the cases of encode
    let carry = n == pm1;
    let n2 = if carry {
        pm
    } else {
        n
    };
    let q2 = if carry {
        q + 1
    } else {
        q
    };
    assert(GenericFloat::<E, M>::encode(false, n, q, RoundingMode::NearestTiesToEven) == y);
    assert(maxbe == 2 * bias + 1 && emax == bias);
    lemma_pow2r_succ(q);
    assert(n2 as real * pow2r(q2) == n as real * pow2r(q)) by (nonlinear_arith)
        requires
            carry ==> n2 == pm && q2 == q + 1 && n == 2 * pm && pow2r(q + 1) == 2real * pow2r(q),
            !carry ==> n2 == n && q2 == q,
    ;
    if n2 == 0 {
        lemma_from_fields::<E, M>(false, 0, 0);
        assert(y == GenericFloat::<E, M>::zero(false));
        assert(y.significand() == 0);
        assert((0 as real) * pow2r(y.quantum()) == 0real) by (nonlinear_arith);
        assert(y.value() == 0real);
        assert(n as real * pow2r(q) == 0real) by (nonlinear_arith)
            requires
                n == 0,
        ;
        assert(a < thr) by {
            lemma_pow2r_monotone(e + 1, M as int + qmin);
            lemma_pow2r_monotone(M as int + qmin, emax);
        }
    } else if n2 < pm {
        assert(q == qmin);
        lemma_from_fields::<E, M>(false, 0, n2);
        assert(y == GenericFloat::<E, M>::from_fields(false, 0, n2));
        assert(y.significand() == n2 && y.quantum() == qmin);
        assert(a < thr) by {
            lemma_pow2r_monotone(e + 1, M as int + qmin);
            lemma_pow2r_monotone(M as int + qmin, emax);
        }
    } else {
        let be2 = q2 + bias + M as int;
        assert(be2 >= 1);
        if be2 >= maxbe {
            assert(y == GenericFloat::<E, M>::infinity(false));
            lemma_from_fields::<E, M>(false, maxbe, 0);
            // a is at least the threshold
            assert(q == e - M as int);
            if e >= emax + 1 {
                lemma_pow2r_monotone(emax + 1, e);
                lemma_pow2r_pos(emax - M as int - 1);
            } else {
                assert(carry && e == emax);
                assert(f == 2 * pm - 1);
                assert(t >= (2 * pm) as real - 0.5real);
                assert(a >= thr) by (nonlinear_arith)
                    requires
                        a == t * pow2r(q),
                        t >= (2 * pm) as real - 0.5real,
                        pow2r(q) > 0real,
                        thr == pow2r(q) * ((2 * pm) as real - 0.5real),
                ;
            }
        } else {
            lemma_from_fields::<E, M>(false, be2, n2 - pm);
            assert(y == GenericFloat::<E, M>::from_fields(false, be2, n2 - pm));
            assert(y.significand() == n2 && y.quantum() == q2);
            // a is below the threshold
            if q == qmin && e - (M as int) < qmin {
                lemma_pow2r_monotone(e + 1, M as int + qmin);
            } else if e < emax {
                lemma_pow2r_monotone(e + 1, emax);
            } else {
                assert(!carry && e == emax && q == emax - M as int);
                assert(n <= 2 * pm - 1);
                assert(t < (2 * pm) as real - 0.5real);
                assert(a < thr) by (nonlinear_arith)
                    requires
                        a == t * pow2r(q),
                        t < (2 * pm) as real - 0.5real,
                        pow2r(q) > 0real,
                        thr == pow2r(q) * ((2 * pm) as real - 0.5real),
                ;
            }
        }
    }
    assert(y.wf());
    assert(!y.sign_bit());
    assert(!y.is_nan());
    assert(y.is_finite() == (a < thr));
    assert(y.is_finite() ==> y.value() == n as real * pow2r(q));
    assert(y.is_finite() && n % 2 == 0 ==> y.significand() % 2 == 0);
}

pub proof fn lemma_dist_scale(x: real, y: real, p: real)
    requires
        p > 0real,
    ensures
        real_dist(x * p, y * p) == p * real_dist(x, y),
{
    if x >= y {
        assert(x * p >= y * p) by (nonlinear_arith)
            requires
                x >= y,
                p > 0real,
        ;
        assert(x * p - y * p == p * (x - y)) by (nonlinear_arith);
    } else {
        assert(x * p < y * p) by (nonlinear_arith)
            requires
                x < y,
                p > 0real,
        ;
        assert(y * p - x * p == p * (y - x)) by (nonlinear_arith);
    }
}

/// `round_real` with NearestTiesToEven is IEEE 754's rounding to nearest (§4.3.1): below the
/// overflow threshold, no finite float is nearer to a > 0 than the result, and a finite float as
/// near with another value means a tie, where the result's significand is even. (At or above the
/// threshold the result is +inf, lemma_round_real_rne.)
pub proof fn lemma_round_real_nearest<const E: usize, const M: usize>(
    a: real,
    z: GenericFloat<E, M>,
)
    requires
        GenericFloat::<E, M>::wf_format(),
        a > 0real,
        a < GenericFloat::<E, M>::overflow_threshold(),
        z.wf(),
        z.is_finite(),
    ensures
        real_dist(GenericFloat::<E, M>::round_real(a, RoundingMode::NearestTiesToEven).value(), a)
            <= real_dist(z.value(), a),
        real_dist(GenericFloat::<E, M>::round_real(a, RoundingMode::NearestTiesToEven).value(), a)
            == real_dist(z.value(), a) && z.value() != GenericFloat::<E, M>::round_real(
            a,
            RoundingMode::NearestTiesToEven,
        ).value() ==> GenericFloat::<E, M>::round_real(
            a,
            RoundingMode::NearestTiesToEven,
        ).significand() % 2 == 0,
{
    let y = GenericFloat::<E, M>::round_real(a, RoundingMode::NearestTiesToEven);
    lemma_round_real_rne::<E, M>(a);
    let q = GenericFloat::<E, M>::round_quantum(a);
    let qmin = GenericFloat::<E, M>::min_quantum();
    let p = pow2r(q);
    lemma_pow2r_pos(q);
    lemma_pow2r_pos(-q);
    let t = a * pow2r(-q);
    lemma_pow2r_add(q, -q);
    lemma2_to64();
    assert(pow2r(0) == 1real);
    assert(a == t * p && t >= 0real) by (nonlinear_arith)
        requires
            t == a * pow2r(-q),
            pow2r(q) * pow2r(-q) == 1real,
            p == pow2r(q),
            a > 0real,
            pow2r(-q) > 0real,
    ;
    let n = round_nonneg_to_int(t, RoundingMode::NearestTiesToEven, false);
    assert(y.value() == n as real * p);
    lemma_dist_scale(n as real, t, p);
    lemma_field_ranges(z);
    assert(z.quantum() >= qmin);
    if z.quantum() >= q {
        let j = lemma_value_on_grid(z, q);
        lemma_dist_scale(j as real, t, p);
        lemma_rne_int(t, j);
        let dn = real_dist(n as real, t);
        let dj = real_dist(j as real, t);
        assert(p * dn <= p * dj) by (nonlinear_arith)
            requires
                p > 0real,
                dn <= dj,
        ;
        assert(real_dist(y.value(), a) == p * dn);
        assert(real_dist(z.value(), a) == p * dj);
        if z.value() != y.value() && p * dn == p * dj {
            assert(j != n);
            assert(dn == dj) by (nonlinear_arith)
                requires
                    p > 0real,
                    p * dn == p * dj,
            ;
        }
    } else {
        let e = ilog2r(a);
        lemma_ilog2r(a);
        assert(pow2r(e) == pow2r(M as int + q));
        lemma_value_below(z, q);
        let pm = pow2(M as nat) as int;
        lemma_pow2r_add(M as int, q);
        assert(pow2r(M as int) == pm as real);
        assert(pow2r(e) == pm as real * p);
        lemma_dist_scale(pm as real, t, p);
        lemma_rne_int(t, pm);
        assert(real_dist(pm as real * p, a) == a - pow2r(e));
        assert(z.value() < pow2r(e));
        let dn = real_dist(n as real, t);
        let dm = real_dist(pm as real, t);
        assert(p * dn <= p * dm) by (nonlinear_arith)
            requires
                p > 0real,
                dn <= dm,
        ;
        assert(real_dist(y.value(), a) == p * dn);
        assert(real_dist(pm as real * p, t * p) == p * dm);
        assert(real_dist(y.value(), a) <= a - pow2r(e));
        assert(real_dist(z.value(), a) > a - pow2r(e));
    }
}

pub proof fn lemma_nan_is_nan<const E: usize, const M: usize>()
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        GenericFloat::<E, M>::nan().wf(),
        GenericFloat::<E, M>::nan().is_nan(),
        !GenericFloat::<E, M>::nan().sign_bit(),
{
    lemma_pow2_pos(E as nat);
    lemma_pow2_strictly_increases(0, E as nat);
    lemma_pow2_pos((M - 1) as nat);
    lemma_pow2_strictly_increases((M - 1) as nat, M as nat);
    lemma2_to64();
    lemma_from_fields::<E, M>(
        false,
        GenericFloat::<E, M>::max_biased_exponent(),
        pow2((M - 1) as nat) as int,
    );
}

/// The square root on every bit pattern, in five classes that cover them all:
/// 1. a NaN gives a NaN;
/// 2. +0 and -0 give themselves;
/// 3. +inf gives +inf;
/// 4. any other value with the sign bit set (-inf, the negative finite values) gives a NaN;
/// 5. a positive finite value x gives the float nearest to its square root s (s >= 0, s * s ==
///    x.value()), with ties to an even significand; it is finite and positive (never an overflow).
/// That is IEEE 754's squareRoot with roundTiesToEven (§5.4.1, §6.3, §7.2).
pub proof fn lemma_sqrt_ieee<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    s: real,
    z: GenericFloat<E, M>,
)
    requires
        x.wf(),
    ensures
        x.is_nan() || x.is_zero() || (x.is_infinite() && !x.sign_bit()) || (!x.is_nan()
            && !x.is_zero() && x.sign_bit()) || (x.is_finite() && !x.is_zero() && !x.sign_bit()),
        x.is_nan() ==> x.sqrt(RoundingMode::NearestTiesToEven).is_nan(),
        x.is_zero() ==> x.sqrt(RoundingMode::NearestTiesToEven) == x,
        x.is_infinite() && !x.sign_bit() ==> x.sqrt(RoundingMode::NearestTiesToEven) == x,
        !x.is_nan() && !x.is_zero() && x.sign_bit() ==> x.sqrt(
            RoundingMode::NearestTiesToEven,
        ).is_nan(),
        x.is_finite() && !x.is_zero() && !x.sign_bit() && s >= 0real && s * s == x.value() ==> {
            let y = x.sqrt(RoundingMode::NearestTiesToEven);
            &&& y.wf()
            &&& y.is_finite()
            &&& !y.sign_bit()
            &&& z.wf() && z.is_finite() ==> real_dist(y.value(), s) <= real_dist(z.value(), s)
            &&& z.wf() && z.is_finite() && real_dist(y.value(), s) == real_dist(z.value(), s)
                && z.value() != y.value() ==> y.significand() % 2 == 0
        },
{
    lemma_field_ranges(x);
    lemma_nan_is_nan::<E, M>();
    if x.is_finite() && !x.is_zero() && !x.sign_bit() && s >= 0real && s * s == x.value() {
        let v = x.value();
        let sig = x.significand();
        assert(sig >= 1);
        lemma_pow2r_pos(x.quantum());
        assert(v > 0real) by (nonlinear_arith)
            requires
                sig >= 1,
                pow2r(x.quantum()) > 0real,
                v == sig as real * pow2r(x.quantum()),
        ;
        assert(s > 0real);
        lemma_round_sqrt::<E, M>(v, s, RoundingMode::NearestTiesToEven);
        // s is below 2^emax, so below the overflow threshold
        let emax = GenericFloat::<E, M>::emax();
        lemma_overflow_threshold::<E, M>();
        assert(x.quantum() <= emax - M as int);
        lemma_value_below(x, emax - M as int + 1);
        assert(v < pow2r(emax + 1));
        lemma_pow2r_add(emax, emax);
        lemma_pow2r_monotone(emax + 1, emax + emax);
        lemma_pow2r_pos(emax);
        if s >= pow2r(emax) {
            assert(s * s >= pow2r(emax) * pow2r(emax)) by (nonlinear_arith)
                requires
                    s >= pow2r(emax),
                    pow2r(emax) > 0real,
            ;
        }
        assert(s < GenericFloat::<E, M>::overflow_threshold());
        lemma_round_real_rne::<E, M>(s);
        if z.wf() && z.is_finite() {
            lemma_round_real_nearest::<E, M>(s, z);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Rounding to an integer, and round_to_integral
// ---------------------------------------------------------------------------------------------
/// The magnitude of a value below zero rounds as a value above zero in the mirrored mode (the
/// directed modes swap).
pub proof fn lemma_round_nonneg_to_int_neg(s: real, rm: RoundingMode)
    ensures
        round_nonneg_to_int(s, rm, true) == round_nonneg_to_int(s, rm.neg(), false),
{
}

/// Rounding s >= 0 (the magnitude of a value at least zero) to an integer n, in each mode: n is
/// floor(s) or floor(s) + 1, and an integral s is kept; TowardZero and TowardNegative give floor(s)
/// (n <= s < n + 1); TowardPositive gives ceil(s) (n - 1 < s <= n); the nearest modes give an
/// integer no farther from s than any integer j, and if another j is as near (a tie, at distance
/// 1/2), n is the one above it (NearestTiesToAway) or the even one (NearestTiesToEven).
pub proof fn lemma_round_nonneg_to_int(s: real, rm: RoundingMode, j: int)
    requires
        s >= 0real,
    ensures
        ({
            let n = round_nonneg_to_int(s, rm, false);
            let f = s.floor();
            &&& 0 <= f <= n <= f + 1
            &&& s == f as real ==> n == f
            &&& rm == RoundingMode::TowardZero || rm == RoundingMode::TowardNegative ==> (n as real)
                <= s && s < (n + 1) as real
            &&& rm == RoundingMode::TowardPositive ==> ((n - 1) as real) < s && s <= n as real
            &&& rm == RoundingMode::NearestTiesToAway || rm == RoundingMode::NearestTiesToEven
                ==> real_dist(n as real, s) <= 0.5real && real_dist(n as real, s) <= real_dist(
                j as real,
                s,
            )
            &&& rm == RoundingMode::NearestTiesToAway && real_dist(n as real, s) == real_dist(
                j as real,
                s,
            ) && j != n ==> 0 <= j < n && real_dist(j as real, s) == 0.5real
            &&& rm == RoundingMode::NearestTiesToEven && real_dist(n as real, s) == real_dist(
                j as real,
                s,
            ) && j != n ==> n % 2 == 0 && real_dist(j as real, s) == 0.5real
        }),
{
    let f = s.floor();
    let fr = s - f as real;
    assert(0real <= fr < 1real);
    assert(f >= 0);
    if j <= f {
        assert(real_dist(j as real, s) == fr + (f - j) as real);
    } else {
        assert(real_dist(j as real, s) == (j - f - 1) as real + (1real - fr));
    }
}

/// round_int(v, rm), the integer roundToIntegral gives for v, in each mode: an integral v is kept;
/// TowardNegative gives floor(v), TowardPositive ceil(v), TowardZero the one of them toward zero;
/// the nearest modes give an integer no farther from v than any integer j, and on a tie (another j
/// as near) the one farther from zero (NearestTiesToAway) or the even one (NearestTiesToEven).
/// The result has the sign of v (or is 0).
pub proof fn lemma_round_int(v: real, rm: RoundingMode, j: int)
    ensures
        ({
            let n = round_int(v, rm);
            &&& v == v.floor() as real ==> n == v.floor()
            &&& v >= 0real ==> n >= 0
            &&& v <= 0real ==> n <= 0
            &&& rm == RoundingMode::TowardNegative ==> (n as real) <= v && v < (n + 1) as real
            &&& rm == RoundingMode::TowardPositive ==> ((n - 1) as real) < v && v <= n as real
            &&& rm == RoundingMode::TowardZero && v >= 0real ==> (n as real) <= v && v < (n
                + 1) as real
            &&& rm == RoundingMode::TowardZero && v < 0real ==> ((n - 1) as real) < v && v
                <= n as real
            &&& rm == RoundingMode::NearestTiesToAway || rm == RoundingMode::NearestTiesToEven
                ==> real_dist(n as real, v) <= 0.5real && real_dist(n as real, v) <= real_dist(
                j as real,
                v,
            )
            &&& rm == RoundingMode::NearestTiesToAway && real_dist(n as real, v) == real_dist(
                j as real,
                v,
            ) && j != n ==> real_dist(j as real, 0real) < real_dist(n as real, 0real)
            &&& rm == RoundingMode::NearestTiesToEven && real_dist(n as real, v) == real_dist(
                j as real,
                v,
            ) && j != n ==> n % 2 == 0
        }),
{
    if v < 0real {
        // v's magnitude t rounds in the mirrored mode; n == -m
        let t = 0real - v;
        let rn = rm.neg();
        lemma_round_nonneg_to_int_neg(t, rm);
        lemma_round_nonneg_to_int(t, rn, -j);
        let m = round_nonneg_to_int(t, rn, false);
        let n = round_int(v, rm);
        assert(n == -m && m >= 0);
        if v == v.floor() as real {
            let fv = v.floor();
            assert(t == (-fv) as real);
            assert(t.floor() == -fv);
        }
        assert(real_dist(n as real, v) == real_dist(m as real, t));
        assert(real_dist(j as real, v) == real_dist((-j) as real, t));
        assert(real_dist(n as real, 0real) == m as real);
        assert(real_dist(j as real, 0real) == real_dist((-j) as real, 0real));
        if m % 2 == 0 {
            let k = m / 2;
            assert(-m == (-k) * 2);
            lemma_mod_multiples_basic(-k, 2);
        }
    } else {
        lemma_round_nonneg_to_int(v, rm, j);
    }
}

/// An integer n with 1 <= n <= 2^M is a finite value of the format (this needs M <= emax).
pub proof fn lemma_int_representable<const E: usize, const M: usize>(n: int) -> (z: GenericFloat<
    E,
    M,
>)
    requires
        GenericFloat::<E, M>::wf_format(),
        1 <= n <= pow2(M as nat),
    ensures
        z.wf(),
        z.is_finite(),
        !z.is_zero(),
        !z.sign_bit(),
        z.value() == n as real,
{
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(M as nat);
    lemma_pow2_unfold((M + 1) as nat);
    let k = ilog2_int(n);
    lemma_ilog2_int(n);
    if k > M as int {
        lemma_pow2_strictly_increases(M as nat, k as nat);
    }
    assert(0 <= k <= M as int);
    let shift = (M as int - k) as nat;
    lemma_pow2_pos(shift);
    let sig = n * pow2(shift);
    lemma_pow2_adds(k as nat, shift);
    lemma_pow2_adds((k + 1) as nat, shift);
    assert(k as nat + shift == M as nat);
    assert((k + 1) as nat + shift == (M + 1) as nat);
    assert(pm <= sig < 2 * pm) by (nonlinear_arith)
        requires
            pow2(k as nat) <= n < pow2((k + 1) as nat),
            sig == n * pow2(shift),
            pow2(shift) > 0,
            pow2(k as nat) * pow2(shift) == pm,
            pow2((k + 1) as nat) * pow2(shift) == 2 * pm,
    ;
    lemma_overflow_threshold::<E, M>();
    let bias = GenericFloat::<E, M>::bias();
    let be = k + bias;
    assert(1 <= be < GenericFloat::<E, M>::max_biased_exponent());
    lemma_pow2_pos(E as nat);
    let z = GenericFloat::<E, M>::from_fields(false, be, sig - pm);
    lemma_from_fields::<E, M>(false, be, sig - pm);
    assert(z.significand() == sig);
    assert(z.quantum() == -(shift as int));
    lemma_pow2r_add(shift as int, -(shift as int));
    lemma2_to64();
    assert(pow2r(0) == 1real);
    assert(pow2r(shift as int) == pow2(shift) as real);
    assert((sig as real) * pow2r(-(shift as int)) == n as real) by (nonlinear_arith)
        requires
            sig == n * pow2(shift),
            pow2r(shift as int) == pow2(shift) as real,
            pow2r(shift as int + -(shift as int)) == pow2r(shift as int) * pow2r(-(shift as int)),
            pow2r(0) == 1real,
            shift as int + -(shift as int) == 0,
    ;
    z
}

/// The integer round_to_integral rounds a finite nonzero x to, by the mode and the sign: the
/// magnitude a of x, the integer n it rounds to, and n with the sign of x is round_int.
pub proof fn lemma_round_to_integral_int<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    rm: RoundingMode,
)
    requires
        x.wf(),
        x.is_finite(),
        !x.is_zero(),
    ensures
        ({
            let neg = x.sign_bit();
            let a = if neg {
                0real - x.value()
            } else {
                x.value()
            };
            let n = round_nonneg_to_int(a, rm, neg);
            &&& a > 0real
            &&& a.floor() <= n <= a.floor() + 1
            &&& a == a.floor() as real ==> n == a.floor()
            &&& round_int(x.value(), rm) == if neg {
                -n
            } else {
                n
            }
        }),
{
    let neg = x.sign_bit();
    let v = x.value();
    lemma_value_sign(x);
    let a = if neg {
        0real - v
    } else {
        v
    };
    assert(a > 0real);
    let rm2 = if neg {
        rm.neg()
    } else {
        rm
    };
    lemma_round_nonneg_to_int_neg(a, rm);
    lemma_round_nonneg_to_int(a, rm2, 0);
    assert(round_nonneg_to_int(a, rm, neg) == round_nonneg_to_int(a, rm2, false));
}

/// round_to_integral of a finite nonzero x with quantum >= 0 (an integer) is x, in every mode.
pub proof fn lemma_round_to_integral_integer<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    rm: RoundingMode,
)
    requires
        x.wf(),
        x.is_finite(),
        !x.is_zero(),
        x.quantum() >= 0,
    ensures
        x.round_to_integral(rm) == x,
        x.value() == round_int(x.value(), rm) as real,
{
    let neg = x.sign_bit();
    let v = x.value();
    lemma_value_sign(x);
    let jj = lemma_value_on_grid(x, 0);
    lemma2_to64();
    assert(pow2r(0) == 1real);
    assert(v == jj as real) by (nonlinear_arith)
        requires
            v == (jj as real) * pow2r(0),
            pow2r(0) == 1real,
    ;
    let aj: int = if neg {
        -jj
    } else {
        jj
    };
    let a = if neg {
        0real - v
    } else {
        v
    };
    assert(a == aj as real);
    assert(a.floor() == aj);
    lemma_round_to_integral_int(x, rm);
    let n = round_nonneg_to_int(a, rm, neg);
    assert(n == aj && n != 0);
    assert((if neg {
        0real - (n as real)
    } else {
        n as real
    }) == v);
    lemma_round_representable(x, RoundingMode::TowardZero);
}

/// round_to_integral of a finite nonzero x with quantum < 0 (below 2^M): a finite float with the
/// sign bit of x and the value round_int(x.value(), rm). (The integer is at most 2^M, a value of
/// the format because M <= emax.)
pub proof fn lemma_round_to_integral_fraction<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    rm: RoundingMode,
)
    requires
        x.wf(),
        x.is_finite(),
        !x.is_zero(),
        x.quantum() < 0,
    ensures
        x.round_to_integral(rm).wf(),
        x.round_to_integral(rm).is_finite(),
        x.round_to_integral(rm).sign_bit() == x.sign_bit(),
        x.round_to_integral(rm).value() == round_int(x.value(), rm) as real,
{
    let neg = x.sign_bit();
    let v = x.value();
    let y = x.round_to_integral(rm);
    lemma_field_ranges(x);
    lemma_value_sign(x);
    lemma_round_to_integral_int(x, rm);
    let a = if neg {
        0real - v
    } else {
        v
    };
    let n = round_nonneg_to_int(a, rm, neg);
    lemma_value_below(x, 0);
    lemma2_to64();
    let pm = pow2(M as nat);
    assert(pow2r(M as int) == pm as real);
    assert(M as int + 0 == M as int);
    assert(a == real_dist(v, 0real));
    assert(a < pm as real);
    assert(a.floor() < pm);
    assert(0 <= n <= pm);
    if n == 0 {
        lemma_from_fields::<E, M>(neg, 0, 0);
        assert(y == GenericFloat::<E, M>::zero(neg));
        lemma_value_zero(y);
    } else {
        let z = lemma_int_representable::<E, M>(n);
        if neg {
            lemma_neg_value(z);
            let zn = z.neg();
            assert(zn.value() == 0real - (n as real));
            assert(zn.is_finite() && !zn.is_zero());
            lemma_round_representable(zn, RoundingMode::TowardZero);
            assert(y == zn);
        } else {
            lemma_round_representable(z, RoundingMode::TowardZero);
            assert(y == z);
        }
    }
}

/// round_to_integral on every bit pattern, in five classes that cover them all:
/// 1. a NaN gives a NaN;
/// 2. +0 and -0 give themselves;
/// 3. +inf and -inf give themselves;
/// 4. a finite nonzero value with quantum >= 0 (an integer: every value of magnitude at least 2^M
///    is one) gives itself, in every mode;
/// 5. a finite nonzero value with quantum < 0 (of magnitude below 2^M) gives the finite float
///    whose value is round_int(x.value(), rm) (a zero result keeps the sign of x).
/// In classes 2, 4 and 5 the result is finite, has the sign bit of x, and its value is
/// round_int(x.value(), rm), the integer lemma_round_int describes: floor (TowardNegative), ceil
/// (TowardPositive), toward zero (TowardZero), nearest with ties away from zero
/// (NearestTiesToAway) or to even (NearestTiesToEven). That is IEEE 754's roundToIntegral
/// (§5.9), and Rust's floor, ceil, trunc, round and round_ties_even.
pub proof fn lemma_round_to_integral_ieee<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    rm: RoundingMode,
)
    requires
        x.wf(),
    ensures
        x.is_nan() || x.is_zero() || x.is_infinite() || (x.is_finite() && !x.is_zero()
            && x.quantum() >= 0) || (x.is_finite() && !x.is_zero() && x.quantum() < 0),
        x.is_nan() ==> x.round_to_integral(rm).is_nan(),
        x.is_zero() ==> x.round_to_integral(rm) == x,
        x.is_infinite() ==> x.round_to_integral(rm) == x,
        x.is_finite() && !x.is_zero() && x.quantum() >= 0 ==> x.round_to_integral(rm) == x,
        x.is_finite() ==> {
            let y = x.round_to_integral(rm);
            &&& y.wf()
            &&& y.is_finite()
            &&& y.sign_bit() == x.sign_bit()
            &&& y.value() == round_int(x.value(), rm) as real
        },
{
    lemma_field_ranges(x);
    lemma_nan_is_nan::<E, M>();
    if x.is_zero() {
        lemma_value_zero(x);
        assert(round_int(0real, rm) == 0);
    } else if x.is_finite() {
        if x.quantum() >= 0 {
            lemma_round_to_integral_integer(x, rm);
        } else {
            lemma_round_to_integral_fraction(x, rm);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Comparisons and values
// ---------------------------------------------------------------------------------------------
/// The magnitude bits are the biased exponent, then the mantissa field.
pub proof fn lemma_magnitude_fields<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        x.magnitude() == x.biased_exponent() * pow2(M as nat) + x.mantissa_field(),
{
    let pe = pow2(E as nat) as int;
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(E as nat);
    lemma_pow2_pos(M as nat);
    lemma_pow2_adds(M as nat, E as nat);
    assert((E + M) as nat == M as nat + E as nat);
    assert(pow2((E + M) as nat) == pm * pe);
    let b = x.bits as int;
    assert(x.magnitude() == b % (pm * pe));
    lemma_breakdown(b, pm, pe);
    assert(x.biased_exponent() == (b / pm) % pe);
    assert(x.mantissa_field() == b % pm);
    assert(b % (pm * pe) == pm * ((b / pm) % pe) + b % pm);
}

/// The value is 0 exactly for the zeros; otherwise it has the sign of the sign bit.
pub proof fn lemma_value_sign<const E: usize, const M: usize>(x: GenericFloat<E, M>)
    requires
        GenericFloat::<E, M>::wf_format(),
    ensures
        (x.value() == 0real) == x.is_zero(),
        !x.sign_bit() ==> x.value() >= 0real,
        x.sign_bit() ==> x.value() <= 0real,
{
    lemma_field_ranges(x);
    lemma_value_zero(x);
    lemma_pow2_pos(M as nat);
    let sig = x.significand();
    let p = pow2r(x.quantum());
    lemma_pow2r_pos(x.quantum());
    assert(sig >= 0);
    assert((sig as real) * p >= 0real) by (nonlinear_arith)
        requires
            sig >= 0,
            p > 0real,
    ;
    if !x.is_zero() {
        assert(sig >= 1);
        assert((sig as real) * p > 0real) by (nonlinear_arith)
            requires
                sig >= 1,
                p > 0real,
        ;
    }
}

/// Of two values with sign bit 0, the one with the larger magnitude bits has the larger value.
pub proof fn lemma_value_monotone<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        GenericFloat::<E, M>::wf_format(),
        !x.sign_bit(),
        !y.sign_bit(),
        x.magnitude() < y.magnitude(),
    ensures
        x.value() < y.value(),
{
    lemma_field_ranges(x);
    lemma_field_ranges(y);
    lemma_magnitude_fields(x);
    lemma_magnitude_fields(y);
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(M as nat);
    let bex = x.biased_exponent();
    let mx = x.mantissa_field();
    let bey = y.biased_exponent();
    let my = y.mantissa_field();
    // the magnitude bits are lexicographic: biased exponent, then mantissa
    lemma_fundamental_div_mod_converse(x.magnitude(), pm, bex, mx);
    lemma_fundamental_div_mod_converse(y.magnitude(), pm, bey, my);
    lemma_div_is_ordered(x.magnitude(), y.magnitude(), pm);
    assert(bex < bey || (bex == bey && mx < my));
    let sx = x.significand();
    let qx = x.quantum();
    let sy = y.significand();
    let qy = y.quantum();
    lemma_pow2r_pos(qx);
    lemma_pow2r_pos(qy);
    if qx == qy {
        assert(sx < sy);
        assert((sx as real) * pow2r(qx) < (sy as real) * pow2r(qy)) by (nonlinear_arith)
            requires
                sx < sy,
                qx == qy,
                pow2r(qx) > 0real,
        ;
    } else {
        // x is below 2^(M + qy) = 2^M * 2^qy, and y is at least that
        assert(qx < qy && bey >= 1 && sy >= pm);
        lemma_value_below(x, qy);
        lemma_value_sign(x);
        lemma_pow2r_add(M as int, qy);
        assert(pow2r(M as int) == pm as real);
        assert((pm as real) * pow2r(qy) <= (sy as real) * pow2r(qy)) by (nonlinear_arith)
            requires
                pm <= sy,
                pow2r(qy) > 0real,
        ;
    }
}

/// Two values with the same sign bit and the same magnitude bits are the same bits.
pub proof fn lemma_magnitude_same<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        x.wf(),
        y.wf(),
        x.sign_bit() == y.sign_bit(),
        x.magnitude() == y.magnitude(),
    ensures
        x == y,
{
    lemma_field_ranges(x);
    lemma_field_ranges(y);
    lemma_magnitude_fields(x);
    lemma_magnitude_fields(y);
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(M as nat);
    let bex = x.biased_exponent();
    let mx = x.mantissa_field();
    let bey = y.biased_exponent();
    let my = y.mantissa_field();
    lemma_fundamental_div_mod_converse(x.magnitude(), pm, bex, mx);
    lemma_fundamental_div_mod_converse(y.magnitude(), pm, bey, my);
    assert(bex == bey && mx == my);
    lemma_fields_roundtrip(x);
    lemma_fields_roundtrip(y);
}

/// Two finite values are equal exactly when they are the same bits or both zeros.
pub proof fn lemma_value_eq<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        x.wf(),
        y.wf(),
        x.is_finite(),
        y.is_finite(),
    ensures
        (x.value() == y.value()) == (x == y || (x.is_zero() && y.is_zero())),
{
    lemma_value_sign(x);
    lemma_value_sign(y);
    if x.value() == y.value() && !x.is_zero() && !y.is_zero() {
        lemma_round_representable(x, RoundingMode::TowardZero);
        lemma_round_representable(y, RoundingMode::TowardZero);
    }
}

/// For finite values, ieee_lt is < of the values.
pub proof fn lemma_value_lt<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        x.wf(),
        y.wf(),
        x.is_finite(),
        y.is_finite(),
    ensures
        x.ieee_lt(y) == (x.value() < y.value()),
{
    lemma_value_sign(x);
    lemma_value_sign(y);
    lemma_value_eq(x, y);
    if !x.sign_bit() && !y.sign_bit() {
        if x.magnitude() < y.magnitude() {
            lemma_value_monotone(x, y);
        } else if y.magnitude() < x.magnitude() {
            lemma_value_monotone(y, x);
        } else {
            lemma_magnitude_same(x, y);
        }
    } else if x.sign_bit() && y.sign_bit() {
        // mirrored: the negations have sign bit 0, the same magnitude bits, and negated values
        lemma_neg_value(x);
        lemma_neg_value(y);
        let nx = x.neg();
        let ny = y.neg();
        lemma_magnitude_fields(x);
        lemma_magnitude_fields(y);
        lemma_magnitude_fields(nx);
        lemma_magnitude_fields(ny);
        if x.magnitude() > y.magnitude() {
            lemma_value_monotone(ny, nx);
        } else if x.magnitude() < y.magnitude() {
            lemma_value_monotone(nx, ny);
        } else {
            lemma_magnitude_same(x, y);
        }
    }
}

/// An infinity is below (-inf) or above (+inf) every other value that is not a NaN, and equal only
/// to itself.
pub proof fn lemma_compare_infinity<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        x.wf(),
        y.wf(),
        x.is_infinite(),
        !y.is_nan(),
    ensures
        y.is_infinite() && y.sign_bit() == x.sign_bit() ==> x == y,
        x.ieee_eq(y) == (x == y),
        y.ieee_eq(x) == (x == y),
        x.ieee_lt(y) == (x.sign_bit() && x != y),
        y.ieee_lt(x) == (!x.sign_bit() && x != y),
{
    lemma_field_ranges(x);
    lemma_field_ranges(y);
    lemma_magnitude_fields(x);
    lemma_magnitude_fields(y);
    let pm = pow2(M as nat) as int;
    lemma_pow2_pos(M as nat);
    lemma_overflow_threshold::<E, M>();
    let mb = GenericFloat::<E, M>::max_biased_exponent();
    assert(mb == pow2(E as nat) - 1) by {
        lemma_pow2_unfold(E as nat);
    }
    let bey = y.biased_exponent();
    let my = y.mantissa_field();
    assert(x.magnitude() == mb * pm);
    // y's magnitude is at most the infinities', equal only for an infinity
    if bey < mb {
        assert(bey * pm + my < mb * pm) by (nonlinear_arith)
            requires
                bey < mb,
                0 <= my < pm,
        ;
    } else {
        assert(bey == mb && my == 0);
    }
    assert(y.magnitude() <= x.magnitude());
    assert(y.magnitude() == x.magnitude() <==> y.is_infinite());
    if y.is_infinite() && y.sign_bit() == x.sign_bit() {
        lemma_magnitude_same(x, y);
    }
    if x == y {
        assert(y.is_infinite());
    }
}

/// The comparisons on every pair of bit patterns, in three classes that cover them all:
/// 1. x or y a NaN: ieee_eq, ieee_lt, ieee_le, ieee_gt and ieee_ge are all false;
/// 2. x and y finite: they are ==, <, <=, > and >= of the values (so -0 == +0 and neither zero is
///    below the other);
/// 3. neither a NaN, and one an infinity: -inf is below and +inf above every other value, and an
///    infinity equals only itself (ieee_le and ieee_ge are ieee_lt and ieee_gt, or ieee_eq).
/// That is IEEE 754's comparison (§5.11) of the values, extended by -inf < every finite < +inf,
/// with NaN unordered.
pub proof fn lemma_compare_ieee<const E: usize, const M: usize>(
    x: GenericFloat<E, M>,
    y: GenericFloat<E, M>,
)
    requires
        x.wf(),
        y.wf(),
    ensures
        x.is_nan() || y.is_nan() || (x.is_finite() && y.is_finite()) || x.is_infinite()
            || y.is_infinite(),
        x.is_nan() || y.is_nan() ==> !x.ieee_eq(y) && !x.ieee_lt(y) && !x.ieee_le(y),
        x.is_nan() || y.is_nan() ==> !x.ieee_gt(y) && !x.ieee_ge(y),
        x.is_finite() && y.is_finite() ==> {
            &&& x.ieee_eq(y) == (x.value() == y.value())
            &&& x.ieee_lt(y) == (x.value() < y.value())
            &&& x.ieee_le(y) == (x.value() <= y.value())
            &&& x.ieee_gt(y) == (x.value() > y.value())
            &&& x.ieee_ge(y) == (x.value() >= y.value())
        },
        !x.is_nan() && !y.is_nan() && (x.is_infinite() || y.is_infinite()) ==> {
            &&& x.ieee_eq(y) == (x == y)
            &&& x.ieee_lt(y) == (x != y && ((x.is_infinite() && x.sign_bit()) || (y.is_infinite()
                && !y.sign_bit())))
            &&& x.ieee_gt(y) == (x != y && ((y.is_infinite() && y.sign_bit()) || (x.is_infinite()
                && !x.sign_bit())))
        },
{
    lemma_field_ranges(x);
    lemma_field_ranges(y);
    if x.is_finite() && y.is_finite() {
        lemma_value_eq(x, y);
        lemma_value_lt(x, y);
        lemma_value_lt(y, x);
    } else if !x.is_nan() && !y.is_nan() {
        if x.is_infinite() {
            lemma_compare_infinity(x, y);
        }
        if y.is_infinite() {
            lemma_compare_infinity(y, x);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Concrete float types as GenericFloat
// ---------------------------------------------------------------------------------------------
/// A type whose values are the values of the format GenericFloat<E, M>, by their bits.
pub trait Float<const E: usize, const M: usize> {
    spec fn model(&self) -> GenericFloat<E, M>;
}

impl<const E: usize, const M: usize> Float<E, M> for GenericFloat<E, M> {
    open spec fn model(&self) -> GenericFloat<E, M> {
        *self
    }
}

impl Float<5, 10> for f16 {
    open spec fn model(&self) -> GenericFloat<5, 10> {
        GenericFloat { bits: self.to_bits_spec() as u128 }
    }
}

impl Float<8, 23> for f32 {
    open spec fn model(&self) -> GenericFloat<8, 23> {
        GenericFloat { bits: self.to_bits_spec() as u128 }
    }
}

impl Float<11, 52> for f64 {
    open spec fn model(&self) -> GenericFloat<11, 52> {
        GenericFloat { bits: self.to_bits_spec() as u128 }
    }
}

impl Float<8, 7> for core::num::f16b {
    open spec fn model(&self) -> GenericFloat<8, 7> {
        GenericFloat { bits: self.to_bits_spec() as u128 }
    }
}

/// The formats of f16, bfloat16, f32 and f64 are ones the model covers (for the lemmas that
/// require `wf_format()` of a format no value's `wf()` gives, such as a conversion's target).
pub proof fn lemma_wf_format_ieee()
    ensures
        GenericFloat::<5, 10>::wf_format(),
        GenericFloat::<8, 7>::wf_format(),
        GenericFloat::<8, 23>::wf_format(),
        GenericFloat::<11, 52>::wf_format(),
{
    lemma2_to64();
}

// Per-width correspondences, proved from the default encoding's definitions on the bits.
pub proof fn lemma_f16_model(x: f16, y: f16)
    ensures
        x.model().wf(),
        x.model().is_nan() == x.ieee_is_nan(),
        x.model().is_infinite() == x.ieee_is_infinite(),
        x.model().is_finite() == (!x.ieee_is_nan() && !x.ieee_is_infinite()),
        x.model().is_zero() ==> x.model().value() == 0real,
        x.model().is_zero() == x.ieee_is_zero(),
        x.model().is_subnormal() == x.ieee_is_subnormal(),
        x.model().is_normal() == x.ieee_is_normal(),
        x.model().is_negative() == x.ieee_is_negative(),
        x.model().is_positive() == x.ieee_is_positive(),
        x.model().sign_bit() == x.is_sign_negative_spec(),
        x.model().ieee_eq(y.model()) == x.ieee_eq(y),
        x.model().ieee_lt(y.model()) == x.ieee_lt(y),
        x.model().ieee_le(y.model()) == x.ieee_le(y),
        x.model().ieee_gt(y.model()) == x.ieee_gt(y),
        x.model().ieee_ge(y.model()) == x.ieee_ge(y),
        x.model().same_value(y.model()) == x.same_value(y),
        x.model().neg() == x.ieee_neg().model(),
{
    lemma_value_zero(x.model());
    lemma2_to64();
    let m = x.model();
    let b = f16_to_bits(x) as int;
    assert(m.bits as int == b);
    assert(b / 0x8000 == (if b >= 0x8000 {
        1int
    } else {
        0int
    })) by (nonlinear_arith)
        requires
            0 <= b < 2 * 0x8000,
    ;
}

pub proof fn lemma_f32_model(x: f32, y: f32)
    ensures
        x.model().wf(),
        x.model().is_nan() == x.ieee_is_nan(),
        x.model().is_infinite() == x.ieee_is_infinite(),
        x.model().is_finite() == (!x.ieee_is_nan() && !x.ieee_is_infinite()),
        x.model().is_zero() ==> x.model().value() == 0real,
        x.model().is_zero() == x.ieee_is_zero(),
        x.model().is_subnormal() == x.ieee_is_subnormal(),
        x.model().is_normal() == x.ieee_is_normal(),
        x.model().is_negative() == x.ieee_is_negative(),
        x.model().is_positive() == x.ieee_is_positive(),
        x.model().sign_bit() == x.is_sign_negative_spec(),
        x.model().ieee_eq(y.model()) == x.ieee_eq(y),
        x.model().ieee_lt(y.model()) == x.ieee_lt(y),
        x.model().ieee_le(y.model()) == x.ieee_le(y),
        x.model().ieee_gt(y.model()) == x.ieee_gt(y),
        x.model().ieee_ge(y.model()) == x.ieee_ge(y),
        x.model().same_value(y.model()) == x.same_value(y),
        x.model().neg() == x.ieee_neg().model(),
{
    lemma_value_zero(x.model());
    lemma2_to64();
    let m = x.model();
    let b = f32_to_bits(x) as int;
    assert(m.bits as int == b);
    assert(b / 0x8000_0000 == (if b >= 0x8000_0000 {
        1int
    } else {
        0int
    })) by (nonlinear_arith)
        requires
            0 <= b < 2 * 0x8000_0000,
    ;
}

pub proof fn lemma_f64_model(x: f64, y: f64)
    ensures
        x.model().wf(),
        x.model().is_nan() == x.ieee_is_nan(),
        x.model().is_infinite() == x.ieee_is_infinite(),
        x.model().is_finite() == (!x.ieee_is_nan() && !x.ieee_is_infinite()),
        x.model().is_zero() ==> x.model().value() == 0real,
        x.model().is_zero() == x.ieee_is_zero(),
        x.model().is_subnormal() == x.ieee_is_subnormal(),
        x.model().is_normal() == x.ieee_is_normal(),
        x.model().is_negative() == x.ieee_is_negative(),
        x.model().is_positive() == x.ieee_is_positive(),
        x.model().sign_bit() == x.is_sign_negative_spec(),
        x.model().ieee_eq(y.model()) == x.ieee_eq(y),
        x.model().ieee_lt(y.model()) == x.ieee_lt(y),
        x.model().ieee_le(y.model()) == x.ieee_le(y),
        x.model().ieee_gt(y.model()) == x.ieee_gt(y),
        x.model().ieee_ge(y.model()) == x.ieee_ge(y),
        x.model().same_value(y.model()) == x.same_value(y),
        x.model().neg() == x.ieee_neg().model(),
{
    lemma_value_zero(x.model());
    lemma2_to64();
    lemma2_to64_rest();
    let m = x.model();
    let b = f64_to_bits(x) as int;
    assert(m.bits as int == b);
    assert(b / 0x8000_0000_0000_0000 == (if b >= 0x8000_0000_0000_0000 {
        1int
    } else {
        0int
    })) by (nonlinear_arith)
        requires
            0 <= b < 2 * 0x8000_0000_0000_0000,
    ;
}

/// bfloat16 by its bits; its classification and comparisons are those of the widened f32 (core
/// compares bfloat16 values by widening them).
pub proof fn lemma_f16b_model(x: core::num::f16b, y: core::num::f16b)
    ensures
        x.model().wf(),
        x.model().is_nan() == x.is_nan_spec(),
        x.model().is_infinite() == x.is_infinite_spec(),
        x.model().is_finite() == x.is_finite_spec(),
        x.model().is_zero() ==> x.model().value() == 0real,
        x.model().sign_bit() == x.is_sign_negative_spec(),
        x.model().is_nan() == f16b_to_f32(x).ieee_is_nan(),
        x.model().is_infinite() == f16b_to_f32(x).ieee_is_infinite(),
        x.model().is_finite() == (!f16b_to_f32(x).ieee_is_nan() && !f16b_to_f32(
            x,
        ).ieee_is_infinite()),
        x.model().is_zero() == f16b_to_f32(x).ieee_is_zero(),
        x.model().is_subnormal() == f16b_to_f32(x).ieee_is_subnormal(),
        x.model().is_normal() == f16b_to_f32(x).ieee_is_normal(),
        x.model().is_negative() == f16b_to_f32(x).ieee_is_negative(),
        x.model().is_positive() == f16b_to_f32(x).ieee_is_positive(),
        x.model().sign_bit() == f16b_to_f32(x).is_sign_negative_spec(),
        x.model().ieee_eq(y.model()) == f16b_to_f32(x).ieee_eq(f16b_to_f32(y)),
        x.model().ieee_lt(y.model()) == f16b_to_f32(x).ieee_lt(f16b_to_f32(y)),
        x.model().ieee_le(y.model()) == f16b_to_f32(x).ieee_le(f16b_to_f32(y)),
        x.model().ieee_gt(y.model()) == f16b_to_f32(x).ieee_gt(f16b_to_f32(y)),
        x.model().ieee_ge(y.model()) == f16b_to_f32(x).ieee_ge(f16b_to_f32(y)),
        x.model().same_value(y.model()) == x.same_value(y),
{
    lemma_value_zero(x.model());
    broadcast use group_f16b_axioms;

    lemma2_to64();
    lemma_f16b_bits_eq(x, y);
    let m = x.model();
    let b = f16b_to_bits(x) as int;
    assert(m.bits as int == b);
    assert(b / 0x8000 == (if b >= 0x8000 {
        1int
    } else {
        0int
    })) by (nonlinear_arith)
        requires
            0 <= b < 0x10000,
    ;
}

// ---------------------------------------------------------------------------------------------
// The executable square roots
// ---------------------------------------------------------------------------------------------
/// What an executable square root `r` of `x` satisfies; `axiom_sqrt` of the type says what that is.
/// (A relation, not a function: a NaN result has a sign and payload Rust leaves open, RFC 3514.)
pub uninterp spec fn sqrt_ensures<F>(x: F, r: F) -> bool;

// f16::sqrt is core's (unstable `f16`); f32::sqrt and f64::sqrt are std's.
#[cfg(not(verus_verify_core))]
pub assume_specification[ <f16>::sqrt ](x: f16) -> (r: f16)
    ensures
        sqrt_ensures(x, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

#[cfg(all(feature = "std", not(verus_verify_core)))]
pub assume_specification[ <f32>::sqrt ](x: f32) -> (r: f32)
    ensures
        sqrt_ensures(x, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

#[cfg(all(feature = "std", not(verus_verify_core)))]
pub assume_specification[ <f64>::sqrt ](x: f64) -> (r: f64)
    ensures
        sqrt_ensures(x, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

// ---------------------------------------------------------------------------------------------
// The executable fused multiply-adds
// ---------------------------------------------------------------------------------------------
/// What an executable `x.mul_add(a, b)` = `r` satisfies; `axiom_mul_add` of f32 and f64 says what
/// that is. f16 has no axiom yet: where LLVM has no f16 fma it computes in f32 and rounds back,
/// and for fma (unlike sqrt) that double rounding can change the result.
pub uninterp spec fn mul_add_ensures<F>(x: F, a: F, b: F, r: F) -> bool;

// f16::mul_add is core's (unstable `f16`); f32::mul_add and f64::mul_add are std's.
#[cfg(not(verus_verify_core))]
pub assume_specification[ <f16>::mul_add ](x: f16, a: f16, b: f16) -> (r: f16)
    ensures
        mul_add_ensures(x, a, b, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

#[cfg(all(feature = "std", not(verus_verify_core)))]
pub assume_specification[ <f32>::mul_add ](x: f32, a: f32, b: f32) -> (r: f32)
    ensures
        mul_add_ensures(x, a, b, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

#[cfg(all(feature = "std", not(verus_verify_core)))]
pub assume_specification[ <f64>::mul_add ](x: f64, a: f64, b: f64) -> (r: f64)
    ensures
        mul_add_ensures(x, a, b, r),
    opens_invariants none
    no_unwind
    allocates
        0int,
    deallocates
        0,
;

} // verus!
// ---------------------------------------------------------------------------------------------
// The builtin ieee operations of f16, f32 and f64 as the model (trusted; called explicitly)
// ---------------------------------------------------------------------------------------------
// The builtin operations round to nearest, ties to even (in `by(bit_vector)` they are SMT-LIB's
// fp.add RNE, ..). Each axiom says that the bits of a builtin result are the model's result, up to
// `same_value` where the result can be a NaN (`bit_vector` gives every NaN result one unknown
// pattern). They are not in a broadcast group: a proof that wants one calls it. A wrong model would
// make these inconsistent with `by(bit_vector)` facts; the tests in float_model.rs check the
// boundary cases in both (zero signs, the overflow tie, subnormals, the special values).
// `$mul_add`, when given, names the axiom for the executable `mul_add` (f32 and f64 only).
macro_rules! float_model_axioms {
    (
        $fN:ty,
        $E:literal,
        $M:literal,
        $mod:ident,
        [$(($iN:ty, $from_int:ident)),*]
        $(, $mul_add:ident)?
    ) => {
        verus! {

        pub mod $mod {
            use super::*;

            pub axiom fn axiom_add(x: $fN, y: $fN)
                ensures
                    x.ieee_add(y).model().same_value(
                        x.model().add(y.model(), RoundingMode::NearestTiesToEven),
                    ),
            ;

            pub axiom fn axiom_sub(x: $fN, y: $fN)
                ensures
                    x.ieee_sub(y).model().same_value(
                        x.model().sub(y.model(), RoundingMode::NearestTiesToEven),
                    ),
            ;

            pub axiom fn axiom_mul(x: $fN, y: $fN)
                ensures
                    x.ieee_mul(y).model().same_value(
                        x.model().mul(y.model(), RoundingMode::NearestTiesToEven),
                    ),
            ;

            pub axiom fn axiom_div(x: $fN, y: $fN)
                ensures
                    x.ieee_div(y).model().same_value(
                        x.model().div(y.model(), RoundingMode::NearestTiesToEven),
                    ),
            ;

            /// floor, ceil, round (ties away), round_ties_even, trunc
            pub axiom fn axiom_round_to_integral(x: $fN)
                ensures
                    x.ieee_floor().model().same_value(
                        x.model().round_to_integral(RoundingMode::TowardNegative),
                    ),
                    x.ieee_ceil().model().same_value(
                        x.model().round_to_integral(RoundingMode::TowardPositive),
                    ),
                    x.ieee_round().model().same_value(
                        x.model().round_to_integral(RoundingMode::NearestTiesToAway),
                    ),
                    x.ieee_round_ties_even().model().same_value(
                        x.model().round_to_integral(RoundingMode::NearestTiesToEven),
                    ),
                    x.ieee_trunc().model().same_value(
                        x.model().round_to_integral(RoundingMode::TowardZero),
                    ),
            ;

            /// The executable `sqrt` is IEEE's squareRoot, rounding to nearest, ties to even (std
            /// documents it so; lemma_sqrt_ieee says what that is on every bit pattern).
            pub axiom fn axiom_sqrt(x: $fN, r: $fN)
                requires
                    sqrt_ensures(x, r),
                ensures
                    r.model().same_value(x.model().sqrt(RoundingMode::NearestTiesToEven)),
            ;

            $(
            /// The executable `mul_add` is IEEE's fusedMultiplyAdd, `x * a + b` rounded once to
            /// nearest, ties to even (std: "the rounded infinite-precision result", specified by
            /// IEEE 754 as `fusedMultiplyAdd`).
            pub axiom fn $mul_add(x: $fN, a: $fN, b: $fN, r: $fN)
                requires
                    mul_add_ensures(x, a, b, r),
                ensures
                    r.model().same_value(
                        x.model().mul_add(a.model(), b.model(), RoundingMode::NearestTiesToEven),
                    ),
            ;
            )?

            /// `r as fN` rounds to nearest, ties to even (never a NaN).
            pub axiom fn axiom_from_real(r: real)
                ensures
                    ieee_float_cast::<real, $fN>(r).model() == GenericFloat::<$E, $M>::round_real(
                        r,
                        RoundingMode::NearestTiesToEven,
                    ),
            ;

            /// `x as real` of a finite x is its value.
            pub axiom fn axiom_to_real(x: $fN)
                ensures
                    !x.ieee_is_nan() && !x.ieee_is_infinite() ==> ieee_float_cast::<$fN, real>(x)
                        == x.model().value(),
            ;

            $(
            /// `n as fN` rounds to nearest, ties to even.
            pub axiom fn $from_int(n: $iN)
                ensures
                    ieee_float_cast::<$iN, $fN>(n).model() == GenericFloat::<$E, $M>::from_int(
                        n as int,
                        RoundingMode::NearestTiesToEven,
                    ),
            ;
            )*

        }

        } // verus!
    };
}

float_model_axioms!(
    f16,
    5,
    10,
    f16_axioms,
    [
        (u8, axiom_from_u8),
        (u16, axiom_from_u16),
        (u32, axiom_from_u32),
        (u64, axiom_from_u64),
        (u128, axiom_from_u128),
        (usize, axiom_from_usize),
        (i8, axiom_from_i8),
        (i16, axiom_from_i16),
        (i32, axiom_from_i32),
        (i64, axiom_from_i64),
        (i128, axiom_from_i128),
        (isize, axiom_from_isize)
    ]
);
float_model_axioms!(
    f32,
    8,
    23,
    f32_axioms,
    [
        (u8, axiom_from_u8),
        (u16, axiom_from_u16),
        (u32, axiom_from_u32),
        (u64, axiom_from_u64),
        (u128, axiom_from_u128),
        (usize, axiom_from_usize),
        (i8, axiom_from_i8),
        (i16, axiom_from_i16),
        (i32, axiom_from_i32),
        (i64, axiom_from_i64),
        (i128, axiom_from_i128),
        (isize, axiom_from_isize)
    ],
    axiom_mul_add
);
float_model_axioms!(
    f64,
    11,
    52,
    f64_axioms,
    [
        (u8, axiom_from_u8),
        (u16, axiom_from_u16),
        (u32, axiom_from_u32),
        (u64, axiom_from_u64),
        (u128, axiom_from_u128),
        (usize, axiom_from_usize),
        (i8, axiom_from_i8),
        (i16, axiom_from_i16),
        (i32, axiom_from_i32),
        (i64, axiom_from_i64),
        (i128, axiom_from_i128),
        (isize, axiom_from_isize)
    ],
    axiom_mul_add
);

verus! {

/// Conversions between f16, f32 and f64 round to nearest, ties to even (a NaN gives some NaN).
pub axiom fn axiom_convert_f16_f32(x: f16, y: f32)
    ensures
        ieee_float_cast::<f16, f32>(x).model().same_value(
            x.model().convert::<8, 23>(RoundingMode::NearestTiesToEven),
        ),
        ieee_float_cast::<f32, f16>(y).model().same_value(
            y.model().convert::<5, 10>(RoundingMode::NearestTiesToEven),
        ),
;

pub axiom fn axiom_convert_f16_f64(x: f16, y: f64)
    ensures
        ieee_float_cast::<f16, f64>(x).model().same_value(
            x.model().convert::<11, 52>(RoundingMode::NearestTiesToEven),
        ),
        ieee_float_cast::<f64, f16>(y).model().same_value(
            y.model().convert::<5, 10>(RoundingMode::NearestTiesToEven),
        ),
;

pub axiom fn axiom_convert_f32_f64(x: f32, y: f64)
    ensures
        ieee_float_cast::<f32, f64>(x).model().same_value(
            x.model().convert::<11, 52>(RoundingMode::NearestTiesToEven),
        ),
        ieee_float_cast::<f64, f32>(y).model().same_value(
            y.model().convert::<8, 23>(RoundingMode::NearestTiesToEven),
        ),
;

} // verus!
