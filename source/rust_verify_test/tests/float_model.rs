#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork (fip+float P3): vstd::float_model. The boundary probes compute results both in the model
// (through the trusted per-width axioms) and in `by(bit_vector)` (SMT-LIB floating point), so a
// wrong model would make them contradict; `boundaries_sentinel` gives each probe `ensures false`,
// which must fail, so the facts in each probe are consistent. The theorems themselves are proved
// in vstd; these tests use them, and each mutant has a true twin in `theorems`, proved in the same
// context.

test_verify_one_file_with_options! {
    #[test] boundaries ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::arithmetic::power2::*;
        verus! {
        type F16Model = GenericFloat<5, 10>;

        /// The overflow tie of f16: 65520 is halfway between 65504 (odd significand) and 2^16.
        proof fn round_examples()
            ensures
                F16Model::round_real(65520real, RoundingMode::NearestTiesToEven) == F16Model::infinity(false),
                F16Model::round_real(65520real, RoundingMode::TowardZero) == F16Model::max_finite(false),
        {
            lemma2_to64();
            lemma_pow2r_succ(15);
            lemma_ilog2r_unique(65520real, 15);
            lemma_pow2r_neg(5);
            assert(F16Model::bias() == 15);
            assert(F16Model::min_quantum() == -24);
            assert(pow2(5) == 32);
            assert(pow2r(-5) == 1real / 32real);
            assert(65520real * (1real / 32real) == 2047.5real) by (nonlinear_arith);
            assert(65520real * pow2r(-5) == 2047.5real);
            assert(round_nonneg_to_int(2047.5real, RoundingMode::NearestTiesToEven, false) == 2048);
            assert(round_nonneg_to_int(2047.5real, RoundingMode::TowardZero, false) == 2047);
            assert(F16Model::round_real(65520real, RoundingMode::NearestTiesToEven) == F16Model::infinity(false));
            assert(F16Model::round_real(65520real, RoundingMode::TowardZero) == F16Model::max_finite(false));
            assert(F16Model::infinity(false).bits == 0x7c00);
            assert(F16Model::max_finite(false).bits == 0x7bff);
        }

        pub open spec fn rne() -> RoundingMode {
            RoundingMode::NearestTiesToEven
        }

        proof fn probe_neg_zero_sum() {
            lemma2_to64();
            let x = -0.0f16;
            f16_axioms::axiom_add(x, x);
            lemma_f16_model(x, x);
            assert(x.model().is_zero() && x.model().sign_bit());
            assert(x.model().add(x.model(), rne()) == F16Model::zero(true));
            assert(F16Model::zero(true).bits == 0x8000);
            assert(f16_to_bits((-0.0f16).ieee_add(-0.0f16)) == 0x8000u16) by (bit_vector);
            assert(x.ieee_add(x).model().bits == 0x8000);
        }

        proof fn probe_cancellation() {
            lemma2_to64();
            let x = 1.0f16;
            f16_axioms::axiom_sub(x, x);
            lemma_f16_model(x, x);
            lemma_neg_value(x.model());
            assert(x.model().neg().value() == 0real - x.model().value());
            assert(x.model().sub(x.model(), rne()) == F16Model::zero(false));
            assert(f16_to_bits(1.0f16.ieee_sub(1.0f16)) == 0u16) by (bit_vector);
            assert(x.ieee_sub(x).model().bits == 0);
        }

        proof fn probe_zero_times_inf() {
            lemma2_to64();
            let z = 0.0f16;
            let i = spec_literal_decimal::<f16>("inf");
            f16_axioms::axiom_mul(z, i);
            assert(z.model().mul(i.model(), rne()) == F16Model::nan());
            assert(F16Model::nan().is_nan());
            assert(z.ieee_mul(i).model().is_nan());
            assert(0.0f16.ieee_mul(spec_literal_decimal::<f16>("inf")).ieee_is_nan()) by (bit_vector);
        }

        proof fn probe_div_by_neg_zero() {
            lemma2_to64();
            let x = 1.0f16;
            let z = -0.0f16;
            f16_axioms::axiom_div(x, z);
            assert(x.model().div(z.model(), rne()) == F16Model::infinity(true));
            assert(F16Model::infinity(true).bits == 0xfc00);
            assert(f16_to_bits(1.0f16.ieee_div(-0.0f16)) == 0xfc00u16) by (bit_vector);
            assert(x.ieee_div(z).model().bits == 0xfc00);
        }

        proof fn probe_overflow_tie() {
            lemma2_to64();
            let x = 65504.0f16;
            let y = 16.0f16;
            f16_axioms::axiom_add(x, y);
            lemma_f16_model(x, y);
            lemma_f16_model(y, x);
            assert(x.model().bits == 0x7bff);
            assert(y.model().bits == 0x4c00);
            assert(x.model().significand() == 2047 && x.model().quantum() == 5);
            assert(y.model().significand() == 1024 && y.model().quantum() == -6);
            lemma_pow2r_neg(6);
            assert(pow2r(5) == 32real);
            assert(pow2r(-6) == 1real / 64real);
            let (sx, qx, sy, qy) = (x.model().significand(), x.model().quantum(), y.model().significand(), y.model().quantum());
            assert((sx as real) * pow2r(qx) == 65504real) by (nonlinear_arith)
                requires
                    sx == 2047,
                    pow2r(qx) == 32real,
            ;
            assert((sy as real) * pow2r(qy) == 16real) by (nonlinear_arith)
                requires
                    sy == 1024,
                    pow2r(qy) == 1real / 64real,
            ;
            assert(!x.model().sign_bit() && !y.model().sign_bit());
            assert(x.model().value() == 65504real);
            assert(y.model().value() == 16real);
            round_examples();
            assert(x.model().add(y.model(), rne()) == F16Model::infinity(false));
            assert(65504.0f16.ieee_add(16.0f16).ieee_is_infinite() && !65504.0f16.ieee_add(16.0f16).ieee_is_negative()) by (bit_vector);
            assert(x.ieee_add(y).model().bits == 0x7c00);
        }

        proof fn probe_subnormal_tie() {
            lemma2_to64();
            let s = spec_literal_decimal::<f16>("0.000000059604645");
            let two = 2.0f16;
            f16_axioms::axiom_div(s, two);
            lemma_f16_model(s, two);
            lemma_f16_model(two, s);
            assert(s.model().bits == 1);
            assert(s.model().significand() == 1 && s.model().quantum() == -24);
            assert(two.model().significand() == 1024 && two.model().quantum() == -9);
            lemma_pow2r_neg(24);
            lemma_pow2r_neg(9);
            lemma_pow2r_neg(25);
            let v = s.model().value();
            let w = two.model().value();
            assert(pow2(9) == 512 && pow2(24) == 0x100_0000 && pow2(25) == 0x200_0000);
            assert(!s.model().sign_bit() && !two.model().sign_bit());
            let (ss, qs, st, qt) = (s.model().significand(), s.model().quantum(), two.model().significand(), two.model().quantum());
            assert(v == (ss as real) * pow2r(qs));
            assert(w == (st as real) * pow2r(qt));
            assert(v == 1real / 0x100_0000 as real) by (nonlinear_arith)
                requires
                    ss == 1,
                    pow2r(qs) == 1real / 0x100_0000 as real,
                    v == (ss as real) * pow2r(qs),
            ;
            assert(w == 2real) by (nonlinear_arith)
                requires
                    st == 1024,
                    pow2r(qt) == 1real / 512real,
                    w == (st as real) * pow2r(qt),
            ;
            assert(v / w == 1real / 0x200_0000 as real) by (nonlinear_arith)
                requires
                    v == 1real / 0x100_0000 as real,
                    w == 2real,
            ;
            lemma_pow2r_succ(-25);
            // v / w is in [2^-25, 2^-24), with 2^-25 = 1 / pow2(25) made a constant
            assert(pow2r(-25) <= v / w && v / w < 2real * pow2r(-25)) by (nonlinear_arith)
                requires
                    v / w == 1real / 0x200_0000 as real,
                    pow2r(-25) == 1real / (pow2(25) as real),
                    pow2(25) == 0x200_0000,
            ;
            lemma_ilog2r_unique(v / w, -25);
            assert(F16Model::min_quantum() == -24);
            assert(pow2r(24) == 0x100_0000 as real);
            assert((v / w) * pow2r(24) == 0.5real) by (nonlinear_arith)
                requires
                    v / w == 1real / 0x200_0000 as real,
                    pow2r(24) == 0x100_0000 as real,
            ;
            assert(round_nonneg_to_int(0.5real, rne(), false) == 0);
            assert(s.model().div(two.model(), rne()) == F16Model::zero(false));
            assert(f16_to_bits(spec_literal_decimal::<f16>("0.000000059604645").ieee_div(2.0f16)) == 0u16) by (bit_vector);
            assert(s.ieee_div(two).model().bits == 0);
        }

        /// ceil(-0.5) is -0: a zero result of round_to_integral keeps the sign.
        proof fn probe_ceil_neg_half() {
            lemma2_to64();
            let x = -0.5f16;
            f16_axioms::axiom_round_to_integral(x);
            lemma_f16_model(x, x);
            assert(x.model().bits == 0xb800);
            assert(x.model().significand() == 1024 && x.model().quantum() == -11);
            lemma_pow2r_neg(11);
            assert(pow2r(-11) == 1real / 2048real);
            assert(1024real * (1real / 2048real) == 0.5real) by (nonlinear_arith);
            assert(x.model().value() == -0.5real);
            assert(round_nonneg_to_int(0.5real, RoundingMode::TowardPositive, true) == 0);
            assert(x.model().round_to_integral(RoundingMode::TowardPositive) == F16Model::zero(true));
            assert(F16Model::zero(true).bits == 0x8000);
            assert(f16_to_bits((-0.5f16).ieee_ceil()) == 0x8000u16) by (bit_vector);
            assert(x.ieee_ceil().model().bits == 0x8000);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] boundaries_sentinel ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::arithmetic::power2::*;
        verus! {
        type F16Model = GenericFloat<5, 10>;

        /// The overflow tie of f16: 65520 is halfway between 65504 (odd significand) and 2^16.
        proof fn round_examples()
            ensures
                F16Model::round_real(65520real, RoundingMode::NearestTiesToEven) == F16Model::infinity(false),
                F16Model::round_real(65520real, RoundingMode::TowardZero) == F16Model::max_finite(false),
        {
            lemma2_to64();
            lemma_pow2r_succ(15);
            lemma_ilog2r_unique(65520real, 15);
            lemma_pow2r_neg(5);
            assert(F16Model::bias() == 15);
            assert(F16Model::min_quantum() == -24);
            assert(pow2(5) == 32);
            assert(pow2r(-5) == 1real / 32real);
            assert(65520real * (1real / 32real) == 2047.5real) by (nonlinear_arith);
            assert(65520real * pow2r(-5) == 2047.5real);
            assert(round_nonneg_to_int(2047.5real, RoundingMode::NearestTiesToEven, false) == 2048);
            assert(round_nonneg_to_int(2047.5real, RoundingMode::TowardZero, false) == 2047);
            assert(F16Model::round_real(65520real, RoundingMode::NearestTiesToEven) == F16Model::infinity(false));
            assert(F16Model::round_real(65520real, RoundingMode::TowardZero) == F16Model::max_finite(false));
            assert(F16Model::infinity(false).bits == 0x7c00);
            assert(F16Model::max_finite(false).bits == 0x7bff);
        }

        pub open spec fn rne() -> RoundingMode {
            RoundingMode::NearestTiesToEven
        }

        proof fn probe_neg_zero_sum()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let x = -0.0f16;
            f16_axioms::axiom_add(x, x);
            lemma_f16_model(x, x);
            assert(x.model().is_zero() && x.model().sign_bit());
            assert(x.model().add(x.model(), rne()) == F16Model::zero(true));
            assert(F16Model::zero(true).bits == 0x8000);
            assert(f16_to_bits((-0.0f16).ieee_add(-0.0f16)) == 0x8000u16) by (bit_vector);
            assert(x.ieee_add(x).model().bits == 0x8000);
        }

        proof fn probe_cancellation()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let x = 1.0f16;
            f16_axioms::axiom_sub(x, x);
            lemma_f16_model(x, x);
            lemma_neg_value(x.model());
            assert(x.model().neg().value() == 0real - x.model().value());
            assert(x.model().sub(x.model(), rne()) == F16Model::zero(false));
            assert(f16_to_bits(1.0f16.ieee_sub(1.0f16)) == 0u16) by (bit_vector);
            assert(x.ieee_sub(x).model().bits == 0);
        }

        proof fn probe_zero_times_inf()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let z = 0.0f16;
            let i = spec_literal_decimal::<f16>("inf");
            f16_axioms::axiom_mul(z, i);
            assert(z.model().mul(i.model(), rne()) == F16Model::nan());
            assert(F16Model::nan().is_nan());
            assert(z.ieee_mul(i).model().is_nan());
            assert(0.0f16.ieee_mul(spec_literal_decimal::<f16>("inf")).ieee_is_nan()) by (bit_vector);
        }

        proof fn probe_div_by_neg_zero()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let x = 1.0f16;
            let z = -0.0f16;
            f16_axioms::axiom_div(x, z);
            assert(x.model().div(z.model(), rne()) == F16Model::infinity(true));
            assert(F16Model::infinity(true).bits == 0xfc00);
            assert(f16_to_bits(1.0f16.ieee_div(-0.0f16)) == 0xfc00u16) by (bit_vector);
            assert(x.ieee_div(z).model().bits == 0xfc00);
        }

        proof fn probe_overflow_tie()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let x = 65504.0f16;
            let y = 16.0f16;
            f16_axioms::axiom_add(x, y);
            lemma_f16_model(x, y);
            lemma_f16_model(y, x);
            assert(x.model().bits == 0x7bff);
            assert(y.model().bits == 0x4c00);
            assert(x.model().significand() == 2047 && x.model().quantum() == 5);
            assert(y.model().significand() == 1024 && y.model().quantum() == -6);
            lemma_pow2r_neg(6);
            assert(pow2r(5) == 32real);
            assert(pow2r(-6) == 1real / 64real);
            let (sx, qx, sy, qy) = (x.model().significand(), x.model().quantum(), y.model().significand(), y.model().quantum());
            assert((sx as real) * pow2r(qx) == 65504real) by (nonlinear_arith)
                requires
                    sx == 2047,
                    pow2r(qx) == 32real,
            ;
            assert((sy as real) * pow2r(qy) == 16real) by (nonlinear_arith)
                requires
                    sy == 1024,
                    pow2r(qy) == 1real / 64real,
            ;
            assert(!x.model().sign_bit() && !y.model().sign_bit());
            assert(x.model().value() == 65504real);
            assert(y.model().value() == 16real);
            round_examples();
            assert(x.model().add(y.model(), rne()) == F16Model::infinity(false));
            assert(65504.0f16.ieee_add(16.0f16).ieee_is_infinite() && !65504.0f16.ieee_add(16.0f16).ieee_is_negative()) by (bit_vector);
            assert(x.ieee_add(y).model().bits == 0x7c00);
        }

        proof fn probe_subnormal_tie()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let s = spec_literal_decimal::<f16>("0.000000059604645");
            let two = 2.0f16;
            f16_axioms::axiom_div(s, two);
            lemma_f16_model(s, two);
            lemma_f16_model(two, s);
            assert(s.model().bits == 1);
            assert(s.model().significand() == 1 && s.model().quantum() == -24);
            assert(two.model().significand() == 1024 && two.model().quantum() == -9);
            lemma_pow2r_neg(24);
            lemma_pow2r_neg(9);
            lemma_pow2r_neg(25);
            let v = s.model().value();
            let w = two.model().value();
            assert(pow2(9) == 512 && pow2(24) == 0x100_0000 && pow2(25) == 0x200_0000);
            assert(!s.model().sign_bit() && !two.model().sign_bit());
            let (ss, qs, st, qt) = (s.model().significand(), s.model().quantum(), two.model().significand(), two.model().quantum());
            assert(v == (ss as real) * pow2r(qs));
            assert(w == (st as real) * pow2r(qt));
            assert(v == 1real / 0x100_0000 as real) by (nonlinear_arith)
                requires
                    ss == 1,
                    pow2r(qs) == 1real / 0x100_0000 as real,
                    v == (ss as real) * pow2r(qs),
            ;
            assert(w == 2real) by (nonlinear_arith)
                requires
                    st == 1024,
                    pow2r(qt) == 1real / 512real,
                    w == (st as real) * pow2r(qt),
            ;
            assert(v / w == 1real / 0x200_0000 as real) by (nonlinear_arith)
                requires
                    v == 1real / 0x100_0000 as real,
                    w == 2real,
            ;
            lemma_pow2r_succ(-25);
            // v / w is in [2^-25, 2^-24), with 2^-25 = 1 / pow2(25) made a constant
            assert(pow2r(-25) <= v / w && v / w < 2real * pow2r(-25)) by (nonlinear_arith)
                requires
                    v / w == 1real / 0x200_0000 as real,
                    pow2r(-25) == 1real / (pow2(25) as real),
                    pow2(25) == 0x200_0000,
            ;
            lemma_ilog2r_unique(v / w, -25);
            assert(F16Model::min_quantum() == -24);
            assert(pow2r(24) == 0x100_0000 as real);
            assert((v / w) * pow2r(24) == 0.5real) by (nonlinear_arith)
                requires
                    v / w == 1real / 0x200_0000 as real,
                    pow2r(24) == 0x100_0000 as real,
            ;
            assert(round_nonneg_to_int(0.5real, rne(), false) == 0);
            assert(s.model().div(two.model(), rne()) == F16Model::zero(false));
            assert(f16_to_bits(spec_literal_decimal::<f16>("0.000000059604645").ieee_div(2.0f16)) == 0u16) by (bit_vector);
            assert(s.ieee_div(two).model().bits == 0);
        }

        proof fn probe_ceil_neg_half()
            ensures
                false, // FAILS
        {
            lemma2_to64();
            let x = -0.5f16;
            f16_axioms::axiom_round_to_integral(x);
            lemma_f16_model(x, x);
            assert(x.model().bits == 0xb800);
            assert(x.model().significand() == 1024 && x.model().quantum() == -11);
            lemma_pow2r_neg(11);
            assert(pow2r(-11) == 1real / 2048real);
            assert(1024real * (1real / 2048real) == 0.5real) by (nonlinear_arith);
            assert(x.model().value() == -0.5real);
            assert(round_nonneg_to_int(0.5real, RoundingMode::TowardPositive, true) == 0);
            assert(x.model().round_to_integral(RoundingMode::TowardPositive) == F16Model::zero(true));
            assert(F16Model::zero(true).bits == 0x8000);
            assert(f16_to_bits((-0.5f16).ieee_ceil()) == 0x8000u16) by (bit_vector);
            assert(x.ieee_ceil().model().bits == 0x8000);
        }

        }
    } => Err(err) => assert_fails(err, 7)
}

test_verify_one_file_with_options! {
    #[test] theorems ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::std_specs::bfloat::*;
        use vstd::arithmetic::power2::*;
        verus! {
        // widening is exact: f16 to f32, and bfloat16 to f32 is core's widening
        proof fn widen(x: f16, b: core::num::f16b) {
            lemma_wf_format_ieee();
            lemma_f16_model(x, x);
            lemma_convert_widening::<5, 10, 8, 23>(x.model(), RoundingMode::TowardZero);
            assert(!x.ieee_is_nan() ==> x.model().convert::<8, 23>(RoundingMode::TowardZero)
                == x.model().convert::<8, 23>(RoundingMode::NearestTiesToEven));
            lemma_f16b_widen_is_convert(b, RoundingMode::TowardPositive);
        }
        proof fn representable(x: f32) {
            lemma_f32_model(x, x);
            if !x.ieee_is_nan() && !x.ieee_is_infinite() && !x.ieee_is_zero() {
                lemma_round_representable(x.model(), RoundingMode::TowardNegative);
                assert(GenericFloat::<8, 23>::round_real(x.model().value(), RoundingMode::TowardNegative)
                    == x.model());
            }
        }
        // round to nearest: no f64 is nearer to a than the rounded a
        proof fn nearest(a: real, z: f64)
            requires
                0real < a < GenericFloat::<11, 52>::overflow_threshold(),
                !z.ieee_is_nan() && !z.ieee_is_infinite(),
        {
            lemma_f64_model(z, z);
            lemma_round_real_nearest::<11, 52>(a, z.model());
            let y = GenericFloat::<11, 52>::round_real(a, RoundingMode::NearestTiesToEven);
            assert(real_dist(y.value(), a) <= real_dist(z.model().value(), a));
        }
        // sqrt of a positive finite f32 is the nearest f32 to the root
        proof fn sqrt_nearest(x: f32, s: real, z: f32)
            requires
                !x.ieee_is_nan() && !x.ieee_is_infinite() && !x.ieee_is_zero() && !x.ieee_is_negative(),
                s >= 0real && s * s == x.model().value(),
                !z.ieee_is_nan() && !z.ieee_is_infinite(),
        {
            lemma_f32_model(x, x);
            lemma_f32_model(z, z);
            lemma_sqrt_ieee(x.model(), s, z.model());
            let y = x.model().sqrt(RoundingMode::NearestTiesToEven);
            assert(y.is_finite() && !y.sign_bit());
            assert(real_dist(y.value(), s) <= real_dist(z.model().value(), s));
        }
        // the true twins of the first two mutants
        proof fn tie_is_inf() {
            lemma2_to64();
            lemma_pow2r_succ(15);
            lemma_ilog2r_unique(65520real, 15);
            lemma_pow2r_neg(5);
            assert(pow2r(-5) == 1real / 32real);
            assert(65520real * (1real / 32real) == 2047.5real) by (nonlinear_arith);
            assert(GenericFloat::<5, 10>::infinity(false) != GenericFloat::<5, 10>::max_finite(false));
            assert(GenericFloat::<5, 10>::round_real(65520real, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::infinity(false));
        }
        proof fn zero_sum_is_pos() {
            lemma2_to64();
            let pz = GenericFloat::<5, 10>::zero(false);
            let nz = GenericFloat::<5, 10>::zero(true);
            lemma_value_zero(pz);
            lemma_value_zero(nz);
            assert(pz != nz);
            assert(pz.add(nz, RoundingMode::NearestTiesToEven) == pz);
        }
        // floor of a finite f32: its value is the integer at or below, with the sign of x
        proof fn floor_bounds(x: f32)
            requires
                !x.ieee_is_nan() && !x.ieee_is_infinite(),
            ensures
                x.ieee_floor().model().value() <= x.model().value() < x.ieee_floor().model().value() + 1real,
                x.ieee_floor().is_sign_negative_spec() == x.is_sign_negative_spec(),
        {
            f32_axioms::axiom_round_to_integral(x);
            lemma_f32_model(x, x);
            lemma_f32_model(x.ieee_floor(), x.ieee_floor());
            lemma_round_to_integral_ieee(x.model(), RoundingMode::TowardNegative);
            lemma_round_int(x.model().value(), RoundingMode::TowardNegative, 0);
        }
        // the integer rounding of each mode, at a tie and below zero
        proof fn round_int_modes() {
            assert(round_int(2.5real, RoundingMode::NearestTiesToAway) == 3);
            assert(round_int(2.5real, RoundingMode::NearestTiesToEven) == 2);
            assert(round_int(-2.5real, RoundingMode::NearestTiesToAway) == -3);
            assert(round_int(-2.5real, RoundingMode::TowardNegative) == -3);
            assert(round_int(-2.5real, RoundingMode::TowardPositive) == -2);
            assert(round_int(-2.5real, RoundingMode::TowardZero) == -2);
            lemma_round_int(-2.5real, RoundingMode::NearestTiesToAway, -2);
            assert(real_dist(-2real, -2.5real) == real_dist(-3real, -2.5real));
        }
        // ceil(-0.5) is -0 in the model
        proof fn ceil_neg_half_is_neg_zero(x: f16)
            requires
                x == -0.5f16,
        {
            lemma2_to64();
            lemma_f16_model(x, x);
            lemma_round_to_integral_ieee(x.model(), RoundingMode::TowardPositive);
            assert(x.model().bits == 0xb800);
            assert(x.model().significand() == 1024 && x.model().quantum() == -11);
            lemma_pow2r_neg(11);
            assert(1024real * (1real / 2048real) == 0.5real) by (nonlinear_arith);
            assert(x.model().value() == -0.5real);
            let y = x.model().round_to_integral(RoundingMode::TowardPositive);
            assert(y.value() == 0real && y.sign_bit());
        }
        // the comparisons of finite f64 values are those of the values
        proof fn compare_by_value(x: f64, y: f64)
            requires
                !x.ieee_is_nan() && !x.ieee_is_infinite(),
                !y.ieee_is_nan() && !y.ieee_is_infinite(),
            ensures
                x.ieee_lt(y) == (x.model().value() < y.model().value()),
                x.ieee_ge(y) == (x.model().value() >= y.model().value()),
                x.ieee_eq(y) == (x.model().value() == y.model().value()),
        {
            lemma_f64_model(x, y);
            lemma_f64_model(y, x);
            lemma_compare_ieee(x.model(), y.model());
        }
        // -0 and +0: equal, and neither below the other
        proof fn zeros_compare() {
            lemma_wf_format_ieee();
            lemma2_to64();
            let pz = GenericFloat::<5, 10>::zero(false);
            let nz = GenericFloat::<5, 10>::zero(true);
            lemma_from_fields::<5, 10>(false, 0, 0);
            lemma_from_fields::<5, 10>(true, 0, 0);
            lemma_compare_ieee(nz, pz);
            assert(!nz.ieee_lt(pz) && nz.ieee_le(pz) && nz.ieee_eq(pz) && nz != pz);
        }
        // bfloat16: <= of the widened values is <= of the values
        proof fn f16b_le(a: core::num::f16b, b: core::num::f16b)
            requires
                a.is_finite_spec() && b.is_finite_spec(),
            ensures
                f16b_to_f32(a).ieee_le(f16b_to_f32(b)) == (a.model().value() <= b.model().value()),
                f16b_to_f32(a).ieee_is_subnormal() == a.model().is_subnormal(),
        {
            lemma_f16b_model(a, b);
            lemma_f16b_model(b, a);
            lemma_compare_ieee(a.model(), b.model());
        }
        proof fn ilog(x: real)
            requires
                x > 0real,
        {
            lemma_ilog2r(x);
            assert(pow2r(ilog2r(x)) <= x < 2real * pow2r(ilog2r(x)));
        }

        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] sqrt ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::arithmetic::power2::*;
        verus! {
        // sqrt(2) in f16 is 0x3da8: w = 2 * 2^20 = 2097152, isqrt 1448, below the midpoint
        proof fn sqrt_two_f16()
            ensures
                GenericFloat::<5, 10>::round_sqrt(2real, RoundingMode::NearestTiesToEven).bits == 0x3da8,
        {
            lemma2_to64();
            lemma_pow2r_succ(1);
            lemma_ilog2r_unique(2real, 1);
            // es = ilog2r(2) / 2 = 0, so q = es - 10 = -10 (min_quantum is -24)
            assert(ilog2r(2real) / 2 == 0);
            assert(GenericFloat::<5, 10>::min_quantum() == -24);
            // w = 2 * 2^(-2q) = 2 * 2^20
            assert(pow2r(-2 * -10) == 1048576real);
            assert(2real * pow2r(-2 * -10) == 2097152real);
            // isqrt_real(w) is 1448 by its bounds (1448^2 <= w < 1449^2), not through floor
            lemma_isqrt_real(2097152real);
            let f = isqrt_real(2097152real);
            assert(f == 1448) by (nonlinear_arith)
                requires
                    f >= 0,
                    ((f * f) as real) <= 2097152real,
                    2097152real < ((f + 1) * (f + 1)) as real,
            ;
            // w < f^2 + f + 1/4, so ties-to-even keeps n = f
            assert(2097152real < (1448int * 1448 + 1448) as real + 0.25real);
            assert(GenericFloat::<5, 10>::round_sqrt(2real, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::encode(false, 1448, -10, RoundingMode::NearestTiesToEven));
            // biased exponent -10 + 15 + 10 = 15, mantissa field 1448 - 1024 = 424
            assert(GenericFloat::<5, 10>::encode(false, 1448, -10, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::from_fields(false, 15, 424));
            assert(GenericFloat::<5, 10>::from_fields(false, 15, 424).bits == 0x3da8);
        }

        proof fn sqrt_of_two_is_0x3da8() {
            lemma2_to64();
            let x = 2.0f16;
            lemma_f16_model(x, x);
            assert(x.model().bits == 0x4000);
            assert(x.model().significand() == 1024 && x.model().quantum() == -9);
            lemma_pow2r_neg(9);
            assert(pow2r(-9) == 1real / 512real);
            assert(1024real * (1real / 512real) == 2real) by (nonlinear_arith);
            assert(x.model().value() == 2real);
            sqrt_two_f16();
            assert(x.model().sqrt(RoundingMode::NearestTiesToEven).bits == 0x3da8);
        }

        // exec: the classes
        fn exec_sqrt_negative(x: f32) -> (r: f32)
            requires
                x.ieee_lt(0.0f32),
            ensures
                r.ieee_is_nan(),
        {
            let r = x.sqrt();
            proof {
                f32_axioms::axiom_sqrt(x, r);
                lemma_f32_model(x, 0.0f32);
                lemma_f32_model(r, r);
                lemma_sqrt_ieee(x.model(), 0real, x.model());
                lemma_f32_model(0.0f32, x);
            }
            r
        }

        fn exec_sqrt_neg_zero() -> (r: f64)
            ensures
                f64_to_bits(r) == 0x8000_0000_0000_0000u64,
        {
            let x = -0.0f64;
            let r = x.sqrt();
            proof {
                f64_axioms::axiom_sqrt(x, r);
                lemma_f64_model(x, x);
                lemma_f64_model(r, r);
                lemma_sqrt_ieee(x.model(), 0real, x.model());
                assert(x.model().is_zero());
            }
            r
        }

        fn exec_sqrt_four() -> (r: f16)
            ensures
                r == 2.0f16,
        {
            let x = 4.0f16;
            let r = x.sqrt();
            proof {
                lemma2_to64();
                f16_axioms::axiom_sqrt(x, r);
                let two = 2.0f16;
                lemma_f16_model(x, x);
                lemma_f16_model(r, r);
                lemma_f16_model(two, two);
                assert(x.model().significand() == 1024 && x.model().quantum() == -8);
                lemma_pow2r_neg(8);
                assert(1024real * (1real / 256real) == 4real) by (nonlinear_arith);
                assert(x.model().value() == 4real);
                assert(two.model().value() == 2real) by {
                    lemma_pow2r_neg(9);
                    assert(1024real * (1real / 512real) == 2real) by (nonlinear_arith);
                }
                // sqrt(4) rounds the root 2, which is representable
                lemma_round_sqrt::<5, 10>(4real, 2real, RoundingMode::NearestTiesToEven);
                lemma_round_representable(two.model(), RoundingMode::NearestTiesToEven);
                assert(x.model().sqrt(RoundingMode::NearestTiesToEven) == two.model());
                lemma_f16_bits_eq(r, two);
            }
            r
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] model_mutants ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::arithmetic::power2::*;
        verus! {
        // the overflow tie rounds to infinity under ties-to-even, not to the largest finite value
        proof fn tie_is_not_max() {
            lemma2_to64();
            lemma_pow2r_succ(15);
            lemma_ilog2r_unique(65520real, 15);
            lemma_pow2r_neg(5);
            assert(pow2r(-5) == 1real / 32real);
            assert(65520real * (1real / 32real) == 2047.5real) by (nonlinear_arith);
            assert(GenericFloat::<5, 10>::infinity(false) != GenericFloat::<5, 10>::max_finite(false));
            assert(GenericFloat::<5, 10>::round_real(65520real, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::max_finite(false)); // FAILS
        }
        // +0 + -0 is +0 when rounding to nearest
        proof fn zero_sum_sign() {
            lemma2_to64();
            let pz = GenericFloat::<5, 10>::zero(false);
            let nz = GenericFloat::<5, 10>::zero(true);
            lemma_value_zero(pz);
            lemma_value_zero(nz);
            assert(pz != nz);
            assert(pz.add(nz, RoundingMode::NearestTiesToEven) == nz); // FAILS
        }
        // a widening conversion keeps the value, so it does not make every f16 1.0
        proof fn widen_keeps(x: f16) {
            lemma_wf_format_ieee();
            lemma_f16_model(x, x);
            lemma_convert_widening::<5, 10, 8, 23>(x.model(), RoundingMode::TowardZero);
            assert(!x.ieee_is_nan() ==> x.model().convert::<8, 23>(RoundingMode::TowardZero).value()
                == 1real); // FAILS
        }
        // sqrt(-0) is -0, not +0
        proof fn sqrt_neg_zero() {
            lemma2_to64();
            let nz = GenericFloat::<5, 10>::zero(true);
            assert(nz.sqrt(RoundingMode::NearestTiesToEven) == GenericFloat::<5, 10>::zero(false)); // FAILS
        }
        // sqrt(2) in f16 is 0x3da8, not the next one up
        proof fn sqrt_two() {
            lemma2_to64();
            lemma_pow2r_succ(1);
            lemma_ilog2r_unique(2real, 1);
            // es = ilog2r(2) / 2 = 0, so q = es - 10 = -10 (min_quantum is -24)
            assert(ilog2r(2real) / 2 == 0);
            assert(GenericFloat::<5, 10>::min_quantum() == -24);
            // w = 2 * 2^(-2q) = 2 * 2^20
            assert(pow2r(-2 * -10) == 1048576real);
            assert(2real * pow2r(-2 * -10) == 2097152real);
            // isqrt_real(w) is 1448 by its bounds (1448^2 <= w < 1449^2), not through floor
            lemma_isqrt_real(2097152real);
            let f = isqrt_real(2097152real);
            assert(f == 1448) by (nonlinear_arith)
                requires
                    f >= 0,
                    ((f * f) as real) <= 2097152real,
                    2097152real < ((f + 1) * (f + 1)) as real,
            ;
            // w < f^2 + f + 1/4, so ties-to-even keeps n = f
            assert(2097152real < (1448int * 1448 + 1448) as real + 0.25real);
            assert(GenericFloat::<5, 10>::round_sqrt(2real, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::encode(false, 1448, -10, RoundingMode::NearestTiesToEven));
            // biased exponent -10 + 15 + 10 = 15, mantissa field 1448 - 1024 = 424
            assert(GenericFloat::<5, 10>::encode(false, 1448, -10, RoundingMode::NearestTiesToEven)
                == GenericFloat::<5, 10>::from_fields(false, 15, 424));
            assert(GenericFloat::<5, 10>::from_fields(false, 15, 424).bits == 0x3da8);
            assert(GenericFloat::<5, 10>::round_sqrt(2real, RoundingMode::NearestTiesToEven).bits
                == 0x3da9); // FAILS
        }
        // ties away from zero: 2.5 rounds to 3, not 2
        proof fn tie_away_is_two() {
            assert(round_int(2.5real, RoundingMode::NearestTiesToAway) == 2); // FAILS
        }
        // ceil(-0.5) is -0, not +0
        proof fn ceil_neg_half_is_pos_zero(x: f16)
            requires
                x == -0.5f16,
        {
            lemma2_to64();
            lemma_f16_model(x, x);
            lemma_round_to_integral_ieee(x.model(), RoundingMode::TowardPositive);
            assert(x.model().bits == 0xb800);
            assert(x.model().significand() == 1024 && x.model().quantum() == -11);
            lemma_pow2r_neg(11);
            assert(1024real * (1real / 2048real) == 0.5real) by (nonlinear_arith);
            assert(x.model().value() == -0.5real);
            let y = x.model().round_to_integral(RoundingMode::TowardPositive);
            assert(y.value() == 0real && !y.sign_bit()); // FAILS
        }
        // -0 is not below +0
        proof fn neg_zero_below() {
            lemma_wf_format_ieee();
            lemma2_to64();
            let pz = GenericFloat::<5, 10>::zero(false);
            let nz = GenericFloat::<5, 10>::zero(true);
            lemma_from_fields::<5, 10>(false, 0, 0);
            lemma_from_fields::<5, 10>(true, 0, 0);
            lemma_compare_ieee(nz, pz);
            assert(nz.ieee_lt(pz)); // FAILS
        }
        // the executable sqrt says nothing until its axiom is called
        fn sqrt_no_axiom(x: f32) -> (r: f32)
            requires
                x.ieee_lt(0.0f32),
            ensures
                r.ieee_is_nan(), // FAILS
        {
            x.sqrt()
        }

        }
    } => Err(err) => assert_fails(err, 9)
}


test_verify_one_file_with_options! {
    // the executable f32/f64 `mul_add` is the model's `mul_add` (RNE) where a proof calls
    // `axiom_mul_add`; f16's has no axiom yet
    #[test] mul_add ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        use vstd::arithmetic::power2::*;
        verus! {
        // a NaN operand gives a NaN
        fn nan_operand(x: f32, a: f32, b: f32)
            requires
                b.is_nan_spec(),
        {
            let r = x.mul_add(a, b);
            proof {
                f32_axioms::axiom_mul_add(x, a, b, r);
                lemma_f32_model(b, b);
                lemma_f32_model(r, r);
                lemma_f32_ieee_classification(b);
                lemma_f32_ieee_classification(r);
                lemma_nan_is_nan::<8, 23>();
            }
            assert(r.is_nan_spec());
        }
        // inf * 0 + b is a NaN, for every b
        fn inf_times_zero(x: f64, a: f64, b: f64)
            requires
                x.is_infinite_spec(),
                a.ieee_is_zero(),
        {
            let r = x.mul_add(a, b);
            proof {
                f64_axioms::axiom_mul_add(x, a, b, r);
                lemma_f64_model(x, x);
                lemma_f64_model(a, a);
                lemma_f64_model(b, b);
                lemma_f64_model(r, r);
                lemma_f64_ieee_classification(x);
                lemma_f64_ieee_classification(r);
                lemma_nan_is_nan::<11, 52>();
            }
            assert(r.is_nan_spec());
        }
        // +0 * a + -0 (a positive, finite) is +0 when rounding to nearest, not -0
        fn zero_sum_sign(x: f64, a: f64, b: f64)
            requires
                x.to_bits_spec() == 0u64,
                a.is_finite_spec(),
                !a.is_sign_negative_spec(),
                b.to_bits_spec() == 0x8000_0000_0000_0000u64,
        {
            let r = x.mul_add(a, b);
            proof {
                f64_axioms::axiom_mul_add(x, a, b, r);
                lemma_f64_model(x, x);
                lemma_f64_model(a, a);
                lemma_f64_model(b, b);
                lemma_f64_model(r, r);
                lemma_f64_ieee_classification(a);
                lemma2_to64();
                lemma2_to64_rest();
                lemma_from_fields::<11, 52>(false, 0, 0);
                assert(x.model().is_zero());
                assert(b.model().is_zero() && b.model().sign_bit());
            }
            assert(r.to_bits_spec() == 0u64);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] mul_add_fails ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_model::*;
        verus! {
        // f16 has the exec spec but no axiom: nothing follows about the value
        fn f16_open(x: f16, a: f16, b: f16)
            requires
                b.is_nan_spec(),
        {
            let r = x.mul_add(a, b);
            assert(r.is_nan_spec()); // FAILS
        }
        // and without calling the axiom, neither for f32
        fn f32_no_axiom(x: f32, a: f32, b: f32)
            requires
                b.is_nan_spec(),
        {
            let r = x.mul_add(a, b);
            assert(r.is_nan_spec()); // FAILS
        }
        fn sentinel(x: f32, a: f32, b: f32) {
            let r = x.mul_add(a, b);
            proof {
                f32_axioms::axiom_mul_add(x, a, b, r);
            }
            assert(false); // FAILS
        }
        }
    } => Err(err) => assert_fails(err, 3)
}
