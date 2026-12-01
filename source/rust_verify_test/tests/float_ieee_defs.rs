#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork (fip+float): the default encoding defines the Bool-valued ieee operations on the bits
// (vir/src/prelude.rs, ieee_float_definitions). Each definition is checked here against
// `by(bit_vector)`, where they are SMT-LIB's floating-point predicates: the same formula on the
// bits is proved in both encodings. Wrong definitions (mutants) must fail in both.

test_verify_one_file_with_options! {
    #[test] f32_definitions_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan(a: f32) {
            assert(a.ieee_is_nan() == ((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)));
        }
        proof fn infinite(a: f32) {
            assert(a.ieee_is_infinite() == (f32_to_bits(a) == 0x7f800000u32 || f32_to_bits(a) == 0xff800000u32));
        }
        proof fn zero(a: f32) {
            assert(a.ieee_is_zero() == (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32));
        }
        proof fn subnormal(a: f32) {
            assert(a.ieee_is_subnormal() == ((0x0u32 < f32_to_bits(a) && f32_to_bits(a) < 0x800000u32) || (0x80000000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80800000u32)));
        }
        proof fn normal(a: f32) {
            assert(a.ieee_is_normal() == ((0x800000u32 <= f32_to_bits(a) && f32_to_bits(a) < 0x7f800000u32) || (0x80800000u32 <= f32_to_bits(a) && f32_to_bits(a) < 0xff800000u32)));
        }
        proof fn negative(a: f32) {
            assert(a.ieee_is_negative() == (0x80000000u32 <= f32_to_bits(a) && f32_to_bits(a) <= 0xff800000u32));
        }
        proof fn positive(a: f32) {
            assert(a.ieee_is_positive() == (f32_to_bits(a) <= 0x7f800000u32));
        }
        proof fn eq(a: f32, c: f32) {
            assert(a.ieee_eq(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && (f32_to_bits(a) == f32_to_bits(c) || ((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)))));
        }
        proof fn lt(a: f32, c: f32) {
            assert(a.ieee_lt(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32))));
        }
        proof fn le(a: f32, c: f32) {
            assert(a.ieee_le(c) == ((!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32))) || (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && (f32_to_bits(a) == f32_to_bits(c) || ((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32))))));
        }
        proof fn gt(a: f32, c: f32) {
            assert(a.ieee_gt(c) == (!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)) && ((f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) > f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) < 0x80000000u32))));
        }
        proof fn ge(a: f32, c: f32) {
            assert(a.ieee_ge(c) == ((!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)) && ((f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) > f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) < 0x80000000u32))) || (!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && (f32_to_bits(c) == f32_to_bits(a) || ((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32))))));
        }
    } => Ok(())
}

test_verify_one_bv_file_with_options! {
    #[test] f32_definitions_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan(a: f32) {
            assert(a.ieee_is_nan() == ((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a))) by(bit_vector);
        }
        proof fn infinite(a: f32) {
            assert(a.ieee_is_infinite() == (f32_to_bits(a) == 0x7f800000u32 || f32_to_bits(a) == 0xff800000u32)) by(bit_vector);
        }
        proof fn zero(a: f32) {
            assert(a.ieee_is_zero() == (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)) by(bit_vector);
        }
        proof fn subnormal(a: f32) {
            assert(a.ieee_is_subnormal() == ((0x0u32 < f32_to_bits(a) && f32_to_bits(a) < 0x800000u32) || (0x80000000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80800000u32))) by(bit_vector);
        }
        proof fn normal(a: f32) {
            assert(a.ieee_is_normal() == ((0x800000u32 <= f32_to_bits(a) && f32_to_bits(a) < 0x7f800000u32) || (0x80800000u32 <= f32_to_bits(a) && f32_to_bits(a) < 0xff800000u32))) by(bit_vector);
        }
        proof fn negative(a: f32) {
            assert(a.ieee_is_negative() == (0x80000000u32 <= f32_to_bits(a) && f32_to_bits(a) <= 0xff800000u32)) by(bit_vector);
        }
        proof fn positive(a: f32) {
            assert(a.ieee_is_positive() == (f32_to_bits(a) <= 0x7f800000u32)) by(bit_vector);
        }
        proof fn eq(a: f32, c: f32) {
            assert(a.ieee_eq(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && (f32_to_bits(a) == f32_to_bits(c) || ((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32))))) by(bit_vector);
        }
        proof fn lt(a: f32, c: f32) {
            assert(a.ieee_lt(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32)))) by(bit_vector);
        }
        proof fn le(a: f32, c: f32) {
            assert(a.ieee_le(c) == ((!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32))) || (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && (f32_to_bits(a) == f32_to_bits(c) || ((f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32) && (f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32)))))) by(bit_vector);
        }
        proof fn gt(a: f32, c: f32) {
            assert(a.ieee_gt(c) == (!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)) && ((f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) > f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) < 0x80000000u32)))) by(bit_vector);
        }
        proof fn ge(a: f32, c: f32) {
            assert(a.ieee_ge(c) == ((!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)) && ((f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) > f32_to_bits(a)) || (f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) < 0x80000000u32))) || (!((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && !((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && (f32_to_bits(c) == f32_to_bits(a) || ((f32_to_bits(c) == 0x0u32 || f32_to_bits(c) == 0x80000000u32) && (f32_to_bits(a) == 0x0u32 || f32_to_bits(a) == 0x80000000u32)))))) by(bit_vector);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f32_definition_mutants_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan_off_by_one(a: f32) {
            assert(a.ieee_is_nan() == ((0x7f800001u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a))); // FAILS
        }
        proof fn negative_is_sign_bit(a: f32) {
            assert(a.ieee_is_negative() == (0x80000000u32 <= f32_to_bits(a))); // FAILS
        }
        proof fn zero_only_positive(a: f32) {
            assert(a.ieee_is_zero() == (f32_to_bits(a) == 0x0u32)); // FAILS
        }
        proof fn lt_forgets_zeros(a: f32, c: f32) {
            assert(a.ieee_lt(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32)))); // FAILS
        }
        proof fn eq_is_bits(a: f32, c: f32) {
            assert(a.ieee_eq(c) == (f32_to_bits(a) == f32_to_bits(c))); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_bv_file_with_options! {
    #[test] f32_definition_mutants_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan_off_by_one(a: f32) {
            assert(a.ieee_is_nan() == ((0x7f800001u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a))) by(bit_vector); // FAILS
        }
        proof fn negative_is_sign_bit(a: f32) {
            assert(a.ieee_is_negative() == (0x80000000u32 <= f32_to_bits(a))) by(bit_vector); // FAILS
        }
        proof fn zero_only_positive(a: f32) {
            assert(a.ieee_is_zero() == (f32_to_bits(a) == 0x0u32)) by(bit_vector); // FAILS
        }
        proof fn lt_forgets_zeros(a: f32, c: f32) {
            assert(a.ieee_lt(c) == (!((0x7f800000u32 < f32_to_bits(a) && f32_to_bits(a) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(a)) && !((0x7f800000u32 < f32_to_bits(c) && f32_to_bits(c) < 0x80000000u32) || 0xff800000u32 < f32_to_bits(c)) && ((f32_to_bits(a) < 0x80000000u32 && f32_to_bits(c) < 0x80000000u32 && f32_to_bits(a) < f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) >= 0x80000000u32 && f32_to_bits(a) > f32_to_bits(c)) || (f32_to_bits(a) >= 0x80000000u32 && f32_to_bits(c) < 0x80000000u32)))) by(bit_vector); // FAILS
        }
        proof fn eq_is_bits(a: f32, c: f32) {
            assert(a.ieee_eq(c) == (f32_to_bits(a) == f32_to_bits(c))) by(bit_vector); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file_with_options! {
    #[test] f64_definitions_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan(a: f64) {
            assert(a.ieee_is_nan() == ((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)));
        }
        proof fn infinite(a: f64) {
            assert(a.ieee_is_infinite() == (f64_to_bits(a) == 0x7ff0000000000000u64 || f64_to_bits(a) == 0xfff0000000000000u64));
        }
        proof fn zero(a: f64) {
            assert(a.ieee_is_zero() == (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64));
        }
        proof fn subnormal(a: f64) {
            assert(a.ieee_is_subnormal() == ((0x0u64 < f64_to_bits(a) && f64_to_bits(a) < 0x10000000000000u64) || (0x8000000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8010000000000000u64)));
        }
        proof fn normal(a: f64) {
            assert(a.ieee_is_normal() == ((0x10000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) < 0x7ff0000000000000u64) || (0x8010000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) < 0xfff0000000000000u64)));
        }
        proof fn negative(a: f64) {
            assert(a.ieee_is_negative() == (0x8000000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) <= 0xfff0000000000000u64));
        }
        proof fn positive(a: f64) {
            assert(a.ieee_is_positive() == (f64_to_bits(a) <= 0x7ff0000000000000u64));
        }
        proof fn eq(a: f64, c: f64) {
            assert(a.ieee_eq(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && (f64_to_bits(a) == f64_to_bits(c) || ((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)))));
        }
        proof fn lt(a: f64, c: f64) {
            assert(a.ieee_lt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64))));
        }
        proof fn le(a: f64, c: f64) {
            assert(a.ieee_le(c) == ((!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64))) || (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && (f64_to_bits(a) == f64_to_bits(c) || ((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64))))));
        }
        proof fn gt(a: f64, c: f64) {
            assert(a.ieee_gt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)) && ((f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) > f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64))));
        }
        proof fn ge(a: f64, c: f64) {
            assert(a.ieee_ge(c) == ((!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)) && ((f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) > f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64))) || (!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && (f64_to_bits(c) == f64_to_bits(a) || ((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64))))));
        }
    } => Ok(())
}

test_verify_one_bv_file_with_options! {
    #[test] f64_definitions_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan(a: f64) {
            assert(a.ieee_is_nan() == ((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a))) by(bit_vector);
        }
        proof fn infinite(a: f64) {
            assert(a.ieee_is_infinite() == (f64_to_bits(a) == 0x7ff0000000000000u64 || f64_to_bits(a) == 0xfff0000000000000u64)) by(bit_vector);
        }
        proof fn zero(a: f64) {
            assert(a.ieee_is_zero() == (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)) by(bit_vector);
        }
        proof fn subnormal(a: f64) {
            assert(a.ieee_is_subnormal() == ((0x0u64 < f64_to_bits(a) && f64_to_bits(a) < 0x10000000000000u64) || (0x8000000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8010000000000000u64))) by(bit_vector);
        }
        proof fn normal(a: f64) {
            assert(a.ieee_is_normal() == ((0x10000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) < 0x7ff0000000000000u64) || (0x8010000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) < 0xfff0000000000000u64))) by(bit_vector);
        }
        proof fn negative(a: f64) {
            assert(a.ieee_is_negative() == (0x8000000000000000u64 <= f64_to_bits(a) && f64_to_bits(a) <= 0xfff0000000000000u64)) by(bit_vector);
        }
        proof fn positive(a: f64) {
            assert(a.ieee_is_positive() == (f64_to_bits(a) <= 0x7ff0000000000000u64)) by(bit_vector);
        }
        proof fn eq(a: f64, c: f64) {
            assert(a.ieee_eq(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && (f64_to_bits(a) == f64_to_bits(c) || ((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64))))) by(bit_vector);
        }
        proof fn lt(a: f64, c: f64) {
            assert(a.ieee_lt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64)))) by(bit_vector);
        }
        proof fn le(a: f64, c: f64) {
            assert(a.ieee_le(c) == ((!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64))) || (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && (f64_to_bits(a) == f64_to_bits(c) || ((f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64) && (f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64)))))) by(bit_vector);
        }
        proof fn gt(a: f64, c: f64) {
            assert(a.ieee_gt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)) && ((f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) > f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64)))) by(bit_vector);
        }
        proof fn ge(a: f64, c: f64) {
            assert(a.ieee_ge(c) == ((!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)) && ((f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) > f64_to_bits(a)) || (f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) < 0x8000000000000000u64))) || (!((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && !((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && (f64_to_bits(c) == f64_to_bits(a) || ((f64_to_bits(c) == 0x0u64 || f64_to_bits(c) == 0x8000000000000000u64) && (f64_to_bits(a) == 0x0u64 || f64_to_bits(a) == 0x8000000000000000u64)))))) by(bit_vector);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f64_definition_mutants_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan_off_by_one(a: f64) {
            assert(a.ieee_is_nan() == ((0x7ff0000000000001u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a))); // FAILS
        }
        proof fn negative_is_sign_bit(a: f64) {
            assert(a.ieee_is_negative() == (0x8000000000000000u64 <= f64_to_bits(a))); // FAILS
        }
        proof fn zero_only_positive(a: f64) {
            assert(a.ieee_is_zero() == (f64_to_bits(a) == 0x0u64)); // FAILS
        }
        proof fn lt_forgets_zeros(a: f64, c: f64) {
            assert(a.ieee_lt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64)))); // FAILS
        }
        proof fn eq_is_bits(a: f64, c: f64) {
            assert(a.ieee_eq(c) == (f64_to_bits(a) == f64_to_bits(c))); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_bv_file_with_options! {
    #[test] f64_definition_mutants_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn nan_off_by_one(a: f64) {
            assert(a.ieee_is_nan() == ((0x7ff0000000000001u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a))) by(bit_vector); // FAILS
        }
        proof fn negative_is_sign_bit(a: f64) {
            assert(a.ieee_is_negative() == (0x8000000000000000u64 <= f64_to_bits(a))) by(bit_vector); // FAILS
        }
        proof fn zero_only_positive(a: f64) {
            assert(a.ieee_is_zero() == (f64_to_bits(a) == 0x0u64)) by(bit_vector); // FAILS
        }
        proof fn lt_forgets_zeros(a: f64, c: f64) {
            assert(a.ieee_lt(c) == (!((0x7ff0000000000000u64 < f64_to_bits(a) && f64_to_bits(a) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(a)) && !((0x7ff0000000000000u64 < f64_to_bits(c) && f64_to_bits(c) < 0x8000000000000000u64) || 0xfff0000000000000u64 < f64_to_bits(c)) && ((f64_to_bits(a) < 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64 && f64_to_bits(a) < f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) >= 0x8000000000000000u64 && f64_to_bits(a) > f64_to_bits(c)) || (f64_to_bits(a) >= 0x8000000000000000u64 && f64_to_bits(c) < 0x8000000000000000u64)))) by(bit_vector); // FAILS
        }
        proof fn eq_is_bits(a: f64, c: f64) {
            assert(a.ieee_eq(c) == (f64_to_bits(a) == f64_to_bits(c))) by(bit_vector); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file_with_options! {
    // the definitions give the expected answers on the special values, in the default encoding
    #[test] special_values_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn special() {
            assert((0.0f32).ieee_is_zero() && (-0.0f32).ieee_is_zero());
            assert((0.0f32).ieee_eq(-0.0f32) && !(-0.0f32).ieee_lt(0.0f32));
            assert((-0.0f32).ieee_is_negative() && (0.0f32).ieee_is_positive());
            assert(spec_literal_decimal::<f32>("NaN").ieee_is_nan());
            assert(!spec_literal_decimal::<f32>("-NaN").ieee_is_negative());
            assert(!spec_literal_decimal::<f64>("NaN").ieee_eq(spec_literal_decimal::<f64>("NaN")));
            assert((1.0f64).ieee_lt(2.0f64) && (-2.0f64).ieee_lt(-1.0f64) && (-1.0f64).ieee_lt(1.0f64));
            assert(spec_literal_decimal::<f64>("inf").ieee_is_infinite());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // the definitions are consistent: `false` does not follow from them
    #[test] definitions_sentinel ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn sentinel(a: f32, b: f64)
            ensures
                false, // FAILS
        {
            assert(a.ieee_is_nan() || !a.ieee_is_nan());
            assert(a.ieee_lt(a) || !a.ieee_lt(a));
            assert(b.ieee_eq(b) || !b.ieee_eq(b));
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    // vstd's bit-level predicates, bits_eq and same_value
    #[test] vstd_bits_eq_same_value ["vstd"] => verus_code! {
        use vstd::float::*;
        proof fn uses(a: f32, b: f32) {
            lemma_f32_ieee_classification(a);
            lemma_f32_ieee_eq(a, b);
            assert(spec_literal_decimal::<f32>("NaN").same_value(spec_literal_decimal::<f32>("-NaN")));
            assert(!spec_literal_decimal::<f32>("NaN").bits_eq(spec_literal_decimal::<f32>("-NaN")));
            assert(!(0.0f32).same_value(-0.0f32));
            assert((0.0f32).ieee_eq(-0.0f32));
        }
    } => Ok(())
}

// fork (fip+float P2): negation flips the sign bit, also of a NaN, in both encodings: the default
// encoding defines `ieee_neg` on the bits, and `by(bit_vector)` encodes it as a sign-bit xor
// (it was `fp.neg` then `fp.to_ieee_bv`, which gave `-NaN` one unknown pattern for every NaN).

test_verify_one_file_with_options! {
    #[test] neg_definition_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn neg32(a: f32) {
            assert(f32_to_bits(a.ieee_neg()) == (if f32_to_bits(a) < 0x80000000u32 { (f32_to_bits(a) + 0x80000000u32) as u32 } else { (f32_to_bits(a) - 0x80000000u32) as u32 }));
        }
        proof fn neg64(a: f64) {
            assert(f64_to_bits(a.ieee_neg()) == (if f64_to_bits(a) < 0x8000000000000000u64 { (f64_to_bits(a) + 0x8000000000000000u64) as u64 } else { (f64_to_bits(a) - 0x8000000000000000u64) as u64 }));
        }
        proof fn constants() {
            assert(f32_to_bits(spec_literal_decimal::<f32>("NaN").ieee_neg()) == 0xffc00000u32);
            assert(f32_to_bits(spec_literal_decimal::<f32>("-NaN").ieee_neg()) == 0x7fc00000u32);
            assert(f64_to_bits((1.0f64).ieee_neg()) == 0xbff0000000000000u64);
            assert(f32_to_bits((0.0f32).ieee_neg()) == 0x80000000u32);
        }
        proof fn involution(a: f32, b: f64) {
            assert(a.ieee_neg().ieee_neg() == a);
            assert(b.ieee_neg().ieee_neg() == b);
        }
        // an unsuffixed ghost `-0.0` is the literal `spec_literal_decimal("-0.0")`: it has the bits
        // of the literal `-0.0f32`, which are those of `spec_literal_decimal("0.0")` negated
        proof fn ghost_negative_zero() {
            assert(f32_to_bits(spec_literal_decimal::<f32>("0.0").ieee_neg()) == f32_to_bits(-0.0f32));
            assert(f32_to_bits(-0.0) == f32_to_bits(-0.0f32));
            assert(f64_to_bits(-0.0) == f64_to_bits(-0.0f64));
        }
    } => Ok(())
}

// fork (fip+float): with the IEEE definitions, a negated unsuffixed ghost literal (`-0.1`, which the
// syntax macro folds into `spec_literal_decimal("-0.1")`) is the positive literal negated, also
// when it is rounded; a literal on the left of an ordering or in a chain compares as an IEEE value;
// and a negative literal pattern is still a native Rust pattern.
test_verify_one_file_with_options! {
    #[test] negative_decimal_literals_ieee ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn same_as_negation() {
            let p: f32 = 0.0;
            let q: f32 = 0.1;
            let r: f64 = 0.1;
            assert(-p == -0.0);
            assert(-q == -0.1);
            assert(-r == -0.1);
            assert(f32_to_bits(-0.1) == f32_to_bits(0.1) + 0x8000_0000u32);
        }
        proof fn orderings(x: f32, r: f64) {
            assert(1.0 >= x ==> !(x > 1.0f32));
            assert(0.5 <= x <= 1.5 ==> x < 2.0f32);
            assert(-1.0 < r < 1.0 ==> r > -2.0f64);
        }
        spec fn classify(x: f32) -> int {
            match x {
                -1.5 => 1,
                1.5 => 2,
                _ => 0,
            }
        }
        proof fn patterns() {
            assert(classify(-1.5) == 1);
            assert(classify(1.5) == 2);
            assert(classify(-0.5) == 0);
        }
        proof fn not_rounded_away() {
            assert(-0.1 == -0.1000001f32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_bv_file_with_options! {
    #[test] neg_definition_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn neg32(a: f32) {
            assert(f32_to_bits(a.ieee_neg()) == (if f32_to_bits(a) < 0x80000000u32 { (f32_to_bits(a) + 0x80000000u32) as u32 } else { (f32_to_bits(a) - 0x80000000u32) as u32 })) by(bit_vector);
        }
        proof fn neg64(a: f64) {
            assert(f64_to_bits(a.ieee_neg()) == (if f64_to_bits(a) < 0x8000000000000000u64 { (f64_to_bits(a) + 0x8000000000000000u64) as u64 } else { (f64_to_bits(a) - 0x8000000000000000u64) as u64 })) by(bit_vector);
        }
        proof fn constants() {
            assert(f32_to_bits(spec_literal_decimal::<f32>("NaN").ieee_neg()) == 0xffc00000u32) by(bit_vector);
            assert(f64_to_bits((1.0f64).ieee_neg()) == 0xbff0000000000000u64) by(bit_vector);
        }
        // independent of the encoding of neg: for a non-NaN, negation is `-0.0 - a` (RNE)
        proof fn oracle32(a: f32) {
            assert(!a.ieee_is_nan() ==> a.ieee_neg() == (-0.0f32).ieee_sub(a)) by(bit_vector);
        }
        proof fn oracle64(a: f64) {
            assert(!a.ieee_is_nan() ==> a.ieee_neg() == (-0.0f64).ieee_sub(a)) by(bit_vector);
        }
        proof fn classification(a: f32, b: f32) {
            assert(a.ieee_neg().ieee_is_nan() == a.ieee_is_nan()) by(bit_vector);
            assert(a.ieee_neg().ieee_is_negative() == (!a.ieee_is_nan() && !a.ieee_is_negative())) by(bit_vector);
            assert(a.ieee_neg().ieee_eq(b) == a.ieee_eq(b.ieee_neg())) by(bit_vector);
            assert(a.ieee_neg().ieee_lt(b.ieee_neg()) == b.ieee_lt(a)) by(bit_vector);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] neg_definition_mutants_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn wrong_bit(a: f32) {
            assert(f32_to_bits(a.ieee_neg()) == (if f32_to_bits(a) < 0x80000000u32 { (f32_to_bits(a) + 0x40000000u32) as u32 } else { (f32_to_bits(a) - 0x40000000u32) as u32 })); // FAILS
        }
        proof fn width_confused(a: f64) {
            assert(f64_to_bits(a.ieee_neg()) == (if f64_to_bits(a) < 0x80000000u64 { (f64_to_bits(a) + 0x80000000u64) as u64 } else { (f64_to_bits(a) - 0x80000000u64) as u64 })); // FAILS
        }
        proof fn nan_collapses(a: f32, b: f32)
            requires
                a.ieee_is_nan(),
                b.ieee_is_nan(),
        {
            assert(f32_to_bits(a.ieee_neg()) == f32_to_bits(b.ieee_neg())); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_bv_file_with_options! {
    #[test] neg_definition_mutants_bit_vector ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn wrong_bit(a: f32) {
            assert(f32_to_bits(a.ieee_neg()) == (if f32_to_bits(a) < 0x80000000u32 { (f32_to_bits(a) + 0x40000000u32) as u32 } else { (f32_to_bits(a) - 0x40000000u32) as u32 })) by(bit_vector); // FAILS
        }
        // provable while bit_vector's neg was `fp.neg` then `fp.to_ieee_bv`
        proof fn nan_collapses(a: f32, b: f32) {
            assert(a.ieee_is_nan() && b.ieee_is_nan() ==> f32_to_bits(a.ieee_neg()) == f32_to_bits(b.ieee_neg())) by(bit_vector); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    // the results of the float-valued ieee operations are bit patterns of their format, and the
    // result of a cast has the target type
    #[test] result_ranges_default ["vstd"] => verus_code! {
        use verus_builtin::*;
        use vstd::float::*;
        proof fn ranges(a: f32, b: f32, c: f64, n: u64) {
            assert((f32_to_bits(a.ieee_add(b)) as int) < 0x1_0000_0000);
            assert((f32_to_bits(a.ieee_div(b)) as int) < 0x1_0000_0000);
            assert((f32_to_bits(a.ieee_floor()) as int) < 0x1_0000_0000);
            assert((f64_to_bits(c.ieee_mul(c)) as int) < 0x1_0000_0000_0000_0000);
            assert((f32_to_bits(a.ieee_neg()) as int) < 0x1_0000_0000);
            assert(((a as u8) as int) < 256);
            assert(((c as i16) as int) >= -0x8000);
            assert((f32_to_bits(n as f32) as int) < 0x1_0000_0000);
            assert((f64_to_bits(a as f64) as int) < 0x1_0000_0000_0000_0000);
        }
        proof fn classification_of_results(a: f32, b: f32) {
            lemma_f32_ieee_classification(a.ieee_add(b));
            assert(a.ieee_add(b).is_nan_spec() == a.ieee_add(b).ieee_is_nan());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // the definitions are consistent: `false` does not follow from them, also with neg and the
    // ranges, and bit_vector's neg agrees with them on NaNs
    #[test] neg_definitions_sentinel ["vstd"] => verus_code! {
        use verus_builtin::*;
        proof fn sentinel(a: f32, b: f64, c: f32)
            ensures
                false, // FAILS
        {
            assert(a.ieee_neg().ieee_neg() == a);
            assert(b.ieee_neg().ieee_is_nan() || !b.ieee_neg().ieee_is_nan());
            assert((f32_to_bits(a.ieee_add(c)) as int) < 0x1_0000_0000);
            assert(((a as u8) as int) < 256);
        }
        proof fn cross_encoding(a: f32, b: f32)
            requires
                a.ieee_is_nan(),
                b.ieee_is_nan(),
                f32_to_bits(a) != f32_to_bits(b),
            ensures
                false,
        {
            assert(f32_to_bits(a.ieee_neg()) == f32_to_bits(b.ieee_neg())) by(bit_vector) // FAILS
                requires
                    a.ieee_is_nan(),
                    b.ieee_is_nan(),
            ;
        }
    } => Err(err) => assert_fails(err, 2)
}
