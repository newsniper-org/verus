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
