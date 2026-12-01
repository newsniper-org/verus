#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork (fip+float): f16 (IEEE binary16) has what f32 and f64 have: the ieee operations, their
// definitions on the bits in the default encoding (checked against `by(bit_vector)` here), literals,
// constant patterns, and the exec specifications of vstd::float_exec. f128 stays unsupported.

test_verify_one_file_with_options! {
    #[test] f16_definitions_default ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        proof fn defs(a: f16, c: f16) {
            let b = f16_to_bits(a);
            let d = f16_to_bits(c);
            assert(a.ieee_is_nan() == ((0x7c00u16 < b && b < 0x8000u16) || 0xfc00u16 < b));
            assert(a.ieee_is_infinite() == (b == 0x7c00u16 || b == 0xfc00u16));
            assert(a.ieee_is_zero() == (b == 0u16 || b == 0x8000u16));
            assert(a.ieee_is_subnormal() == ((0u16 < b && b < 0x0400u16) || (0x8000u16 < b && b < 0x8400u16)));
            assert(a.ieee_is_normal() == ((0x0400u16 <= b && b < 0x7c00u16) || (0x8400u16 <= b && b < 0xfc00u16)));
            assert(a.ieee_is_negative() == (0x8000u16 <= b && b <= 0xfc00u16));
            assert(a.ieee_is_positive() == (b <= 0x7c00u16));
            assert(a.ieee_eq(c) == (!a.ieee_is_nan() && !c.ieee_is_nan() && (b == d || (a.ieee_is_zero() && c.ieee_is_zero()))));
            assert(f16_to_bits(a.ieee_neg()) == (if b < 0x8000u16 { (b + 0x8000u16) as u16 } else { (b - 0x8000u16) as u16 }));
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16_definitions_bit_vector ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        proof fn nan(a: f16) {
            assert(a.ieee_is_nan() == ((0x7c00u16 < f16_to_bits(a) && f16_to_bits(a) < 0x8000u16) || 0xfc00u16 < f16_to_bits(a))) by(bit_vector);
        }
        proof fn subnormal(a: f16) {
            assert(a.ieee_is_subnormal() == ((0u16 < f16_to_bits(a) && f16_to_bits(a) < 0x0400u16) || (0x8000u16 < f16_to_bits(a) && f16_to_bits(a) < 0x8400u16))) by(bit_vector);
        }
        proof fn normal(a: f16) {
            assert(a.ieee_is_normal() == ((0x0400u16 <= f16_to_bits(a) && f16_to_bits(a) < 0x7c00u16) || (0x8400u16 <= f16_to_bits(a) && f16_to_bits(a) < 0xfc00u16))) by(bit_vector);
        }
        proof fn negative(a: f16) {
            assert(a.ieee_is_negative() == (0x8000u16 <= f16_to_bits(a) && f16_to_bits(a) <= 0xfc00u16)) by(bit_vector);
        }
        proof fn eq(a: f16, c: f16) {
            assert(a.ieee_eq(c) == (!a.ieee_is_nan() && !c.ieee_is_nan() && (f16_to_bits(a) == f16_to_bits(c) || (a.ieee_is_zero() && c.ieee_is_zero())))) by(bit_vector);
        }
        proof fn lt(a: f16, c: f16) {
            assert(a.ieee_lt(c) == (!a.ieee_is_nan() && !c.ieee_is_nan() && !(a.ieee_is_zero() && c.ieee_is_zero()) && ((f16_to_bits(a) < 0x8000u16 && f16_to_bits(c) < 0x8000u16 && f16_to_bits(a) < f16_to_bits(c)) || (f16_to_bits(a) >= 0x8000u16 && f16_to_bits(c) >= 0x8000u16 && f16_to_bits(a) > f16_to_bits(c)) || (f16_to_bits(a) >= 0x8000u16 && f16_to_bits(c) < 0x8000u16)))) by(bit_vector);
        }
        proof fn neg(a: f16) {
            assert(f16_to_bits(a.ieee_neg()) == (if f16_to_bits(a) < 0x8000u16 { (f16_to_bits(a) + 0x8000u16) as u16 } else { (f16_to_bits(a) - 0x8000u16) as u16 })) by(bit_vector);
        }
        // independent of the encoding of neg: for a non-NaN, negation is `-0.0 - a`
        proof fn neg_oracle(a: f16) {
            assert(!a.ieee_is_nan() ==> a.ieee_neg() == (-0.0f16).ieee_sub(a)) by(bit_vector);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16_definition_mutants ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        // the f32 infinity bound shifted to 16 bits would be wrong
        proof fn nan_wrong_bound(a: f16) {
            assert(a.ieee_is_nan() == ((0x7f80u16 < f16_to_bits(a) && f16_to_bits(a) < 0x8000u16) || 0xff80u16 < f16_to_bits(a))); // FAILS
        }
        proof fn nan_wrong_bound_bv(a: f16) {
            assert(a.ieee_is_nan() == ((0x7f80u16 < f16_to_bits(a) && f16_to_bits(a) < 0x8000u16) || 0xff80u16 < f16_to_bits(a))) by(bit_vector); // FAILS
        }
        proof fn normal_off_by_one(a: f16) {
            assert(a.ieee_is_normal() == ((0x0401u16 <= f16_to_bits(a) && f16_to_bits(a) < 0x7c00u16) || (0x8401u16 <= f16_to_bits(a) && f16_to_bits(a) < 0xfc00u16))); // FAILS
        }
        proof fn normal_off_by_one_bv(a: f16) {
            assert(a.ieee_is_normal() == ((0x0401u16 <= f16_to_bits(a) && f16_to_bits(a) < 0x7c00u16) || (0x8401u16 <= f16_to_bits(a) && f16_to_bits(a) < 0xfc00u16))) by(bit_vector); // FAILS
        }
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file_with_options! {
    #[test] f16_literals_and_arithmetic ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        proof fn literals() {
            assert(f16_to_bits(1.0f16) == 0x3c00u16);
            assert(f16_to_bits(-0.0f16) == 0x8000u16);
            assert(f16_to_bits(65504.0f16) == 0x7bffu16);
            assert(f16_to_bits(spec_literal_decimal::<f16>("0.000000059604645")) == 0x0001u16);
            assert(f16_to_bits(spec_literal_decimal::<f16>("inf")) == 0x7c00u16);
        }
        // 1 + 2^-11 + 10^-23 rounds to 1 + 2^-10 (0x3c01) directly; through f32 or f64 the tail
        // would be lost, leaving the tie 1 + 2^-11, which rounds to even, 1.0 (0x3c00). The spec
        // literal and the exec literal of the same text must agree.
        proof fn single_rounding() {
            assert(f16_to_bits(spec_literal_decimal::<f16>("1.00048828125000000000001")) == 0x3c01u16);
            assert(f16_to_bits(1.00048828125000000000001f16) == 0x3c01u16);
            assert(f16_to_bits(spec_literal_decimal::<f16>("1.00048828125")) == 0x3c00u16);
        }
        proof fn arithmetic() {
            assert(1.5f16.ieee_add(2.25f16) == 3.75f16) by(bit_vector);
            // the overflow tie: 65504 + 16 = 65520 is halfway between 65504 (odd) and 2^16, so it
            // rounds to +inf
            assert(65504.0f16.ieee_add(16.0f16).ieee_is_infinite()) by(bit_vector);
            assert(65504.0f16.ieee_add(15.0f16) == 65504.0f16) by(bit_vector);
            // zero signs
            assert(f16_to_bits((-0.0f16).ieee_add(-0.0f16)) == 0x8000u16) by(bit_vector);
            assert(f16_to_bits(1.0f16.ieee_sub(1.0f16)) == 0u16) by(bit_vector);
            // the smallest subnormal halved rounds to even, +0
            assert(f16_to_bits(spec_literal_decimal::<f16>("0.000000059604645").ieee_div(2.0f16)) == 0u16) by(bit_vector);
        }
        }
    } => Ok(())
}

// fork: a negated unsuffixed ghost literal is folded into the literal (`-1.5` is
// `spec_literal_decimal("-1.5")`), which is rounded once to binary16 like `-1.5f16`
// (rustc_apfloat rounds the magnitude and negates the result)
test_verify_one_file_with_options! {
    #[test] f16_negative_unsuffixed_literals ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        proof fn negative(x: f16) {
            let a: f16 = -0.0;
            assert(f16_to_bits(a) == 0x8000u16);
            assert(f16_to_bits(-1.5) == 0xbe00u16);
            assert(f16_to_bits(-1.00048828125000000000001) == 0xbc01u16);
            assert(-1.00048828125000000000001 == -1.00048828125000000000001f16);
            assert(x == -1.5 ==> x == -1.5f16);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16_exec ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        fn arith(a: f16, b: f16) -> (r: f16)
            ensures
                r.same_value(a.ieee_add(b)),
        {
            a + b
        }
        fn compare(a: f16, b: f16) {
            let l = a < b;
            let e = a == b;
            let o = a.partial_cmp(&b);
            assert(l == a.ieee_lt(b) && e == a.ieee_eq(b));
            assert(o.is_none() <==> (a.ieee_is_nan() || b.ieee_is_nan()));
            let z = 0.0f16 == -0.0f16;
            assert(z);
        }
        fn neg(x: f16)
            requires
                x.to_bits_spec() == 0x7e00u16,
        {
            let y = -x;
            assert(y.to_bits_spec() == 0xfe00u16);
            use core::ops::Neg;
            let z = x.neg();
            assert(z == y);
        }
        fn exact_when_not_nan(x: f16, y: f16)
            requires
                1.0f16 <= x <= 2.0f16,
                4.0f16 <= y <= 8.0f16,
        {
            let z = x * y;
            assert(4.0f16 <= x.ieee_mul(y) <= 16.0f16) by(bit_vector)
                requires
                    1.0f16 <= x <= 2.0f16,
                    4.0f16 <= y <= 8.0f16,
            ;
            assert(4.0f16 <= z <= 16.0f16);
        }
        fn casts(x: f16, n: i32) {
            let w = x as f32;
            assert(w.same_value(x as f32));
            assert(x.is_nan_spec() == w.is_nan_spec());
            let a = 300.0f16 as u8;
            assert(a == 255);
            let b = 300 as f16;
            assert(b == 300i32 as f16);
            let c = (-70000.0f32) as f16 as i32;
            assert(((-70000.0f32) as f16).ieee_is_infinite() && ((-70000.0f32) as f16).ieee_is_negative()) by(bit_vector);
            let i = (-70000.0f32) as f16;
            let j = i as i32;
            assert(i.ieee_is_infinite() && i.ieee_is_negative() ==> j == i32::MIN);
            let u = 65504.0f16 as u16;
            assert(65504.0f16 as u16 == 65504u16) by(bit_vector);
            assert(u == 65504);
        }
        fn methods(x: f16, v: u16) {
            let b = x.to_bits();
            assert(b == x.to_bits_spec());
            let y = f16::from_bits(v);
            assert(y.to_bits_spec() == v);
            let n = x.is_nan();
            assert(n == x.ieee_is_nan());
            let a = x.abs();
            assert(a.to_bits_spec() == x.to_bits_abs_spec());
            let m = 1.0f16.max(2.0f16);
            assert(m == 2.0f16);
            let t = (-0.0f16).total_cmp(&0.0f16);
            assert(t == core::cmp::Ordering::Less);
            let f = 2.5f16.round();
            assert((2.5f16).ieee_round() == 3.0f16) by(bit_vector);
            assert(f == 3.0f16);
        }
        fn pattern(x: f16) -> (r: bool)
            ensures
                r == x.ieee_eq(0.0f16),
        {
            match x {
                0.0 => true,
                _ => false,
            }
        }
        fn negative_zero_matches() {
            let r = pattern(-0.0f16);
            assert(r);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16_exec_fails ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        fn nan_not_determined(a: f16, b: f16) {
            let x = a / b;
            let y = a / b;
            assert(x == y); // FAILS
        }
        fn sentinel(a: f16, b: f16)
            ensures
                false, // FAILS
        {
            let x = a + b;
            let e = a == b;
            let m = -a;
            let w = a as f64;
            let i = a as i8;
            let c = b as u128;
            let f = 7u64 as f16;
            let t = a.to_bits();
        }
        }
    } => Err(err) => assert_fails(err, 2)
}

// f16's lossless `From` conversions (`f16: From<i8>`, `From<u8>`, `From<bool>`, `f64: From<f16>`)
// are the `as` casts, as for f32 and f64 (std_specs::convert); `Into` forwards to `From`. (Their
// impls carry `#[unstable_feature_bound(f16)]`, which `assume_specification` ignores.)
test_verify_one_file_with_options! {
    #[test] f16_from_into ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        fn int_to_f16(x: i8, y: u8) {
            let a = f16::from(x);
            assert(a == x as f16);
            let b: f16 = y.into();
            assert(b == y as f16);
            let e = x as f16;
            assert(a == e);
        }
        fn int_to_f16_exact(x: u8) {
            let a = f16::from(x);
            let n = a as u8;
            assert(!(x as f16).ieee_is_nan() && -1.0f16 < (x as f16) && (x as f16) < 256.0f16
                && (x as f16 as u8) == x) by(bit_vector);
            assert(n == x);
        }
        fn bool_to_f16(b: bool) {
            let a = f16::from(b);
            let c: f16 = b.into();
            assert(b ==> a == 1.0f16);
            assert(!b ==> a == 0.0f16 && !a.is_sign_negative_spec());
            assert(c == a);
        }
        fn f16_to_f64(x: f16) {
            let a = f64::from(x);
            assert(a.same_value(x as f64));
            assert(x.is_nan_spec() == a.is_nan_spec());
            let b: f64 = x.into();
            assert(!x.is_nan_spec() ==> a == b);
        }
        fn f16_to_f64_exact(x: f16)
            requires
                x.to_bits_spec() == 0x3c00u16,
        {
            let a = f64::from(x);
            assert(x == 1.0f16) by(bit_vector)
                requires
                    f16_to_bits(x) == 0x3c00u16,
            ;
            assert((1.0f16 as f64) == 1.0f64) by(bit_vector);
            assert(a == 1.0f64);
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16_from_into_fails ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        // a NaN's bits after the conversion are not determined
        fn f16_to_f64_nan_open(x: f16)
            requires
                x.is_nan_spec(),
        {
            let a = f64::from(x);
            let b = f64::from(x);
            assert(a == b); // FAILS
        }
        fn sentinel(x: i8, b: bool, f: f16) {
            let a = f16::from(x);
            let c = f16::from(b);
            let d = f64::from(f);
            assert(false); // FAILS
        }
        }
    } => Err(err) => assert_fails(err, 2)
}

// f128 has no ieee semantics: its casts, negation and `bit_vector` use are rejected (the f16
// versions of the first three tests were rejected before f16 was supported)
test_verify_one_file_with_options! {
    #[test] cast_int_to_f128_unsupported ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
            fn test_i32_as_f128(n: i32) {
                let y: f128 = n as f128;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support `as` cast from `i32` to `f128`")
}

test_verify_one_file_with_options! {
    #[test] cast_f128_to_int_unsupported ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
            fn test_f128_as_i32(f: f128) {
                let n: i32 = f as i32;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support `as` cast from `f128`")
}

test_verify_one_file_with_options! {
    #[test] cast_f128_to_f64_unsupported ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
            fn test_f128_as_f64(f: f128) {
                let d: f64 = f as f64;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support `as` cast from `f128` to `f64`")
}

// (fork) f128 has no ieee definitions: its arithmetic (`+`, `-`, `*`, `/`, `%`) and comparisons are
// accepted with uninterpreted results (`add_ensures`, `rem_ensures`, ..), which say nothing; negation,
// casts, `bit_vector` and the methods are rejected. Phase 4's `-F f128` gate will refuse f128 as a
// whole without the feature (plan 0003): this test then needs the feature.
test_verify_one_file_with_options! {
    #[test] f128_ops_say_nothing ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]
        use vstd::prelude::*;
        verus! {
            fn ops(x: f128, y: f128) {
                let a = x + y;
                let r = x % y;
                let c = x < y;
                let r2 = x % y;
                assert(r == r2); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] neg_f128_unsupported ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
            fn test_neg(f: f128) -> f128 {
                -f
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support unary negation of floating point values")
}

test_verify_one_file_with_options! {
    #[test] bit_vector_f128_unsupported ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f128))]

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
            proof fn test_bv(f: f128, g: f128)
                requires
                    f == g,
            {
                assert(f == g) by(bit_vector)
                    requires
                        f == g,
                ;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`bit_vector` prover cannot handle type `f128`")
}

// fork: with Z3 4.16.0, `wrong` verified (its fp.to_real gave 4x for every f16 in [0.5, 1));
// with the pinned Z3 5.4.2 it fails and `right` verifies
test_verify_one_file_with_options! {
    #[test] f16_as_real_in_bit_vector ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        proof fn right(x: f16) {
            assert(x == 0.5f16 ==> x as real == 0.5real) by(bit_vector);
        }
        proof fn wrong(x: f16) {
            assert(0.5f16.ieee_le(x) && x.ieee_lt(1.0f16) ==> x as real == (x.ieee_mul(4.0f16)) as real) by(bit_vector); // FAILS
        }
        }
    } => Err(err) => assert_fails(err, 1)
}
