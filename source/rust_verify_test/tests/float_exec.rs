#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork (fip+float P2): the executable float operations are specified by `vstd::float_exec`:
// arithmetic up to `same_value`, comparisons, negation and integer-to-float casts exactly,
// float-to-integer casts saturating, and the bit-level methods exactly.

test_verify_one_file_with_options! {
    #[test] comparisons_exact ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        // no `ieee_*` in this function: the link comes from the default broadcast group alone
        fn deterministic(a: f32, b: f32) {
            let x = a < b;
            let y = a < b;
            assert(x == y);
            let e1 = a == b;
            let e2 = a == b;
            assert(e1 == e2);
        }
        fn each(a: f64, b: f64) {
            let e = a == b;
            let n = a != b;
            let l = a < b;
            let le = a <= b;
            let g = a > b;
            let ge = a >= b;
            assert(e == a.ieee_eq(b) && n == !a.ieee_eq(b));
            assert(l == a.ieee_lt(b) && le == a.ieee_le(b) && g == a.ieee_gt(b) && ge == a.ieee_ge(b));
            assert(le == (l || e));
        }
        fn nan_not_equal_to_itself(a: f32)
            requires
                a.ieee_is_nan(),
        {
            let e = a == a;
            assert(!e);
            let l = a < a || a >= a;
            assert(!l);
        }
        fn zeros() {
            let z = 0.0f32 == -0.0f32;
            assert(z);
        }
        fn partial_cmp(a: f32, b: f32) {
            let o = a.partial_cmp(&b);
            assert(o == if a.ieee_lt(b) {
                Some(core::cmp::Ordering::Less)
            } else if a.ieee_gt(b) {
                Some(core::cmp::Ordering::Greater)
            } else if a.ieee_eq(b) {
                Some(core::cmp::Ordering::Equal)
            } else {
                None
            });
            assert(o.is_none() <==> (a.ieee_is_nan() || b.ieee_is_nan()));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] arithmetic_same_value ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn add(a: f32, b: f32) -> (r: f32)
            ensures
                r.same_value(a.ieee_add(b)),
        {
            a + b
        }
        fn ops(a: f64, b: f64) {
            let s = a - b;
            let m = a * b;
            let d = a / b;
            assert(s.same_value(a.ieee_sub(b)) && m.same_value(a.ieee_mul(b)) && d.same_value(a.ieee_div(b)));
        }
        fn assign_ops(a: f32, b: f32) {
            let mut x = a;
            x += b;
            assert(x.same_value(a.ieee_add(b)));
            x *= b;
        }
        fn exact_when_not_nan(a: f32, b: f32)
            requires
                !a.ieee_add(b).ieee_is_nan(),
        {
            let r = a + b;
            assert(r == a.ieee_add(b));
        }
        fn bit_vector(x: f32, y: f32) -> (z: f32)
            requires
                1.0f32 <= x <= 2.0f32,
                4.0f32 <= y <= 8.0f32,
            ensures
                5.0f32 <= z <= 10.0f32,
        {
            let z = x + y;
            assert(5.0f32 <= x.ieee_add(y) <= 10.0f32) by(bit_vector)
                requires
                    1.0f32 <= x <= 2.0f32,
                    4.0f32 <= y <= 8.0f32,
            ;
            z
        }
        fn nan_result(a: f32)
            requires
                a.ieee_is_infinite(),
        {
            let r = a - a;
            assert(a.ieee_sub(a).ieee_is_nan()) by(bit_vector)
                requires
                    a.ieee_is_infinite(),
            ;
            assert(r.is_nan_spec());
        }
        fn method_calls(a: f32, b: f32) {
            use core::ops::Add;
            let r = a.add(b);
            assert(r.same_value(a.ieee_add(b)));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // a NaN result's sign and payload are not determined, and two runs may differ
    #[test] arithmetic_nan_not_determined ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn deterministic(a: f32, b: f32) {
            let x = a + b;
            let y = a + b;
            assert(x == y); // FAILS
        }
        fn nan_sign_negative(a: f32)
            requires
                a.ieee_is_infinite(),
        {
            let r = a - a;
            assert(r.is_sign_negative_spec()); // FAILS
        }
        fn nan_sign_positive(a: f32)
            requires
                a.ieee_is_infinite(),
        {
            let r = a - a;
            assert(!r.is_sign_negative_spec()); // FAILS
        }
        fn nan_is_ieee_result(a: f32)
            requires
                a.ieee_is_infinite(),
        {
            let r = a - a;
            assert(r == a.ieee_sub(a)); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file_with_options! {
    #[test] negation_exact ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn neg(x: f32)
            requires
                x.to_bits_spec() == 0x7fc0_0000u32,
        {
            let y = -x;
            assert(y.to_bits_spec() == 0xffc0_0000u32);
            assert(y == x.ieee_neg());
            let z = -y;
            assert(z == x);
        }
        fn neg_method(x: f64) {
            use core::ops::Neg;
            let y = x.neg();
            assert(y == -x);
            assert(y.is_sign_negative_spec() != x.is_sign_negative_spec());
        }
        fn neg_ref(x: &f32) {
            let y = -x;
            assert(y == (*x).ieee_neg());
        }
        fn distinct_nans(x: f32, y: f32)
            requires
                x.to_bits_spec() == 0x7fc0_0000u32,
                y.to_bits_spec() == 0xffc0_0000u32,
        {
            let a = -x;
            let b = -y;
            assert(a.to_bits() != b.to_bits());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] casts ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn int_to_float_deterministic(n: i32) {
            let x = n as f64;
            let y = n as f64;
            assert(x == y);
            assert(x == n as f64);
        }
        fn float_to_int(f: f32, g: f64) {
            let a = 300.5f32 as u8;
            assert(a == 255);
            let b = -3.75f32 as i8;
            assert(-3.75f32 as i8 == -3i8) by(bit_vector);
            assert(b == -3);
            let c = -1000.0f64 as i8;
            assert(c == -128);
            let d = -0.5f32 as u32;
            assert(-0.5f32 as u32 == 0u32) by(bit_vector);
            assert(d == 0);
            let e = 3.75f32 as u16;
            assert(3.75f32 as u16 == 3u16) by(bit_vector);
            assert(e == 3);
            if f.is_nan() {
                let n = f as i64;
                assert(n == 0);
            }
            if g.is_infinite() && g.is_sign_positive() {
                let m = g as u128;
                assert(m == u128::MAX);
                let k = g as i32;
                assert(k == i32::MAX);
            }
        }
        fn f32_to_u128(f: f32)
            requires
                f.ieee_is_infinite(),
                !f.ieee_is_negative(),
        {
            let m = f as u128;
            assert(m == u128::MAX);
        }
        fn float_to_float(f: f32, d: f64) {
            let w = f as f64;
            assert(w.same_value(f as f64));
            let n = d as f32;
            assert(n.same_value(d as f32));
        }
        fn widen_exact(f: f32)
            requires
                !f.ieee_is_nan(),
        {
            let w = f as f64;
            assert((f as f64).ieee_is_nan() == f.ieee_is_nan()) by(bit_vector);
            assert(w == f as f64);
        }
        fn usize_casts(f: f64) {
            let u = 5.5f64 as usize;
            assert(5.5f64 as usize == 5usize) by(bit_vector);
            assert(u == 5);
            let i = -7.25f64 as isize;
            assert(-7.25f64 as isize == -7isize) by(bit_vector);
            assert(i == -7);
            let n = 18446744073709551616.0f64 as usize;
            assert(n == usize::MAX);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] casts_64 ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        global size_of usize == 8;
        fn big(f: f64) {
            let u = 4294967296.0f64 as usize;
            assert(4294967296.0f64 as usize == 4294967296usize) by(bit_vector);
            assert(u == 4294967296);
            let i = -9223372036854775808.0f64 as isize;
            assert(i == isize::MIN);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] casts_fail ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn narrow_nan(d: f64)
            requires
                d.ieee_is_nan(),
        {
            let x = d as f32;
            let y = d as f32;
            assert(x == y); // FAILS
        }
        // without the architecture, 2^32 as usize saturates only on a 32-bit target
        fn arch(f: f64) {
            let u = 4294967296.0f64 as usize;
            assert(u == usize::MAX); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] bit_methods ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn bits(x: f32, v: u64) {
            let b = x.to_bits();
            assert(b == x.to_bits_spec());
            let y = f64::from_bits(v);
            assert(y.to_bits_spec() == v);
            assert(y.to_bits() == v);
        }
        fn classify(x: f64) {
            let n = x.is_nan();
            let i = x.is_infinite();
            let f = x.is_finite();
            let s = x.is_sign_negative();
            let p = x.is_sign_positive();
            assert(n == x.ieee_is_nan() && i == x.ieee_is_infinite() && f == !(n || i));
            assert(s != p);
            let nm = x.is_normal();
            let sn = x.is_subnormal();
            assert(nm == x.ieee_is_normal() && sn == x.ieee_is_subnormal());
        }
        // the sign bit of a NaN, which `ieee_is_negative` does not see
        fn sign_of_nan(x: f32)
            requires
                x.to_bits_spec() == 0xffc0_0000u32,
        {
            let s = x.is_sign_negative();
            assert(s);
            assert(!x.ieee_is_negative());
        }
        fn abs_copysign(x: f32)
            requires
                x.to_bits_spec() == 0xffc0_0001u32,
        {
            let a = x.abs();
            assert(a.to_bits_spec() == 0x7fc0_0001u32);
            let c = a.copysign(-1.0f32);
            assert(c.to_bits_spec() == 0xffc0_0001u32);
            let z = (-0.0f64).abs();
            assert(z.to_bits_spec() == 0);
            let m = 2.5f64.copysign(-0.0f64);
            assert(m == -2.5f64);
        }
        proof fn in_spec(x: f32) {
            assert(x.is_nan() == x.is_nan_spec());
            assert(x.to_bits() == x.to_bits_spec());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // the specifications are consistent: `false` does not follow from them
    #[test] float_exec_sentinel ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn sentinel(a: f32, b: f32, d: f64, n: u64)
            ensures
                false, // FAILS
        {
            let x = a + b;
            let y = a + b;
            let s = a / b;
            let e = a == b;
            let l = a < b;
            let o = a.partial_cmp(&b);
            let m = -a;
            let w = a as f64;
            let c = d as f32;
            let i = d as i32;
            let u = d as u128;
            let f = n as f32;
            let t = a.to_bits();
            let k = a.abs();
            let g = a.copysign(b);
            let r = f32::from_bits(t);
        }
        fn sentinel_nan(a: f32)
            requires
                a.ieee_is_nan(),
            ensures
                false, // FAILS
        {
            let x = a + a;
            let y = -a;
            let z = a * 0.0f32;
            let e = a == a;
            let w = a as f64;
            let i = a as i8;
        }
    } => Err(err) => assert_fails(err, 2)
}
