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

test_verify_one_file_with_options! {
    #[test] methods ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn max_min(x: f32, y: f32) {
            let m = 1.0f32.max(2.0f32);
            assert(m == 2.0f32);
            let n = (-1.0f32).min(-0.0f32);
            assert(n == -1.0f32);
            let z = (-0.0f32).min(0.0f32);
            assert(z.ieee_is_zero());
            let a = x.max(y);
            assert(!x.is_nan_spec() && y.is_nan_spec() ==> a == x);
            assert(!x.is_nan_spec() && !y.is_nan_spec() ==> x <= a && y <= a);
        }
        fn clamp(x: f64) {
            let c = 5.0f64.clamp(0.0f64, 1.0f64);
            assert(c == 1.0f64);
            let d = x.clamp(0.0f64, 1.0f64);
            assert(!x.is_nan_spec() ==> 0.0f64 <= d <= 1.0f64);
            assert(x.is_nan_spec() ==> d.is_nan_spec());
        }
        fn signum(x: f32) {
            let s = (-0.0f32).signum();
            assert(s == -1.0f32);
            let t = x.signum();
            assert(!x.is_nan_spec() ==> (t == 1.0f32 || t == -1.0f32));
        }
        fn total_cmp(x: f64) {
            let o = (-0.0f64).total_cmp(&0.0f64);
            assert(o == core::cmp::Ordering::Less);
            let p = f64::from_bits(0x7ff8_0000_0000_0000u64).total_cmp(&f64::from_bits(0x7ff0_0000_0000_0000u64));
            assert(p == core::cmp::Ordering::Greater);
            let q = x.total_cmp(&x);
            assert(q == core::cmp::Ordering::Equal);
        }
        fn rounding(x: f32) {
            let r = 2.5f32.round();
            assert((2.5f32).ieee_round() == 3.0f32) by(bit_vector);
            assert(r == 3.0f32);
            let e = 2.5f32.round_ties_even();
            assert((2.5f32).ieee_round_ties_even() == 2.0f32) by(bit_vector);
            assert(e == 2.0f32);
            let f = (-1.5f32).floor();
            let c = (-1.5f32).ceil();
            let t = (-1.5f32).trunc();
            assert(f.same_value((-1.5f32).ieee_floor()) && c.same_value((-1.5f32).ieee_ceil()) && t.same_value((-1.5f32).ieee_trunc()));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] methods_fail ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        // either zero may be returned
        fn max_of_zeros() {
            let m = 0.0f32.max(-0.0f32);
            assert(m == 0.0f32); // FAILS
        }
        // `signum` of a NaN is some NaN
        fn signum_nan(x: f32)
            requires
                x.to_bits_spec() == 0x7fc0_0000u32,
        {
            let s = x.signum();
            assert(s == x); // FAILS
        }
        fn clamp_nan_bound(x: f32, b: f32)
            requires
                b.is_nan_spec(),
        {
            let c = x.clamp(0.0f32, b); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    // upstream PR #2232's opt-in module (vstd::contrib::assume_ieee_float, the same file); with
    // float_exec it also covers the operators (upstream lowers `x + y` to `add_ensures` since #3068)
    #[test] assume_ieee_float ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, PartialOrdIs};

        fn test1(x: f32, y: f32) -> (z: f32)
            requires
                1.0f32.is_le(&x),
                x.is_le(&2.0),
                4.0f32.is_le(&y),
                y.is_le(&8.0),
            ensures
                5.0f32.is_le(&z),
                z.is_le(&10.0),
        {
            broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;

            let z = x + y;
            assert(5.0f32.ieee_le(x.ieee_add(y)) && x.ieee_add(y).ieee_le(10.0)) by(bit_vector)
                requires
                    1.0f32.ieee_le(x),
                    x.ieee_le(2.0),
                    4.0f32.ieee_le(y),
                    y.ieee_le(8.0);
            z
        }

        // the module makes NaN results deterministic (its assumption)
        fn test_deterministic(x: f32, y: f32) {
            broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;

            let a = x + y;
            let b = x + y;
            assert(a == b);
        }

        fn test2(x: f32, y: f32) -> (z: f32)
            requires
                1.0f32.is_le(&x),
                x.is_le(&2.0),
                4.0f32.is_le(&y),
                y.is_le(&8.0),
            ensures
                5.0f32.is_le(&z),
                z.is_lt(&10.0),
        {
            broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;

            let z = x + y;
            assert(5.0f32.ieee_le(x.ieee_add(y)) && x.ieee_add(y).ieee_lt(10.0)) by(bit_vector) // FAILS
                requires
                    1.0f32.ieee_le(x),
                    x.ieee_le(2.0),
                    4.0f32.ieee_le(y),
                    y.ieee_le(8.0);
            z
        }

        fn sentinel(x: f32, y: f32)
            ensures
                false, // FAILS
        {
            broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;

            let a = x + y;
            let n = -x;
            let e = x == y;
            let l = x < y;
            let m = -n;
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    // the f32/f64 fields of a concrete struct or enum have the range of their type (a datatype
    // field invariant), so the links apply to them as to locals
    #[test] struct_fields ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        struct S {
            f: f32,
            d: f64,
        }
        enum E {
            A(f32),
            B,
        }
        fn field(s: &S, t: &S) {
            let r = s.f + 1.0f32;
            assert(r.same_value(s.f.ieee_add(1.0f32)));
            let b = s.f < t.f;
            assert(b == s.f.ieee_lt(t.f));
            let e = s.d == t.d;
            assert(e == s.d.ieee_eq(t.d));
        }
        fn field_mut(s: &mut S) {
            let ghost before = s.f;
            s.f = s.f + 1.0f32;
            assert(s.f.same_value(before.ieee_add(1.0f32)));
        }
        fn variant(e: E) {
            if let E::A(x) = e {
                let r = x + 1.0f32;
                assert(r.same_value(x.ieee_add(1.0f32)));
            }
        }
        proof fn range(s: S) {
            assert((f32_to_bits(s.f) as int) < 0x1_0000_0000);
            assert((f64_to_bits(s.d) as int) < 0x1_0000_0000_0000_0000);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // a float-to-float cast keeps NaN-ness
    #[test] casts_nan ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn t(x: f32, d: f64)
            requires
                x.is_nan_spec(),
                !d.is_nan_spec(),
        {
            let a = x as f64;
            assert(a.is_nan_spec());
            let b = d as f32;
            assert(!b.is_nan_spec());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // the lossless `From` conversions to f32 and f64 are `as` casts (std_specs::convert), so the
    // cast axioms apply; `Into` forwards to `From`
    #[test] from_into ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn int_to_float(x: i8, y: u16, z: i32, w: u32) {
            let a = f32::from(x);
            assert(a == x as f32);
            let b: f64 = y.into();
            assert(b == y as f64);
            let c = f64::from(z);
            assert(c == z as f64);
            let d: f64 = w.into();
            assert(d == w as f64);
            let e = x as f32;
            assert(a == e);
        }
        fn int_to_float_exact(x: u16) {
            let a = f32::from(x);
            let n = a as u16;
            assert(!(x as f32).ieee_is_nan() && -1.0f32 < (x as f32) && (x as f32) < 65536.0f32
                && (x as f32 as u16) == x) by(bit_vector);
            assert(n == x);
        }
        fn bool_to_float(b: bool) {
            let a = f32::from(b);
            let c: f64 = b.into();
            assert(b ==> a == 1.0f32);
            assert(!b ==> a == 0.0f32 && !a.is_sign_negative_spec());
            assert(c == if b { 1.0f64 } else { 0.0f64 });
        }
        fn float_to_float(x: f32) {
            let a = f64::from(x);
            assert(a.same_value(x as f64));
            let b: f64 = x.into();
            assert(x.is_nan_spec() ==> a.is_nan_spec());
            assert(!x.is_nan_spec() ==> a == b);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] from_into_fails ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        // a NaN's bits after the conversion are not determined
        fn float_to_float_nan_open(x: f32)
            requires
                x.is_nan_spec(),
        {
            let a = f64::from(x);
            let b = f64::from(x);
            assert(a == b); // FAILS
        }
        fn sentinel(x: i8, b: bool, f: f32) {
            let a = f32::from(x);
            let c = f64::from(b);
            let d = f64::from(f);
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    // recip and fract up to `same_value`; next_up/next_down by the bits, which is IEEE's nextUp
    // and nextDown (lemma_next_up, lemma_next_down)
    #[test] recip_fract_next ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_exec::*;
        fn recip(x: f32, d: f64) {
            let r = x.recip();
            assert(r.same_value(1.0f32.ieee_div(x)));
            let q = d.recip();
            assert(q.same_value(1.0f64.ieee_div(d)));
            let h = 2.0f32.recip();
            assert(1.0f32.ieee_div(2.0f32) == 0.5f32) by(bit_vector);
            assert(h == 0.5f32);
        }
        fn fract(x: f64) {
            let r = x.fract();
            assert(r.same_value(x.ieee_sub(x.ieee_trunc())));
            let a = (-2.5f64).fract();
            assert((-2.5f64).ieee_sub((-2.5f64).ieee_trunc()) == -0.5f64) by(bit_vector);
            assert(a == -0.5f64);
            // the fractional part of an integer is +0.0, also of a negative one
            let z = (-3.0f64).fract();
            assert((-3.0f64).ieee_sub((-3.0f64).ieee_trunc()) == 0.0f64) by(bit_vector);
            assert(z == 0.0f64 && !z.is_sign_negative_spec());
        }
        fn fract_inf(x: f32)
            requires
                x.is_infinite_spec(),
        {
            let r = x.fract();
            assert(x.ieee_sub(x.ieee_trunc()).ieee_is_nan()) by(bit_vector)
                requires
                    x.ieee_is_infinite(),
            ;
            assert(r.is_nan_spec());
        }
        fn next_up_down(x: f32) {
            let u = x.next_up();
            let d = x.next_down();
            proof {
                f32_exec::lemma_next_up(x, u);
                f32_exec::lemma_next_down(x, d);
            }
            assert(x.is_nan_spec() ==> u == x && d == x);
            assert(x.is_finite_spec() ==> x.ieee_lt(u) && d.ieee_lt(x));
        }
        fn next_up_least(x: f64, y: f64)
            requires
                x.is_finite_spec(),
                x.ieee_lt(y),
        {
            let u = x.next_up();
            proof {
                f64_exec::lemma_next_up(x, u);
            }
            assert(u.ieee_le(y));
        }
        fn next_up_examples() {
            let a = 1.0f32.next_up();
            assert(a.to_bits_spec() == 0x3f80_0001u32);
            let b = (-0.0f64).next_up();
            assert(b.to_bits_spec() == 1u64);
            let c = 0.0f64.next_down();
            assert(c.to_bits_spec() == 0x8000_0000_0000_0001u64);
            let m = f32::from_bits(0x7f7f_ffffu32);
            let i = m.next_up();
            assert(i.is_infinite_spec() && !i.is_sign_negative_spec());
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] recip_fract_next_fails ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_exec::*;
        // TINY.next_down() is +0.0, not -0.0
        fn next_down_tiny() {
            let t = f64::from_bits(1u64);
            let z = t.next_down();
            assert(z.is_sign_negative_spec()); // FAILS
        }
        // +inf is its own next_up
        proof fn next_up_not_always_greater(x: f32, r: f32)
            requires
                r.to_bits_spec() as int == f32_exec::next_up_bits(x),
            ensures
                !x.is_nan_spec() ==> x.ieee_lt(r), // FAILS
        {
        }
        fn sentinel(x: f32, y: f64) {
            let a = x.recip();
            let b = y.fract();
            let c = x.next_up();
            let d = y.next_down();
            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    // to/from_{le,be,ne}_bytes: the bits are the base-256 number of the bytes
    #[test] bytes ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        // the doc examples of core/src/num/f32.rs (12.5 is 0x4148_0000)
        fn doc_examples() {
            let x = f32::from_bits(0x4148_0000u32);
            let b = x.to_be_bytes();
            assert(b@ == seq![0x41u8, 0x48u8, 0x00u8, 0x00u8]);
            let l = x.to_le_bytes();
            assert(l@ == seq![0x00u8, 0x00u8, 0x48u8, 0x41u8]);
            let v = f32::from_be_bytes([0x41, 0x48, 0x00, 0x00]);
            assert(v == x);
            let w = f32::from_le_bytes([0x00, 0x00, 0x48, 0x41]);
            assert(w == x);
        }
        fn round_trip32(x: f32) {
            let l = x.to_le_bytes();
            let y = f32::from_le_bytes(l);
            assert(y == x);
            let b = x.to_be_bytes();
            let z = f32::from_be_bytes(b);
            assert(z == x);
            let n = x.to_ne_bytes();
            let w = f32::from_ne_bytes(n);
            assert(w == x);
        }
        fn round_trip64(x: f64) {
            let l = x.to_le_bytes();
            let y = f64::from_le_bytes(l);
            assert(y == x);
            let b = x.to_be_bytes();
            let z = f64::from_be_bytes(b);
            assert(z == x);
        }
        // bytes -> float -> bytes: the digits are unique (`lemma_base256_unique`)
        fn round_trip_bytes32(a: [u8; 4]) {
            let x = f32::from_be_bytes(a);
            let b = x.to_be_bytes();
            proof {
                let (sa, sb) = (a@.map_values(|v: u8| v as int), b@.map_values(|v: u8| v as int));
                reveal_with_fuel(vstd::float_exec::base256, 5);
                assert(vstd::float_exec::base256(sa) == vstd::float_exec::base256(sb));
                vstd::float_exec::lemma_base256_unique(sa, sb);
                assert forall|i: int| 0 <= i < 4 implies b@[i] == a@[i] by { assert(sa[i] == sb[i]); }
            }
            assert(b@ =~= a@);
        }
        fn round_trip_bytes64_le(a: [u8; 8]) {
            let x = f64::from_le_bytes(a);
            let b = x.to_le_bytes();
            proof {
                // little-endian: the most significant digit is the last byte
                let (sa, sb) = (
                    a@.reverse().map_values(|v: u8| v as int),
                    b@.reverse().map_values(|v: u8| v as int),
                );
                reveal_with_fuel(vstd::float_exec::base256, 9);
                assert(vstd::float_exec::base256(sa) == vstd::float_exec::base256(sb));
                vstd::float_exec::lemma_base256_unique(sa, sb);
                assert forall|i: int| 0 <= i < 8 implies b@[i] == a@[i] by {
                    assert(sa[7 - i] == sb[7 - i]);
                }
            }
            assert(b@ =~= a@);
        }
        fn digit(x: f64) {
            let l = x.to_le_bytes();
            assert(l@[7] as int == x.to_bits_spec() as int / 0x100_0000_0000_0000);
            assert(l@[0] as int == x.to_bits_spec() as int % 256);
        }
        // a NaN's bits go through unchanged
        fn nan_bits(x: f32)
            requires
                x.to_bits_spec() == 0x7fa0_0001u32,
        {
            let b = x.to_le_bytes();
            assert(b@[0] == 1u8 && b@[3] == 0x7fu8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] bytes_fails ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn sentinel(x: f32, y: f64) {
            let a = x.to_le_bytes();
            let b = y.to_be_bytes();
            let c = f32::from_ne_bytes(a);
            assert(c != x); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    // `%` is accepted with the uninterpreted `rem_ensures` (no axiom yet), as `+` has `add_ensures`
    #[test] rem_accepted ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::std_specs::ops::rem_ensures;
        fn rem_op(x: f32, y: f32) -> (r: f32)
            ensures
                rem_ensures::<f32>(x, y, r),
        {
            x % y
        }
        fn rem_assign(x: f64, y: f64) {
            let mut z = x;
            z %= y;
            assert(rem_ensures::<f64>(x, y, z));
        }
        fn rem_method(x: f32, y: f32) {
            use core::ops::Rem;
            let r = x.rem(y);
            assert(rem_ensures::<f32>(x, y, r));
        }
        fn rem_zero_divisor(x: f64) {
            let r = x % 0.0f64; // no precondition: a NaN
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] rem_value_open ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        // nothing about the value follows yet
        fn rem_value(x: f32, y: f32) {
            let r = x % y;
            assert(r.same_value(x)); // FAILS
        }
        fn rem_deterministic(x: f64, y: f64) {
            let a = x % y;
            let b = x % y;
            assert(a == b); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    // the f16 instances of the new specs (core methods; f16 `%` as a method)
    #[test] f16_recip_fract_next_bytes_rem ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::float_exec::*;
        use vstd::std_specs::ops::rem_ensures;
        verus! {
        fn methods(x: f16) {
            let r = x.recip();
            assert(r.same_value(1.0f16.ieee_div(x)));
            let f = x.fract();
            assert(f.same_value(x.ieee_sub(x.ieee_trunc())));
            let u = x.next_up();
            let d = x.next_down();
            proof {
                f16_exec::lemma_next_up(x, u);
                f16_exec::lemma_next_down(x, d);
            }
            assert(x.is_finite_spec() ==> x.ieee_lt(u) && d.ieee_lt(x));
            // core's doc example: 4356 goes up to 4360 (bits 0x6c41 to 0x6c42)
            let g = f16::from_bits(0x6c41u16);
            let h = g.next_up();
            assert(h.to_bits_spec() == 0x6c42u16);
        }
        fn bytes(x: f16) {
            let l = x.to_le_bytes();
            let b = x.to_be_bytes();
            assert(l@[0] == b@[1] && l@[1] == b@[0]);
            let y = f16::from_le_bytes(l);
            assert(y == x);
            let z = f16::from_be_bytes([0x3cu8, 0x00u8]);
            assert(z.to_bits_spec() == 0x3c00u16);
        }
        fn rem(x: f16, y: f16) {
            use core::ops::Rem;
            let r = x.rem(y);
            assert(rem_ensures::<f16>(x, y, r));
            let s = x % y;
            assert(rem_ensures::<f16>(x, y, s));
        }
        }
    } => Ok(())
}

// fork (fip+float): the operators of core's impls for references (`&a + b`, `a + &b`, `-&a`,
// `a += &b`, ..) have the specifications of the operators of the values, and the comparisons of
// references (`a < b` for `a, b: &f32`) are the IEEE comparisons, through the floats'
// `PartialEqSpecImpl`/`PartialOrdSpecImpl` (vstd::float_exec)
test_verify_one_file_with_options! {
    #[test] ref_operators ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdIs};
        fn arith(a: &f32, b: f32, c: &f64, d: f64) {
            let x = a + b;
            assert(x.same_value((*a).ieee_add(b)));
            let y = b - a;
            assert(y.same_value(b.ieee_sub(*a)));
            let z = c * d;
            assert(z.same_value((*c).ieee_mul(d)));
            let w = d / c;
            assert(w.same_value(d.ieee_div(*c)));
            let n = -a;
            assert(n == (*a).ieee_neg());
            let e = core::ops::Add::add(a, a);
            assert(e.same_value((*a).ieee_add(*a)));
            let mut m = d;
            m += c;
            assert(m.same_value(d.ieee_add(*c)));
            let mut q = b;
            q /= a;
            assert(q.same_value(b.ieee_div(*a)));
        }
        fn compare(a: &f32, b: &f32, c: &f64, d: &f64) {
            let l = a < b;
            assert(l == (*a).ieee_lt(*b));
            let le = a <= b;
            assert(le == (*a).ieee_le(*b));
            let g = c > d;
            assert(g == (*c).ieee_gt(*d));
            let ge = c >= d;
            assert(ge == (*c).ieee_ge(*d));
            let e = a == b;
            assert(e == (*a).ieee_eq(*b));
            let n = c != d;
            assert(n == !(*c).ieee_eq(*d));
            let o = a.partial_cmp(b);
            assert((o == Some(core::cmp::Ordering::Less)) == (*a).ieee_lt(*b));
        }
        // generic specifications of std see the floats' comparisons
        fn generic(a: Option<f32>, b: Option<f32>, s: &[f64], x: f64, lo: f32, hi: f32)
            requires
                s@.len() > 0,
                s@[0] == -x,
                x.ieee_is_zero(),
        {
            let e = a == b;
            assert(a.is_some() && b.is_some() ==> e == a.unwrap().ieee_eq(b.unwrap()));
            // (`-0.0` is contained in a slice of `0.0`: IEEE `==`)
            let h = s.contains(&x);
            assert(h);
            let r = lo..hi;
            let c = r.contains(&lo);
            assert(c == (lo.ieee_le(lo) && lo.ieee_lt(hi)));
        }
        proof fn specs(a: f32, b: f32) {
            assert(a.eq_spec(&b) == a.ieee_eq(b));
            assert(a.is_lt(&b) == a.ieee_lt(b));
            assert(a.is_le(&b) == a.ieee_le(b));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // the float comparisons are not spec `==`, and the results of `&a + b` are fixed only up to
    // `same_value`
    #[test] ref_operators_fail ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        fn nan_bits(a: &f32, b: f32) {
            let x = a + b;
            assert(x == (*a).ieee_add(b)); // FAILS
        }
        fn not_structural(a: &f64, b: &f64) {
            let e = a == b;
            if e {
                assert(*a == *b); // FAILS
            }
        }
        fn nan_not_contained(s: &[f32], x: f32)
            requires x.ieee_is_nan(), s@.len() > 0, s@[0] == x,
        {
            let h = s.contains(&x);
            assert(h); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[test] ref_operators_fip ["vstd", "-V alloc-check"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        #[verifier::fip]
        fn arith(a: &f32, b: f64, c: &f64) -> (r: f32)
            ensures r.same_value((*a).ieee_add(1.0f32))
        {
            let _s = c - b;
            let _m = b * c;
            let _n = -c;
            let mut w = b;
            w /= c;
            a + 1.0f32
        }
        #[verifier::fip]
        fn compare(a: &f32, b: &f32, s: &[f64], x: &f64) -> (r: bool)
            ensures r == ((*a).ieee_lt(*b) && (*a).ieee_eq(*a))
        {
            let _h = s.contains(x);
            a < b && a == a
        }
        fn counted(a: &f64, b: f64) -> f64
            allocates 0
            deallocates 0
        {
            let c = a + b;
            if a < &c { c } else { -a }
        }
        #[verifier::fip]
        fn classify_fip(x: f32) -> (r: bool)
            ensures r == x.ieee_is_nan()
        {
            let c = x.classify();
            c == core::num::FpCategory::Nan
        }
    } => Ok(())
}

// fork (fip+float): `classify` and `core::num::FpCategory`
test_verify_one_file_with_options! {
    #[test] classify ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use vstd::float::*;
        use core::num::FpCategory;
        fn each(x: f32, y: f64) {
            let c = x.classify();
            assert(c == vstd::float_exec::f32_exec::classify_spec(x));
            assert((c == FpCategory::Nan) == x.is_nan_spec());
            assert((c == FpCategory::Infinite) == x.is_infinite_spec());
            assert((c == FpCategory::Zero) == x.ieee_is_zero());
            assert((c == FpCategory::Subnormal) == x.ieee_is_subnormal());
            assert((c == FpCategory::Normal) == x.ieee_is_normal());
            let d = y.classify();
            let z = match d {
                FpCategory::Zero => true,
                _ => false,
            };
            assert(z == y.ieee_is_zero());
            let e = c == FpCategory::Nan;
            assert(e == x.ieee_is_nan());
            let n = d != FpCategory::Normal;
            assert(n == !y.ieee_is_normal());
            let k = c.clone();
            assert(k == c);
        }
        fn constants() {
            assert(1.0f32.classify() == FpCategory::Normal);
            assert((-0.0f64).classify() == FpCategory::Zero);
            let s = f32::from_bits(1);
            assert(s.classify() == FpCategory::Subnormal);
            let i = f64::from_bits(0xfff0_0000_0000_0000);
            assert(i.classify() == FpCategory::Infinite);
        }
        // core 1.100's `classify` tests the mantissa and exponent bits (core/src/num/f32.rs:796-803);
        // the specification agrees with it on every bit pattern
        proof fn is_core_f32(x: f32)
            ensures
                ({
                    let b = f32_to_bits(x);
                    let m = b & 0x007f_ffffu32;
                    let e = b & 0x7f80_0000u32;
                    x.classify() == if m == 0 && e == 0x7f80_0000u32 {
                        FpCategory::Infinite
                    } else if e == 0x7f80_0000u32 {
                        FpCategory::Nan
                    } else if m == 0 && e == 0 {
                        FpCategory::Zero
                    } else if e == 0 {
                        FpCategory::Subnormal
                    } else {
                        FpCategory::Normal
                    }
                }),
        {
            let b = f32_to_bits(x);
            assert(x.ieee_is_infinite() <==> (b & 0x007f_ffffu32) == 0 && (b & 0x7f80_0000u32) == 0x7f80_0000u32) by (bit_vector)
                requires b == f32_to_bits(x);
            assert(x.ieee_is_nan() <==> (b & 0x007f_ffffu32) != 0 && (b & 0x7f80_0000u32) == 0x7f80_0000u32) by (bit_vector)
                requires b == f32_to_bits(x);
            assert(x.ieee_is_zero() <==> (b & 0x007f_ffffu32) == 0 && (b & 0x7f80_0000u32) == 0) by (bit_vector)
                requires b == f32_to_bits(x);
            assert(x.ieee_is_subnormal() <==> (b & 0x007f_ffffu32) != 0 && (b & 0x7f80_0000u32) == 0) by (bit_vector)
                requires b == f32_to_bits(x);
        }
        proof fn is_core_f64(x: f64)
            ensures
                ({
                    let b = f64_to_bits(x);
                    let m = b & 0x000f_ffff_ffff_ffffu64;
                    let e = b & 0x7ff0_0000_0000_0000u64;
                    x.classify() == if m == 0 && e == 0x7ff0_0000_0000_0000u64 {
                        FpCategory::Infinite
                    } else if e == 0x7ff0_0000_0000_0000u64 {
                        FpCategory::Nan
                    } else if m == 0 && e == 0 {
                        FpCategory::Zero
                    } else if e == 0 {
                        FpCategory::Subnormal
                    } else {
                        FpCategory::Normal
                    }
                }),
        {
            let b = f64_to_bits(x);
            assert(x.ieee_is_infinite() <==> (b & 0x000f_ffff_ffff_ffffu64) == 0 && (b & 0x7ff0_0000_0000_0000u64) == 0x7ff0_0000_0000_0000u64) by (bit_vector)
                requires b == f64_to_bits(x);
            assert(x.ieee_is_nan() <==> (b & 0x000f_ffff_ffff_ffffu64) != 0 && (b & 0x7ff0_0000_0000_0000u64) == 0x7ff0_0000_0000_0000u64) by (bit_vector)
                requires b == f64_to_bits(x);
            assert(x.ieee_is_zero() <==> (b & 0x000f_ffff_ffff_ffffu64) == 0 && (b & 0x7ff0_0000_0000_0000u64) == 0) by (bit_vector)
                requires b == f64_to_bits(x);
            assert(x.ieee_is_subnormal() <==> (b & 0x000f_ffff_ffff_ffffu64) != 0 && (b & 0x7ff0_0000_0000_0000u64) == 0) by (bit_vector)
                requires b == f64_to_bits(x);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] classify_fail ["vstd"] => verus_code! {
        use vstd::prelude::*;
        use core::num::FpCategory;
        fn any(x: f64) {
            let c = x.classify();
            assert(c == FpCategory::Normal); // FAILS
        }
        fn nan_is_not_infinite(x: f32)
            requires x.ieee_is_nan(),
        {
            let c = x.classify();
            assert(c == FpCategory::Infinite); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] f16_ref_operators_and_classify ["no-auto-import-verus_builtin", "-V alloc-check"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        use vstd::float::*;
        use core::num::FpCategory;
        verus! {
        fn arith(a: &f16, b: f16) {
            let x = a + b;
            assert(x.same_value((*a).ieee_add(b)));
            let y = b * a;
            assert(y.same_value(b.ieee_mul(*a)));
            let mut w = b;
            w -= a;
            assert(w.same_value(b.ieee_sub(*a)));
            let n = -a;
            assert(n == (*a).ieee_neg());
        }
        #[verifier::fip]
        fn compare(a: &f16, b: &f16) -> (r: bool)
            ensures r == ((*a).ieee_le(*b) && !(*a).ieee_eq(*b))
        {
            a <= b && a != b
        }
        fn classify(x: f16) {
            let c = x.classify();
            assert((c == FpCategory::Subnormal) == x.ieee_is_subnormal());
            assert(1.0f16.classify() == FpCategory::Normal);
        }
        proof fn is_core_f16(x: f16)
            ensures
                ({
                    let b = f16_to_bits(x);
                    let m = b & 0x03ffu16;
                    let e = b & 0x7c00u16;
                    x.classify() == if m == 0 && e == 0x7c00u16 {
                        FpCategory::Infinite
                    } else if e == 0x7c00u16 {
                        FpCategory::Nan
                    } else if m == 0 && e == 0 {
                        FpCategory::Zero
                    } else if e == 0 {
                        FpCategory::Subnormal
                    } else {
                        FpCategory::Normal
                    }
                }),
        {
            let b = f16_to_bits(x);
            assert(x.ieee_is_infinite() <==> (b & 0x03ffu16) == 0 && (b & 0x7c00u16) == 0x7c00u16) by (bit_vector)
                requires b == f16_to_bits(x);
            assert(x.ieee_is_nan() <==> (b & 0x03ffu16) != 0 && (b & 0x7c00u16) == 0x7c00u16) by (bit_vector)
                requires b == f16_to_bits(x);
            assert(x.ieee_is_zero() <==> (b & 0x03ffu16) == 0 && (b & 0x7c00u16) == 0) by (bit_vector)
                requires b == f16_to_bits(x);
            assert(x.ieee_is_subnormal() <==> (b & 0x03ffu16) != 0 && (b & 0x7c00u16) == 0) by (bit_vector)
                requires b == f16_to_bits(x);
        }
        }
    } => Ok(())
}

// fork (fip+float): the methods whose precision Rust does not specify ("# Unspecified precision":
// `exp`, `sin`, `powf`, `to_degrees`, ..) are callable, with nothing said about their results.

test_verify_one_file_with_options! {
    #[test] unspecified_precision_callable ["no-auto-import-verus_builtin", "-V alloc-check"] => code! {
        #![feature(f16)]
        #![feature(float_gamma)]
        #![feature(float_erf)]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        // each one is callable (and in a function that allocates nothing)
        #[allow(deprecated)]
        fn call_f64(x: f64, y: f64, n: i32) -> (r: f64)
            allocates 0
        {
            let _a = x.powi(n);
            let _a = x.powf(y);
            let _a = x.exp();
            let _a = x.exp2();
            let _a = x.ln();
            let _a = x.log(y);
            let _a = x.log2();
            let _a = x.log10();
            let _a = x.abs_sub(y);
            let _a = x.cbrt();
            let _a = x.hypot(y);
            let _a = x.sin();
            let _a = x.cos();
            let _a = x.tan();
            let _a = x.asin();
            let _a = x.acos();
            let _a = x.atan();
            let _a = x.atan2(y);
            let (_s, _c) = x.sin_cos();
            let _a = x.exp_m1();
            let _a = x.ln_1p();
            let _a = x.sinh();
            let _a = x.cosh();
            let _a = x.tanh();
            let _a = x.asinh();
            let _a = x.acosh();
            let _a = x.atanh();
            let _a = x.gamma();
            let (_g, _sg) = x.ln_gamma();
            let _a = x.erf();
            let _a = x.erfc();
            let _a = x.to_degrees();
            let _a = x.to_radians();
            f64::exp(x)
        }
        #[allow(deprecated)]
        fn call_f32(x: f32, y: f32, n: i32) -> (r: f32)
            allocates 0
        {
            let _a = x.powi(n);
            let _a = x.powf(y);
            let _a = x.exp();
            let _a = x.exp2();
            let _a = x.ln();
            let _a = x.log(y);
            let _a = x.log2();
            let _a = x.log10();
            let _a = x.abs_sub(y);
            let _a = x.cbrt();
            let _a = x.hypot(y);
            let _a = x.sin();
            let _a = x.cos();
            let _a = x.tan();
            let _a = x.asin();
            let _a = x.acos();
            let _a = x.atan();
            let _a = x.atan2(y);
            let (_s, _c) = x.sin_cos();
            let _a = x.exp_m1();
            let _a = x.ln_1p();
            let _a = x.sinh();
            let _a = x.cosh();
            let _a = x.tanh();
            let _a = x.asinh();
            let _a = x.acosh();
            let _a = x.atanh();
            let _a = x.gamma();
            let (_g, _sg) = x.ln_gamma();
            let _a = x.erf();
            let _a = x.erfc();
            let _a = x.to_degrees();
            x.to_radians()
        }
        fn call_f16(x: f16, y: f16, n: i32) -> (r: f16)
            allocates 0
        {
            let _a = x.powi(n);
            let _a = x.powf(y);
            let _a = x.exp();
            let _a = x.exp2();
            let _a = x.ln();
            let _a = x.log(y);
            let _a = x.log2();
            let _a = x.log10();
            let _a = x.cbrt();
            let _a = x.hypot(y);
            let _a = x.sin();
            let _a = x.cos();
            let _a = x.tan();
            let _a = x.asin();
            let _a = x.acos();
            let _a = x.atan();
            let _a = x.atan2(y);
            let (_s, _c) = x.sin_cos();
            let _a = x.exp_m1();
            let _a = x.ln_1p();
            let _a = x.sinh();
            let _a = x.cosh();
            let _a = x.tanh();
            let _a = x.asinh();
            let _a = x.acosh();
            let _a = x.atanh();
            let _a = x.gamma();
            let (_g, _sg) = x.ln_gamma();
            let _a = x.erf();
            let _a = x.erfc();
            let _a = x.to_degrees();
            x.to_radians()
        }
        // fully in-place: no deallocation either
        #[verifier::fip]
        fn in_place(x: f64) -> (r: f64) {
            let a = x.powf(2.5);
            let b = x.to_radians();
            a + b
        }
        // the run-time check: the branch knows what it tested
        fn checked_sin(x: f64) -> (r: Option<f64>)
            ensures
                r matches Some(v) ==> v.ieee_ge(-1.0f64) && v.ieee_le(1.0f64),
        {
            let s = x.sin();
            if s >= -1.0 && s <= 1.0 {
                Some(s)
            } else {
                None
            }
        }
        // one call gives one value, which can be used twice
        fn one_call_one_value(x: f64) {
            let a = x.exp();
            let b = a;
            assert(a == b);
        }
        } // verus!
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] unspecified_precision_no_value ["no-auto-import-verus_builtin"] => code! {
        #![feature(f16)]
        #![feature(float_gamma)]
        #![feature(float_erf)]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        // two calls with the same argument need not agree
        fn exp_twice_f64(x: f64) {
            let a = x.exp();
            let b = x.exp();
            assert(a == b); // FAILS
        }
        fn exp_twice_f32(x: f32) {
            let a = x.exp();
            let b = x.exp();
            assert(a.ieee_eq(b)); // FAILS
        }
        fn exp_twice_f16(x: f16) {
            let a = x.exp();
            let b = x.exp();
            assert(a.same_value(b)); // FAILS
        }
        fn to_degrees_twice(x: f64) {
            let a = x.to_degrees();
            let b = x.to_degrees();
            assert(a == b); // FAILS
        }
        fn sin_cos_twice(x: f64) {
            let (s1, _c1) = x.sin_cos();
            let (s2, _c2) = x.sin_cos();
            assert(s1 == s2); // FAILS
        }
        // no range, special value or NaN facts
        fn sin_at_most_one(x: f64) {
            let s = x.sin();
            assert(s <= 1.0f64); // FAILS
        }
        fn cos_at_least_minus_one(x: f32) {
            let c = x.cos();
            assert(c.ieee_ge(-1.0f32)); // FAILS
        }
        fn tanh_at_most_one(x: f16) {
            let t = x.tanh();
            assert(t.ieee_le(1.0f16)); // FAILS
        }
        fn exp_of_zero() {
            let a = 0.0f64.exp();
            assert(a == 1.0f64); // FAILS
        }
        fn powi_zero(x: f64) {
            let p = x.powi(0);
            assert(p == 1.0f64); // FAILS
        }
        fn ln_gamma_sign(x: f64) {
            let (_g, s) = x.ln_gamma();
            assert(s == 1 || s == -1); // FAILS
        }
        fn sin_not_nan(x: f64)
            requires
                x.is_finite_spec(),
        {
            let s = x.sin();
            assert(!s.ieee_is_nan()); // FAILS
        }
        } // verus!
    } => Err(err) => assert_fails(err, 12)
}

test_verify_one_file_with_options! {
    #[test] unspecified_precision_exec_only ["no-auto-import-verus_builtin"] => code! {
        #![feature(f16)]
        #![feature(float_gamma)]
        #![feature(float_erf)]
        use vstd::prelude::*;
        use vstd::float::*;
        verus! {
        // exec only: a spec function cannot call one
        spec fn exp_spec(x: f64) -> f64 {
            x.exp()
        }
        } // verus!
    } => Err(err) => assert_vir_error_msg(err, "cannot call function `std::f64::impl&%0::exp` with mode exec")
}
