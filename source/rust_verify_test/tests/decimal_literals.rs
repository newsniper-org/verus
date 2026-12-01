#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// In ghost code, an unsuffixed decimal literal like `1.5` is `spec_literal_decimal("1.5")`, whose
// type (`real`, `f32`, `f64`) comes from type inference. These forms used to fail type inference
// (E0282, E0283): a negated literal (also in parentheses, `-(1.5)`), `==` and `!=` with a literal
// operand, an ordering or `+`, `-`, `*`, `/` with the literal on the left, and a chain of
// comparisons with a literal.
// (The float conclusions below hold also where float comparisons and arithmetic are
// uninterpreted functions.)

test_verify_one_file! {
    #[test] negative_decimal_literals verus_code! {
        spec const NEG_F32: f32 = -2.25;

        spec fn neg_f64() -> f64 {
            -2.25
        }

        proof fn lets() {
            let a: f32 = -1.5;
            let b: f64 = -0.5;
            let c: real = -1.5;
            assert(a == -1.5f32);
            assert(f32_to_bits(a) == 0xbfc0_0000u32);
            assert(f64_to_bits(b) == 0xbfe0_0000_0000_0000u64);
            assert(c == -1.5real);
            assert(c + 1.5real == 0real);
            assert(NEG_F32 == -2.25f32);
            assert(neg_f64() == -2.25f64);
        }

        // the sign is part of the literal, so `-0.0` is negative zero
        proof fn negative_zero() {
            let z: f32 = -0.0;
            assert(f32_to_bits(z) == 0x8000_0000u32);
            assert(f32_to_bits(-0.0) == 0x8000_0000u32);
            assert(f64_to_bits(-0.0) == 0x8000_0000_0000_0000u64);
        }

        proof fn negative_zero_is_not_positive_zero() {
            assert(f32_to_bits(-0.0) == 0u32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] decimal_literal_equality verus_code! {
        proof fn eq_f32(x: f32) {
            assert(x == 1.5 ==> x == 1.5f32);
            assert(x == -1.5 ==> f32_to_bits(x) == 0xbfc0_0000u32);
            assert(1.5 == x ==> x == 1.5f32);
            assert(x != 1.5 ==> x != 1.5f32);
            assert(-0.5 != x ==> x != -0.5f32);
            assert(x == (2.5) ==> x == 2.5f32);
        }

        proof fn eq_f64(x: f64) {
            assert(x == -0.1 ==> x == -0.1f64);
        }

        proof fn eq_real(r: real) {
            assert(r == -1.5 ==> r + 1.5 == 0.0);
            assert(r * 2.0 == 1.0 ==> r == 0.5);
        }

        proof fn eq_fails(x: f32) {
            assert(x == 1.5 ==> x == 2.5f32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] decimal_literal_on_the_left verus_code! {
        proof fn ord_f32(x: f32) {
            assert(2.5 > x ==> x < 2.5f32);
            assert(-1.0 <= x ==> x >= -1.0f32);
            assert(1.0 >= x ==> x <= 1.0f32);
            assert(-1.0 < x ==> x > -1.0f32);
        }

        proof fn ord_real(r: real) {
            assert(0.0 < r ==> r > 0.0);
            assert(-1.5 >= r ==> r + 1.5 <= 0.0);
        }

        proof fn ord_fails(x: f32) {
            assert(2.5 > x ==> x < 2.0f32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] decimal_literal_chains verus_code! {
        proof fn chains(x: f32, y: f32, r: real) {
            assert(0.5 <= x <= 1.5 ==> x <= 1.5f32);
            assert(-1.0 < x < 1.0 ==> -1.0f32 < x);
            assert(x == y == -1.5 ==> f32_to_bits(y) == 0xbfc0_0000u32);
            assert(0.0 <= r <= 1.0 ==> r <= 2.0);
            assert(-1.0 < r < 1.0 ==> -2.0 < r);
        }

        proof fn chain_fails(r: real) {
            assert(0.0 <= r <= 1.0 ==> r < 1.0); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] negated_decimal_literals_in_parentheses verus_code! {
        proof fn parens(x: f32) {
            let a: f32 = -(1.5);
            let b: f32 = -(-1.5);
            let c: f64 = -((0.5));
            let d: real = -(-(-1.5));
            assert(f32_to_bits(a) == 0xbfc0_0000u32);
            assert(f32_to_bits(b) == 0x3fc0_0000u32);
            assert(f64_to_bits(c) == 0xbfe0_0000_0000_0000u64);
            assert(d == -1.5real);
            assert(d + 1.5 == 0.0);
            assert(x == -(2.5) ==> x == -2.5f32);
            assert(-(1.0) < x ==> x > -1.0f32);
        }

        // the signs are part of the literal: `-(0.0)` is negative zero, `-(-0.0)` positive zero
        proof fn zeros() {
            assert(f32_to_bits(-(0.0)) == 0x8000_0000u32);
            assert(f32_to_bits(-(-0.0)) == 0u32);
            assert(f64_to_bits(- -0.0) == 0u64);
        }

        proof fn zeros_fail() {
            assert(f32_to_bits(-(-0.0)) == 0x8000_0000u32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] decimal_literal_on_the_left_of_arithmetic verus_code! {
        // the literal takes the type of the other operand, and the operands keep their order,
        // so each form is the one with the suffix
        proof fn arith_f32(x: f32) {
            assert(2.0 * x == 2.0f32 * x);
            assert(1.5 + x == 1.5f32 + x);
            assert(1.0 - x == 1.0f32 - x);
            assert(3.0 / x == 3.0f32 / x);
            assert(-1.5 * x == -1.5f32 * x);
            assert(-(1.5) * x == -1.5f32 * x);
            assert((0.5) + x == 0.5f32 + x);
        }

        proof fn arith_f64(y: f64) {
            assert(2.0 * y == 2.0f64 * y);
            assert(1.0 - y == 1.0f64 - y);
            assert(3.0 / y == 3.0f64 / y);
        }

        proof fn arith_real(r: real) {
            assert(2.0 * r == r + r);
            assert(1.0 - r + r == 1.0);
            assert(-1.5 + r == r - 1.5);
            assert(0.5 * (2.0 * r) == r);
            let q: real = 1.0 / 4.0;
            assert(q == 0.25);
        }

        // in a `let`, a comparison and a chain
        proof fn contexts(x: f32, r: real) {
            let a: f32 = 2.0 * x;
            assert(a == 2.0f32 * x);
            assert(1.0 - r < 1.0 <==> r > 0.0);
            assert(0.0 <= 1.0 - r <= 1.0 <==> 0.0 <= r <= 1.0);
        }

        // two literals: the type comes from where the value goes
        proof fn two_literals() {
            let a: f32 = 1.5 + 2.5;
            assert(a == 1.5f32 + 2.5f32);
            let b: real = 1.0 - 0.25;
            assert(b == 0.75);
        }

        // `1.0 - x` is not `x - 1.0`
        proof fn order_kept(x: f32) {
            assert(1.0 - x == x - 1.0f32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

// float `+` is not commutative in the SMT encoding, so `2.0 + x` must not become `x + 2.0`
test_verify_one_file! {
    #[test] decimal_literal_on_the_left_of_addition_keeps_the_order verus_code! {
        proof fn add_order_kept(x: f32) {
            assert(2.0 + x == x + 2.0f32); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

// with no other operand to take the type from, the literal still needs a suffix
test_verify_one_file! {
    #[test] decimal_literals_without_a_type verus_code! {
        proof fn both_literals() {
            assert(1.5 == 1.5);
        }
    } => Err(err) => assert_rust_error_msg(err, "type annotations needed")
}

test_verify_one_file! {
    #[test] decimal_literal_arithmetic_without_a_type verus_code! {
        proof fn literals_only() {
            assert(1.5 + 2.5 == 4.0);
        }
    } => Err(err) => assert_rust_error_msg(err, "type annotations needed")
}
