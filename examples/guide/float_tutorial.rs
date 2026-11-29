#[allow(unused_imports)]
use verus_builtin::*;
#[allow(unused_imports)]
use verus_builtin_macros::*;
use vstd::float::*;
use vstd::prelude::*;

// The code of the tutorial `tutorial-float.md` (and `.ko.md`): every function here verifies.
verus! {

// ANCHOR: bits
proof fn t_bits() {
    // spec `==` on floats compares bit patterns
    assert(f32_to_bits(0.0f32) == 0u32);
    assert(f32_to_bits(-0.0f32) == 0x8000_0000u32);
    assert(0.0f32 != -0.0f32);
    assert(f64_to_bits(1.0f64) == 0x3ff0_0000_0000_0000u64);
}

// ANCHOR_END: bits
// ANCHOR: equalities
proof fn t_equalities() {
    let nan = spec_literal_decimal::<f32>("NaN");
    let neg_nan = spec_literal_decimal::<f32>("-NaN");
    // bits_eq is spec `==`: the zeros differ, and so do the two NaNs
    assert(!(0.0f32).bits_eq(-0.0f32));
    assert(!nan.bits_eq(neg_nan));
    // ieee_eq is Rust's `==`: the zeros are equal, and a NaN equals nothing
    assert((0.0f32).ieee_eq(-0.0f32));
    assert(!nan.ieee_eq(nan));
    // same_value ignores how a NaN is represented, and nothing else
    assert(nan.same_value(neg_nan));
    assert(!(0.0f32).same_value(-0.0f32));
}

// ANCHOR_END: equalities
// ANCHOR: lemmas
proof fn t_lemmas(a: f64, b: f64)
    requires
        a.same_value(b),
        !a.ieee_is_nan(),
    ensures
        a.ieee_eq(b),
{
    lemma_f64_ieee_classification(a);
    lemma_f64_ieee_eq(a, b);
}

// ANCHOR_END: lemmas
// ANCHOR: classify
proof fn t_classify() {
    let inf = spec_literal_decimal::<f64>("inf");
    let nan = spec_literal_decimal::<f64>("NaN");
    assert(inf.ieee_is_infinite() && !inf.ieee_is_nan());
    assert(nan.ieee_is_nan() && !nan.ieee_is_normal());
    assert((1.0f64).ieee_is_normal() && (0.0f64).ieee_is_zero());
    // the smallest positive subnormal f64 has bit pattern 1
    assert(f64_to_bits(spec_literal_decimal::<f64>("5e-324")) == 1u64);
    assert(spec_literal_decimal::<f64>("5e-324").ieee_is_subnormal());
}

// ANCHOR_END: classify
// ANCHOR: negative
proof fn t_negative() {
    let neg_nan = spec_literal_decimal::<f32>("-NaN");
    // ieee_is_negative is false on every NaN ...
    assert(!neg_nan.ieee_is_negative());
    // ... while is_sign_negative_spec is the sign bit
    assert(neg_nan.is_sign_negative_spec());
    // -0.0 is negative (and not less than 0.0)
    assert((-0.0f32).ieee_is_negative() && !(-0.0f32).ieee_lt(0.0f32));
}

// ANCHOR_END: negative
// ANCHOR: compare
proof fn t_compare(a: f64, b: f64)
    requires
        a < b,
    ensures
        !a.ieee_is_nan() && !b.ieee_is_nan(),
        !(b < a),
        a <= b,
{
}

proof fn t_compare_literals() {
    assert((-1.0f64) < 1.0f64);
    assert((-2.0f64) < -1.0f64);
    assert(!(spec_literal_decimal::<f64>("NaN") < 1.0f64));
    assert(!(spec_literal_decimal::<f64>("NaN") >= 1.0f64));
}

// ANCHOR_END: compare
// ANCHOR: bit_vector
proof fn t_bit_vector(x: f32) {
    // the magnitude bits are zero exactly for the two zeros
    assert((f32_to_bits(x) & 0x7fff_ffffu32 == 0u32) == x.ieee_is_zero()) by (bit_vector);
    // NaN: all exponent bits set, and a nonzero fraction
    assert(x.ieee_is_nan() == (f32_to_bits(x) & 0x7f80_0000u32 == 0x7f80_0000u32 && f32_to_bits(x)
        & 0x007f_ffffu32 != 0u32)) by (bit_vector);
}

// ANCHOR_END: bit_vector
// ANCHOR: match_zero
fn is_zero(x: f64) -> (r: bool)
    ensures
        r == x.ieee_eq(0.0f64),
        x == -0.0f64 ==> r,
{
    match x {
        0.0 => true,
        _ => false,
    }
}

// ANCHOR_END: match_zero
// ANCHOR: match_consts
const HALF: f32 = 0.5;

struct Limits;

impl Limits {
    const TWO: f32 = 2.0;
}

fn which(x: f32) -> (r: u8)
    ensures
        x.ieee_eq(0.5f32) ==> r == 1,
        x.ieee_eq(2.0f32) ==> r == 2,
        x.ieee_eq(-1.0f32) ==> r == 3,
        x.ieee_is_nan() ==> r == 0,
{
    match x {
        HALF => 1,
        Limits::TWO => 2,
        -1.0 => 3,
        _ => 0,
    }
}

// ANCHOR_END: match_consts
} // verus!
