// rust_verify/tests/example.rs expect-failures
#[allow(unused_imports)]
use verus_builtin::*;
#[allow(unused_imports)]
use verus_builtin_macros::*;
use vstd::float::*;
use vstd::prelude::*;

// The failing examples of the tutorial `tutorial-float.md` (and `.ko.md`): each `// FAILS`
// line fails.
verus! {

// ANCHOR: match_bits_fails
fn is_zero_bits(x: f64) -> (r: bool)
    ensures
        // `-0.0` matches `0.0`, but `-0.0 != 0.0` (bit equality)
        r == (x == 0.0f64),  // FAILS
{
    match x {
        0.0 => true,
        _ => false,
    }
}

// ANCHOR_END: match_bits_fails
// ANCHOR: sign_fails
proof fn e_sign(x: f32)
    requires
        x.is_sign_negative_spec(),
{
    assert(x.ieee_is_negative());  // FAILS: false when `x` is a NaN with the sign bit set
}

// ANCHOR_END: sign_fails
// ANCHOR: same_value_fails
proof fn e_same_value(a: f32, b: f32)
    requires
        a.ieee_eq(b),
{
    assert(a.same_value(b));  // FAILS: `-0.0` and `0.0` are ieee_eq, but not the same value
}

// ANCHOR_END: same_value_fails
// ANCHOR: exec_nan_fails
fn twice(a: f32, b: f32) {
    let x = a + b;
    let y = a + b;
    // if `a + b` is a NaN, the two runs may give NaNs with different bits
    assert(x == y);  // FAILS
}

// ANCHOR_END: exec_nan_fails
} // verus!
