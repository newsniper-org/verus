# Floating point (fork, `fip+float`)

> A walkthrough with examples: [Walkthrough: floating point](./tutorial-float.md).

This page describes what the fork's `fip+float` branch adds for `f32` and `f64`. The work is in
progress: so far the specification language (equalities, classification, comparisons) and
constant patterns. The executable operations (`+`, `*`, `==`, ... on floats in exec code) are not
yet tied to these (planned next).

## Values

In specifications a float is its IEEE bit pattern. So spec `==` on floats is equality of bit
patterns: `-0.0 != 0.0`, and two NaNs with different signs or payloads are different.
`f32_to_bits(x)` (vstd: `x.to_bits_spec()`) gives the pattern.

## Three equalities

| | meaning | `-0.0` vs `0.0` | NaN vs NaN |
|---|---|---|---|
| `a == b`, `a.bits_eq(b)` | same bit pattern | different | equal only if the same pattern |
| `a.ieee_eq(b)` | IEEE `==`, as Rust's `==` on floats | equal | never equal |
| `a.same_value(b)` | same bit pattern, or both NaN | different | always equal |

`bits_eq` and `same_value` are in `vstd::float::FloatBitsProperties`. `same_value` exists because
a NaN that an operation produces has an unspecified sign and payload in Rust (RFC 3514): the result
of an arithmetic operation can be specified only up to `same_value`.

## Classification and comparisons

`ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal`, `ieee_is_normal`,
`ieee_is_negative`, `ieee_is_positive`, `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt` and `ieee_ge`
(and the spec operators `<`, `<=`, `>`, `>=` on floats, which mean `ieee_lt` and so on) are now
defined in the default encoding, on the bit pattern. Before, they meant something only inside
`assert(..) by(bit_vector)`. So, for example, this verifies without `by(bit_vector)`:

```rust
proof fn zeros(x: f64)
    requires x == -0.0f64,
{
    assert(x.ieee_eq(0.0f64) && x.ieee_is_zero() && x.ieee_is_negative());
    assert(!x.ieee_lt(0.0f64));
}
```

`ieee_is_negative` and `ieee_is_positive` are SMT-LIB's `fp.isNegative` and `fp.isPositive`: false
on NaN, and true on `-0.0` (resp. `+0.0`). They differ from vstd's `is_sign_negative_spec`, which
is the raw sign bit (true on a NaN with the sign bit set).

The definitions are the same formulas as SMT-LIB's floating-point predicates in `by(bit_vector)`,
checked in both encodings by the tests `float_ieee_defs.rs` (wrong definitions fail in both). The
operations that return a float (`ieee_add`, `ieee_neg`, ...) stay uninterpreted outside
`by(bit_vector)`: there, every NaN result is one unknown bit pattern, which no definition on the
bits could match.

vstd's lemmas `lemma_f32_ieee_classification`, `lemma_f32_ieee_eq`, `lemma_f32_bits_eq` and
`lemma_f32_same_value_equivalence` (and the `f64` ones) relate the bit-level predicates of
`FloatBitsProperties` to these.

## `to_bits` in `by(bit_vector)`

`f32_to_bits` and `f64_to_bits` can be used inside `assert(..) by(bit_vector)` (upstream rejects
them there), so a property of a float can be stated on its bits in both modes:

```rust
assert(f32_to_bits(-0.0f32) == 0x8000_0000u32) by(bit_vector);
```

## Constant patterns

`match` (and `matches!`, `let .. else`) accepts `f32` and `f64` constant patterns: literals,
`const`s and associated consts. They match as in Rust, with IEEE `==`: `0.0` matches `-0.0`, and no
pattern matches a NaN (rustc rejects NaN patterns). Upstream rejects these patterns (#3194, #3195),
because it compared them with spec `==`, which differs from what the compiled program does.

```rust
fn zero(x: f64) -> (r: bool)
    ensures r == x.ieee_eq(0.0f64)
{
    match x {
        0.0 => true,
        _ => false,
    }
}
```

Range patterns on floats are still rejected. Until exec operations are tied to the definitions,
`if x == 0.0 { .. }` in exec code proves less than `match x { 0.0 => .. }`: exec `==` on floats is
still unspecified.

## What is trusted

The definitions in the default encoding are part of the trusted base (`vir/src/prelude.rs`,
`ieee_float_definitions`). They are derived from one table of the formats (exponent and
significand bits) that the `bit_vector` translation also uses, and checked against `by(bit_vector)`
by the tests above.
