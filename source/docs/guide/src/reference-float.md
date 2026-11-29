# Floating point (fork, `fip+float`)

> A walkthrough with examples: [Walkthrough: floating point](./tutorial-float.md).

This page describes what the fork's `fip+float` branch adds for `f16`, `f32` and `f64`. The work is in
progress: so far the specification language (equalities, classification, comparisons, negation),
constant patterns, and the specifications of the executable operations (`+`, `<`, `as`, `abs`, ...
in exec code). A generic model of floats of any format is planned next.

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
checked in both encodings by the tests `float_ieee_defs.rs` (wrong definitions fail in both).

`ieee_neg` (spec `-x`) is defined too: it flips the sign bit, also of a NaN, as IEEE 754's
`negate` does, and `by(bit_vector)` encodes it the same way. (Upstream uses SMT-LIB's `fp.neg`
there, which has a single NaN, so `-x` is one unknown bit pattern for every NaN `x`.) The other
operations that return a float (`ieee_add`, `ieee_floor`, ...) stay uninterpreted outside
`by(bit_vector)`: there, every NaN result is one unknown bit pattern, which no definition on the
bits could match. Their results are bit patterns of the format, and the result of a spec cast has
the target type.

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

Range patterns on floats are still rejected.

## Executable operations

vstd's `float_exec` (in the default broadcast group) specifies the operations of exec code by the
spec operations:

| exec | specification |
|---|---|
| `a + b`, `a - b`, `a * b`, `a / b` (and `+=`, ...) | `r.same_value(a.ieee_add(b))`, ... |
| `a == b`, `!=`, `<`, `<=`, `>`, `>=` | `r == a.ieee_eq(b)`, ... (exactly) |
| `a.partial_cmp(&b)` | `Less`/`Greater`/`Equal` by `ieee_lt`/`ieee_gt`/`ieee_eq`; `None` if either is a NaN |
| `-x` | `r == -x`, i.e. `x.ieee_neg()` (exactly) |
| `n as f32` (an integer `n`) | `r == n as f32` (exactly: round to nearest, ties to even) |
| `x as f64`, `x as f32` (a float `x`) | `r.same_value(x as f64)`, ... |
| `x as i32` (a float `x`) | NaN gives 0; `x <= -2^31` gives `i32::MIN`; `x >= 2^31` gives `i32::MAX`; otherwise `x as i32` (round toward zero). The same for the other integer types; `usize`/`isize` by `usize::BITS` |
| `to_bits`, `from_bits`, `is_nan`, `is_infinite`, `is_finite`, `is_normal`, `is_subnormal`, `is_sign_negative`, `is_sign_positive`, `abs`, `copysign`, `total_cmp` | exactly, by the bits (`is_sign_negative` is the sign bit, not `ieee_is_negative`) |
| `max`, `min` | a NaN argument gives the other argument; two NaNs give a NaN; otherwise the larger (smaller) by `ieee_lt`, and of `0.0` and `-0.0` either |
| `clamp` | requires bounds that are not NaNs and `min <= max` (it panics otherwise); a NaN gives a NaN; otherwise the clamped value up to `ieee_eq` (a zero may have either sign) |
| `signum` | `1.0` or `-1.0` by the sign bit; a NaN for a NaN |
| `floor`, `ceil`, `round`, `round_ties_even`, `trunc` (std) | `r.same_value(x.ieee_floor())`, ... |

`same_value` is as far as Rust specifies a result: a NaN result has a sign and payload that Rust
leaves non-deterministic (RFC 3514), and two runs of the same operation can give different NaN
bits. When the IEEE result is not a NaN, `same_value` gives the exact value, and `by(bit_vector)`
can show that it is not a NaN:

```rust
fn add_small(x: f32, y: f32) -> (z: f32)
    requires
        1.0f32 <= x <= 2.0f32,
        4.0f32 <= y <= 8.0f32,
    ensures
        5.0f32 <= z <= 10.0f32,
{
    let z = x + y;
    assert(5.0f32 <= x.ieee_add(y) <= 10.0f32) by (bit_vector)
        requires
            1.0f32 <= x <= 2.0f32,
            4.0f32 <= y <= 8.0f32,
    ;
    z
}
```

So `if x == 0.0 { .. }` in exec code now proves as much as `match x { 0.0 => .. }`.

Not specified yet:
- `%`: Rust's is the truncated remainder, not IEEE's (SMT-LIB's `fp.rem`), so it has no spec
  operation to be related to. It is rejected.
- `sqrt` and `mul_add`: there is no spec operation for them yet.
- The methods whose precision Rust does not specify (`powf`, `exp`, `sin`, `to_degrees`, ...).
- `f32::NAN` and the other associated consts.
- Operators whose operands are references of different types: `&f32 + f32`, `f32 * &f32`,
  `x += &y` (rejected with a precondition that cannot be proved) and comparisons of `&&f32`. Dereference
  first: `*a + b`, `*a < *b`.
- `f128`.

### Assuming exact IEEE results (opt-in)

`vstd::contrib::assume_ieee_float` (the module of upstream PR #2232, the same file) assumes in
addition that arithmetic gives exactly `ieee_add` and so on, also the bits of a NaN:

```rust
broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;
```

Under it, every NaN that `+ - * /` produce is one and the same bit pattern, whatever the operands,
their order or the operation. Rust does not guarantee that: two runs of `a + b` may give different
NaNs, and x86_64 and AArch64 pass a NaN operand's payload on. So use it only where no arithmetic
NaN occurs, or where its bits do not matter. With `float_exec`, it also covers the operators: upstream lowers `a + b` to
`add_ensures` (#3068), which the module's axioms on `add_spec` alone do not reach.

## `f16`

`f16` (IEEE binary16: 5 exponent bits, 10 stored mantissa bits) has everything above: the ieee
operations and their definitions on the bits, `f16_to_bits` (vstd: `to_bits_spec`), literals,
constant patterns, `by(bit_vector)`, and the exec specifications. It is unstable in Rust, so a
crate that uses it needs `#![feature(f16)]`.

- A decimal literal of type `f16` (spec `spec_literal_decimal::<f16>(..)`, or exec `1.1f16`) is
  rounded once, from the decimal digits straight to binary16, as rustc does. Rounding through `f32`
  or `f64` first could give a different value.
- Every finite `f16` is at most 65504 in magnitude, so an `as` cast to `u16` or wider, or to `i32`
  or wider, saturates only at the infinities. 65520 and more round to infinity.
- The rounding methods (`floor`, `ceil`, `round`, `round_ties_even`, `trunc`) of `f16` are in
  `core`, so their specifications need no `std`.

## bfloat16 (`core::num::f16b`)

In Rust 1.100, bfloat16 (1 sign bit, 8 exponent bits, 7 stored mantissa bits) is
`core::num::f16b`, a library struct wrapping a `u16` (unstable feature `f16b`), with no
arithmetic. vstd (`std_specs::bfloat`) specifies all of it:

| exec | specification |
|---|---|
| `f16b::from_bits(b)`, `x.to_bits()` | `f16b_from_bits(b)`, `f16b_to_bits(x)` (also usable in spec code); every `u16` is a bfloat16 |
| `f32::from(x)`, `x.into()` | `f16b_to_f32(x)`: the f32 whose bits are the bfloat16 bits shifted 16 to the left (exact, as core computes it) |
| `==`, `!=`, `<`, `<=`, `>`, `>=`, `partial_cmp` | the IEEE comparisons of the widened values: a NaN equals nothing, `0.0 == -0.0` |
| `clone`, `default` | a copy; `+0.0` |

`FloatBitsProperties` (`to_bits_spec`, `is_nan_spec`, `bits_eq`, `same_value`, ...) is implemented
for `f16b`, with lemmas relating it to the widened f32 (`lemma_f16b_widen_classification`,
`lemma_f16b_widen_eq`). `f16b` is not a Verus float type: there are no `ieee_*` operations on it
and it cannot be used in `by(bit_vector)` (convert to f32 first). In `#[verifier::fip]` code, `!=`,
`<`, `<=`, `>` and `>=` on `f16b` are rejected, because they are trait-provided methods; use `==`
and `partial_cmp`.

## What is trusted

The definitions in the default encoding are part of the trusted base (`vir/src/prelude.rs`,
`ieee_float_definitions`). They are derived from one table of the formats (exponent and
significand bits) that the `bit_vector` translation also uses, and checked against `by(bit_vector)`
by the tests above.

The specifications of the executable operations (`vstd/float_exec.rs`) are axioms. They state what
Rust documents: IEEE 754 arithmetic rounding to nearest, ties to even; NaN results with
unspecified bits (RFC 3514); the `as` cast rules of the Reference; and what the methods' docs say.
One assumption goes beyond the documentation's words: that unary `-` flips the sign bit of a NaN
too. Rust lists `-` among the operations that keep a NaN's bits "except for possibly changing the
sign bit"; IEEE 754's `negate` and LLVM's `fneg` flip it. Targets that Rust documents as not
IEEE-compliant (i586's x87, MIPS's NaN encoding) are not covered.
