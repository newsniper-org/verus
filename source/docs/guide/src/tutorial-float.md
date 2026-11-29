# Walkthrough: floating point — three equalities, classification, comparisons, `bit_vector`, constant patterns (fork, `fip+float`)

> **Fork extension.** This walkthrough shows, step by step, what this fork's `fip+float` branch
> adds for `f32` and `f64`. The full rules are in [Floating point](./reference-float.md). A Korean
> version is [here](./tutorial-float.ko.md).

## Before you start

The code of this walkthrough is in two files of the repository. The tests (`examples` in
`rust_verify_test`) verify both, so the code here cannot drift from what Verus does.

- `examples/guide/float_tutorial.rs`: examples that all verify
- `examples/guide/float_tutorial_errors.rs`: examples that fail on purpose (to see the errors)

In a built repository (branch `fip+float`):

```
cd source
source ../tools/activate
./target-verus/release/verus ../examples/guide/float_tutorial.rs --crate-type lib
#   verification results:: 14 verified, 0 errors
./target-verus/release/verus ../examples/guide/float_tutorial_errors.rs --crate-type lib
#   verification results:: 0 verified, 4 errors
```

To follow along, copy one of the files and edit it as each step's "Try it" says.

**One thing to remember:** in specifications a float is its IEEE **bit pattern**. So spec `==` on
floats compares bit patterns. It is not Rust's `==` (IEEE `==`), and most of this walkthrough is
about the difference.

## Step 1: a value is a bit pattern

```rust
proof fn t_bits() {
    // spec `==` on floats compares bit patterns
    assert(f32_to_bits(0.0f32) == 0u32);
    assert(f32_to_bits(-0.0f32) == 0x8000_0000u32);
    assert(0.0f32 != -0.0f32);
    assert(f64_to_bits(1.0f64) == 0x3ff0_0000_0000_0000u64);
}
```

- `f32_to_bits` and `f64_to_bits` give the bit pattern; vstd's `x.to_bits_spec()` is the same.
- `0.0` and `-0.0` differ only in the sign bit, so they differ for spec `==`.

**Try it:** add `assert(0.0f32 == -0.0f32);`. It fails.

## Step 2: three equalities

```rust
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
```

| | meaning | `-0.0` vs `0.0` | NaN vs NaN |
|---|---|---|---|
| `a == b`, `a.bits_eq(b)` | same bit pattern | different | equal only if the same pattern |
| `a.ieee_eq(b)` | IEEE `==` (Rust's `==`) | equal | never equal |
| `a.same_value(b)` | same bit pattern, or both NaN | different | always equal |

- `bits_eq` and `same_value` are in `vstd::float::FloatBitsProperties` (`use vstd::float::*;`).
- A NaN that an operation produces has an unspecified sign and payload in Rust (RFC 3514), so the
  result of a float operation can be promised only up to `same_value`. That is why it exists.

vstd's lemmas relate the three:

```rust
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
```

- `lemma_f64_ieee_eq`: on non-NaN values `ieee_eq` is `same_value`, except that `-0.0` equals `0.0`.
- `lemma_f64_ieee_classification`: vstd's bit-level predicates (`is_nan_spec`, ...) are
  `ieee_is_nan`, ...

## Step 3: classification

```rust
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
```

- There are `ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal`,
  `ieee_is_normal`, `ieee_is_negative` and `ieee_is_positive`.
- All of these are proved directly, without `by(bit_vector)` (upstream gives them a meaning only
  inside `by(bit_vector)`).
- A literal written as a string, as `spec_literal_decimal::<f64>("5e-324")`, is rounded to the
  nearest float.

### A trap: `ieee_is_negative` is not the sign bit

```rust
proof fn t_negative() {
    let neg_nan = spec_literal_decimal::<f32>("-NaN");
    // ieee_is_negative is false on every NaN ...
    assert(!neg_nan.ieee_is_negative());
    // ... while is_sign_negative_spec is the sign bit
    assert(neg_nan.is_sign_negative_spec());
    // -0.0 is negative (and not less than 0.0)
    assert((-0.0f32).ieee_is_negative() && !(-0.0f32).ieee_lt(0.0f32));
}
```

- `ieee_is_negative` is SMT-LIB's `fp.isNegative`: always false on NaN, and true on `-0.0`.
- For the raw sign bit, use vstd's `is_sign_negative_spec`.

## Step 4: comparisons

```rust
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
```

- The spec operators `<`, `<=`, `>`, `>=` on floats are `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`.
- Every comparison with a NaN is false, so `a < b` gives that neither `a` nor `b` is a NaN.

**Try it:** remove the `requires` of `t_compare`. The postcondition fails: for example, when `a` is
a NaN, `a <= b` is false.

## Step 5: proving with bits — `by(bit_vector)`

```rust
proof fn t_bit_vector(x: f32) {
    // the magnitude bits are zero exactly for the two zeros
    assert((f32_to_bits(x) & 0x7fff_ffffu32 == 0u32) == x.ieee_is_zero()) by (bit_vector);
    // NaN: all exponent bits set, and a nonzero fraction
    assert(x.ieee_is_nan() == (f32_to_bits(x) & 0x7f80_0000u32 == 0x7f80_0000u32 && f32_to_bits(x)
        & 0x007f_ffffu32 != 0u32)) by (bit_vector);
}
```

- `f32_to_bits` can be used inside `by(bit_vector)` (upstream rejects it there).
- `by(bit_vector)` proves facts with bit operations such as `&` well.
- Inside `by(bit_vector)` floats are SMT-LIB floating-point values. The default encoding's
  definitions are the same formulas, and the tests (`float_ieee_defs.rs`) check that the two agree.

## Step 6: float constants in `match`

```rust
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
```

- A float constant pattern matches with IEEE `==`, as in Rust, so `-0.0` takes the `0.0` arm.
- A NaN matches no constant pattern (rustc rejects NaN patterns).

`const`s, associated consts and negative literals work too:

```rust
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
```

- Range patterns (`0.0..=1.0`) are not supported yet (an error).
- Upstream rejects all float constant patterns (#3194, #3195).

## Step 7: failing on purpose

The examples of `examples/guide/float_tutorial_errors.rs`: each `// FAILS` line fails.

**Stating the result of a `match` with spec `==`.** `-0.0` takes the `0.0` arm, but
`-0.0 != 0.0` (bit equality).

```rust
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
```

It verifies with `ensures r == x.ieee_eq(0.0f64)` (Step 6).

**Confusing the sign bit with `ieee_is_negative`.**

```rust
proof fn e_sign(x: f32)
    requires
        x.is_sign_negative_spec(),
{
    assert(x.ieee_is_negative());  // FAILS: false when `x` is a NaN with the sign bit set
}
```

**Getting `same_value` from `ieee_eq`.** The two zeros are a counterexample.

```rust
proof fn e_same_value(a: f32, b: f32)
    requires
        a.ieee_eq(b),
{
    assert(a.same_value(b));  // FAILS: `-0.0` and `0.0` are ieee_eq, but not the same value
}
```

**The results of exec operations.** `+`, `*`, `==` and the others on floats in exec code have no
specification yet, so nothing can be proved about their results. The next stage (P2) relates
arithmetic up to `same_value` and comparisons exactly.

```rust
fn add(a: f32, b: f32) -> (r: f32)
    ensures
        // exec `+` on floats has no specification yet
        r.same_value(a.ieee_add(b)),  // FAILS
{
    a + b
}
```

## Appendix: at a glance

| To | Use |
|---|---|
| compare bit patterns | `a == b` or `a.bits_eq(b)` |
| Rust's `==` | `a.ieee_eq(b)` |
| equality ignoring how a NaN is represented | `a.same_value(b)` |
| test for NaN | `a.ieee_is_nan()` or `a.is_nan_spec()` |
| test for negative (not NaN) | `a.ieee_is_negative()` |
| the sign bit | `a.is_sign_negative_spec()` |
| order | `a < b` (= `a.ieee_lt(b)`) |
| facts with bit operations | `assert(..) by(bit_vector)` with `f32_to_bits` |
| branch on a float constant | `match x { 0.0 => .., _ => .. }` (IEEE `==`) |

More rules and what is trusted: [Floating point](./reference-float.md).
