# Floating point (fork, `fip+float`)

> A walkthrough with examples: [Walkthrough: floating point](./tutorial-float.md).

This page describes what the fork's `fip+float` branch adds for `f16`, `f32` and `f64`. The work is in
progress: so far the specification language (equalities, classification, comparisons, negation),
constant patterns, the specifications of the executable operations (`+`, `<`, `as`, `abs`, ... in
exec code), `f16`, bfloat16, and a generic model of the binary formats with rounding modes.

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

`x as real` of a float is rejected inside `by(bit_vector)`. The pinned Z3 4.16.0 translates it to
`fp.to_real` and proves wrong values: `x == 0.5f32 ==> x as real == 2real` verified for a symbolic
`x` (see [Changes from upstream](./fork-changes.md)).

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
| `x.classify()` | `Nan`, `Infinite`, `Zero`, `Subnormal` or `Normal` by `ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal` (`float_exec::f32_exec::classify_spec`, also usable in spec code); `core::num::FpCategory`'s `==`, `!=`, `clone` and `match` work |
| `&a + b`, `a + &b`, `-&a`, `a += &b`, ... (core's impls for references) | as for the values: `r.same_value((*a).ieee_add(b))`, ... |
| `a < b`, `a == b`, ... with `a, b: &f32` | `r == (*a).ieee_lt(*b)`, ... (exactly) |
| `recip` | `r.same_value(1.0.ieee_div(x))` (core computes `1.0 / x`) |
| `fract` (std) | `r.same_value(x.ieee_sub(x.ieee_trunc()))`: exact; `+0.0` for an integer, a NaN for an infinity |
| `next_up`, `next_down` | exactly, by the bits (`f32_exec::next_up_bits`); `lemma_next_up`/`lemma_next_down` prove that this is IEEE's nextUp/nextDown: a NaN (and +inf, resp. -inf) unchanged, otherwise the least value above `x` (greatest below) |
| `to_le_bytes`, `to_be_bytes`, `to_ne_bytes`, `from_le_bytes`, .. | exactly: the bits are the base-256 number of the bytes, least significant first (`le`), most significant first (`be`), or in the target's order (`ne`); `float_exec::lemma_base256_unique` gives the round trip from bytes |
| `f64::from(n)`, `n.into()` (the lossless `From` of `i8`, `u8`, `i16`, `u16` to f32 and f64, `i32`, `u32` to f64, `f32` to f64; `i8`, `u8` to f16, `f16` to f64) | as `n as f64`: core implements them with `as` |
| `f32::from(b)` (a `bool`; also to f64 and f16) | `1.0` or `0.0` (positive) |
| `a % b` (and `%=`) | `rem_ensures(a, b, r)` only: accepted, no axiom yet |
| `mul_add` (std) | `mul_add_ensures(x, a, b, r)`; `f32_axioms::axiom_mul_add` and `f64_axioms::axiom_mul_add` (called explicitly, see below) say it is the model's `mul_add` |
| `exp`, `sin`, `powf`, `to_degrees`, ... (unspecified precision, below) | nothing about the result |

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

The floats implement `PartialEqSpecImpl` and `PartialOrdSpecImpl` (`obeys_eq_spec()` and
`obeys_partial_cmp_spec()` are true; `eq_spec` is `ieee_eq`, `partial_cmp_spec` gives
`Less`/`Greater`/`Equal`/`None` as `partial_cmp` does). So the generic specifications of std see
the IEEE comparisons too: comparisons of references, `Option<f32>`'s `==`, `<[f64]>::contains`,
`Range::contains`. `eq_spec` is not spec `==`: a NaN equals nothing, not even itself, and `0.0`
equals `-0.0`. So floats do not satisfy `vstd::laws_eq::obeys_concrete_eq`, and are not in
`laws_eq`. With `-V alloc-check`, vstd's `FbipPartialEq`/`FipPartialEq`/`FipStrictPartialEq` and the
`PartialOrd` markers hold for `f16`, `f32` and `f64` (their comparisons are instructions), so these
comparisons can be made in `#[verifier::fip]` functions.

Not specified yet:
- What `%` computes: Rust's is the truncated remainder, not IEEE's (SMT-LIB's `fp.rem`), and its
  documented formula `x - (x / y).trunc() * y` rounds where core does not. The model's `rem` is the
  exact remainder; an axiom waits for a proof that it is exact. `sqrt` and `mul_add` are specified
  through the generic model (see below).
- f16's `mul_add` axiom: where LLVM has no f16 fma it computes in f32 and rounds back, and for fma
  that double rounding can change the result.
- `f32: From<f16>`: it takes the unstable feature `f32_from_f16` of its own (the other f16
  conversions are specified above).
- `f32::NAN` and the other associated consts.
- References in spec and proof code: there, a reference as the right operand of a comparison
  (`a < b` with `b: &f32`) does not type-check, as for the integer types. Dereference: `*a < *b`.
- `f128`.

### Methods whose precision Rust does not specify

Rust documents some float methods under "Unspecified precision": "The precision of this function is
non-deterministic. This means it varies by platform, Rust version, and can even differ within the
same execution from one invocation to the next." On Rust 1.100 these are:
- `f32` and `f64`: `powi`, `powf`, `exp`, `exp2`, `ln`, `log`, `log2`, `log10`, `cbrt`, `hypot`,
  `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sin_cos`, `exp_m1`, `ln_1p`, `sinh`,
  `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `gamma`, `ln_gamma`, `erf`, `erfc` and the deprecated
  `abs_sub` (std); `to_degrees` and `to_radians` (core).
- `f16`: the same without `abs_sub`. `powi`, `cbrt`, `to_degrees` and `to_radians` are in core, the
  others in std.
- `gamma`, `ln_gamma` (`#![feature(float_gamma)]`) and `erf`, `erfc` (`#![feature(float_erf)]`) of
  `f32` and `f64` are unstable.

vstd lets exec code call them, and says nothing about their results:
- Each call returns a value of its own, which is not a function of the arguments. Two calls of
  `x.exp()` need not give the same value, and Verus cannot prove that they do. So there is no spec
  function `exp` for a result to be equal to, and spec code cannot call these methods.
- There are no range, special value or NaN facts either. Verus cannot prove `x.sin() <= 1.0`,
  `0.0f64.exp() == 1.0`, or that `x.sin()` of a finite `x` is not a NaN. The docs' examples show
  such values, but an example is not a guarantee, and the precision is unspecified.
- What is assumed: the methods open no invariants, do not unwind, and neither allocate nor
  deallocate. So they can be called under `-V alloc-check` and in `#[verifier::fip]` functions.

To use a result, test it at run time. The branch knows what it tested:

```rust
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
```

Future work: a specification of the values needs functions whose results are fixed. The `libm` crate
(a Rust port of musl's libm) computes these functions with fixed algorithms in plain Rust float
arithmetic, so its functions could be specified, or even verified, in terms of the operations
above. The std methods cannot: which code computes them is not fixed (the target's C library,
compiler-builtins, or the compiler itself, for a call it evaluates while compiling).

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

`f16` (IEEE binary16: 5 exponent bits, 10 stored mantissa bits) has the ieee operations and their
definitions on the bits, `f16_to_bits` (vstd: `to_bits_spec`), literals, constant patterns,
`by(bit_vector)`, and the exec specifications; the opt-in `assume_ieee_float` module is for `f32`
and `f64` only. It is unstable in Rust, so a crate that uses it needs `#![feature(f16)]`. The exec
specifications assume a target on which Rust's `f16` is reliable (`target_has_reliable_f16`), where
each operation is rounded to binary16 on its own. Verus checks this: where rustc does not set both
`cfg(target_has_reliable_f16)` and `cfg(target_has_reliable_f16_math)`, a crate that uses `f16`
is rejected (see [Targets](#targets)).

- A decimal literal of type `f16` (spec `spec_literal_decimal::<f16>(..)`, or exec `1.1f16`) is
  rounded once, from the decimal digits straight to binary16, as rustc does. Rounding through `f32`
  or `f64` first could give a different value.
- Every finite `f16` is at most 65504 in magnitude, so an `as` cast to `u16` or wider saturates
  at the top only for +inf, and a cast to `i32` or wider only at the infinities. (An unsigned cast
  gives 0 for every value at most -1, as for every float type.) 65520 and more round to
  infinity.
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
and it cannot be used in `by(bit_vector)` (convert to f32 first). `!=`, `<`, `<=`, `>` and `>=` on
`f16b` are methods that core's traits provide (`f16b`'s impls define only `eq` and `partial_cmp`),
so a call of them has no impl to resolve to. With `-V alloc-check`, vstd's marker impls for `f16b`
(`FipPartialEq`, `FipPartialOrd`) cover them, in `#[verifier::fip]` functions too (see
[Allocation bounds](./reference-allocates.md), "Operator traits").

## The generic model (`vstd::float_model`)

`GenericFloat<EXPONENT, MANTISSA>` is a value of the IEEE 754 binary format with `EXPONENT`
exponent bits and `MANTISSA` stored mantissa bits, as its bit pattern (spec only). `MANTISSA` does
not count the hidden bit: f16 is `GenericFloat<5, 10>`, bfloat16 `<8, 7>`, f32 `<8, 23>`, f64
`<11, 52>`. `wf()` says that the format is one the model covers (2 <= E, 1 <= M, 1 + E + M <= 128,
and M <= emax, as in every IEEE format; `lemma_wf_format_ieee` proves it for f16, bfloat16, f32 and
f64) and that the bits fit.

- **Format:** `bias()`, `emin()`, `emax()` (IEEE's; Rust's `MIN_EXP`/`MAX_EXP` are one more),
  `precision()` (M + 1, Rust's `MANTISSA_DIGITS`), `overflow_threshold()`.
- **Fields and value:** `sign_bit()`, `biased_exponent()`, `mantissa_field()`, `from_fields(..)`,
  and `value()`, the real value of a finite float: `significand() * 2^quantum()`.
- **Classification, equalities, comparisons:** `is_nan`, `is_infinite`, `is_finite`, `is_zero`,
  `is_subnormal`, `is_normal`, `is_negative`, `is_positive`; `bits_eq`, `same_value`, `ieee_eq`;
  `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`.
- **Rounding:** `RoundingMode` (`NearestTiesToEven`, `NearestTiesToAway`, `TowardPositive`,
  `TowardNegative`, `TowardZero`), `round_real(r, rm)`, a real rounded to the format, and
  `round_int(v, rm)`, a real rounded to an integer.
- **Operations, each with a rounding mode:** `add`, `sub`, `mul`, `div`, `mul_add` (fused),
  `sqrt`, `rem` (truncated, Rust's `%`: exact), `round_to_integral`, `from_int`, and
  `convert::<E2, M2>` to another format. The operations, not `round_real`, decide the sign of an
  exact zero and the special cases (`0 * inf`, `inf - inf`, `x / 0`, ..). NaN results are one
  quiet NaN; relate them only up to `same_value`. `sqrt` needs no real square root: it rounds
  through an integer square root and compares squares (`round_sqrt`).

`Float<E, M>` gives a type its format: `x.model()` for f16, f32, f64, `core::num::f16b` and
`GenericFloat` itself.

**Proved** (vstd, no trust):
- `lemma_f16_model`, `lemma_f32_model`, `lemma_f64_model`: the model's classification,
  equalities, comparisons (`<`, `<=`, `>`, `>=`) and negation are the builtin `ieee_*`.
  `lemma_f16b_model`: for bfloat16, NaN, infinity, finiteness and the sign bit by its bits, and
  the classification, equalities and comparisons as those of the widened f32.
- `lemma_compare_ieee`: the comparisons on every pair of bit patterns, in three classes that cover
  them all. With a NaN, `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt` and `ieee_ge` are false;
  between finite values they are `==`, `<`, `<=`, `>` and `>=` of `value()` (so -0 and +0 are
  equal and neither is below the other); otherwise -inf is below and +inf above every other
  value, and an infinity equals only itself.
- `lemma_round_real_rne`, `lemma_round_real_nearest`: `round_real` with `NearestTiesToEven` is
  IEEE's rounding to nearest. For a real a > 0 below `overflow_threshold()` (the largest finite
  value plus half its ulp), no finite float is nearer to a than the result, and a finite float
  as near with another value means a tie, where the result's significand is even; from the
  threshold on, the result is +inf.
- `lemma_round_representable`: a finite nonzero value rounds to itself, in every mode.
- `lemma_convert_widening`: a conversion to a format with at least as many exponent and mantissa
  bits is exact and does not depend on the mode (f16 to f32, bfloat16 to f32, f32 to f64, ..);
  `lemma_f16b_widen_is_convert`: core's bfloat16-to-f32 widening is that conversion.
- `lemma_round_sqrt`: for any s >= 0 with s * s == v, `round_sqrt(v, rm)` is `round_real(s, rm)`,
  the root rounded once, in every mode.
- `lemma_sqrt_ieee`: `sqrt` on every bit pattern, below.
- `lemma_round_int` (and `lemma_round_nonneg_to_int` for a magnitude): the integer
  `round_int(v, rm)` of each mode: `TowardNegative` floor(v), `TowardPositive` ceil(v),
  `TowardZero` the one of them toward zero, and the nearest modes an integer no farther from v
  than any other, a tie going away from zero (`NearestTiesToAway`) or to the even one
  (`NearestTiesToEven`).
- `lemma_round_to_integral_ieee`: `round_to_integral` on every bit pattern, in five classes that
  cover them all: a NaN gives a NaN; a zero and an infinity give themselves; a finite nonzero
  value with `quantum() >= 0` (an integer) gives itself; any other finite value (magnitude below
  2^M) gives the finite value `round_int(x.value(), rm)`, which is representable because M <=
  emax. The result of a finite x keeps its sign bit, also when it is zero (`ceil(-0.5)` is -0).

### The square root on every bit pattern

`lemma_sqrt_ieee` splits the bit patterns of a format into five classes that cover them all and
says what `sqrt` (rounding to nearest, ties to even) gives on each. For f64 the classes have these
sizes, which add up to 2^64:

| class | f64 bit patterns | `sqrt` |
|---|---|---|
| NaN | 2^53 - 2 | a NaN |
| +0, -0 | 2 | itself |
| +inf | 1 | +inf |
| sign bit set otherwise (-inf, negative finite) | 2^63 - 2^52 | a NaN |
| positive finite | 2^63 - 2^52 - 1 | the finite positive float nearest to the root, ties to even |

That is IEEE 754's squareRoot. The last class is one theorem over all its members: the result is
`round_real` of the root (`lemma_round_sqrt`), which is the nearest float (`lemma_round_real_nearest`),
and the root of a finite value is below 2^emax, so it never overflows.

### How Rust computes `sqrt`

Rust documents `f32::sqrt` and `f64::sqrt` as "the rounded infinite-precision result", IEEE 754's
`squareRoot`; `f16::sqrt` is core's (unstable). None of them is a `const fn`, so a square root is
never computed at compile time. In Rust 1.100:

| where | how | the model's `sqrt`? |
|---|---|---|
| LLVM, x86_64 (SSE2), aarch64, riscv, .. | `llvm.sqrt.f32`/`.f64`: the hardware instruction (`sqrtss`, `sqrtsd`, `fsqrt`) | yes |
| LLVM, `f16` | `llvm.sqrt.f16`: native where there is one, else in f32 and rounded back | yes: double rounding is harmless for sqrt when the wider format has at least 2p + 2 bits (24 >= 2 * 11 + 2) |
| Cranelift and GCC backends, `f16` | core's fallback `sqrtf32(x as f32) as f16` (Cranelift) or the same in GCC IR | yes, for the same reason |
| libm (compiler-builtins), targets without a hardware square root | an integer algorithm (musl's), round to nearest; libm's tests require exact results | yes |
| i586 (x87, no SSE2) | x87 `fsqrt` | not covered (Rust documents x87 as not IEEE-compliant; an f64 result can be rounded twice) |

`f128` is not a Verus float type. vstd specifies the executable `f16::sqrt`, `f32::sqrt` and
`f64::sqrt` with `sqrt_ensures(x, r)` (a relation, because a NaN result's bits are open), and
`f16_axioms::axiom_sqrt(x, r)` (and the f32 and f64 ones) says that `r` is the model's `sqrt` of `x`
up to `same_value`.

`mul_add` is specified the same way: `mul_add_ensures(x, a, b, r)` for f16, f32 and f64, and
`f32_axioms::axiom_mul_add(x, a, b, r)` and `f64_axioms::axiom_mul_add` say that `r` is the model's
`mul_add` (one rounding, to nearest, ties to even) up to `same_value`. std documents `f32::mul_add`
and `f64::mul_add`: "The result of this operation is guaranteed to be the rounded
infinite-precision result. It is specified by IEEE 754 as `fusedMultiplyAdd` and guaranteed not
to change." The axiom relates the executable result to the model, not to `by(bit_vector)`'s
`fp.fma` (which Verus does not use).

The model's `sqrt`, transcribed to integer Rust, was also compared with core's `sqrt` bit for bit:
all 65536 f16 patterns (and the f16 and bfloat16 roots computed in f32 and rounded back), all
2^32 f32 patterns, and for f64 every input with an exact root, every input whose root is within
2^-33 ulp of a rounding midpoint (generated by Hensel lifting), every sign and exponent with edge
and random mantissas, and 3 * 10^9 random patterns. There was no difference.

**Trusted, and only where called:** `f16_axioms::axiom_add` (and `axiom_sub`, `axiom_mul`,
`axiom_div`, `axiom_sqrt`, `axiom_mul_add` (f32 and f64 only), `axiom_round_to_integral`, `axiom_from_real`, `axiom_to_real`,
`axiom_from_i32` and the other integer types), the same for `f32_axioms` and `f64_axioms`, and
`axiom_convert_f16_f32`/`_f16_f64`/`_f32_f64`. They say that the builtin ieee operations and the
executable `sqrt`, which round to nearest, ties to even, give the model's result (up to
`same_value` where it can be a NaN). They are not in a broadcast group. The tests compute boundary
cases both through them and in `by(bit_vector)`: `(-0) + (-0) = -0`, `1 - 1 = +0`, `0 * inf` is
NaN, `1 / -0 = -inf`, the f16 overflow tie `65504 + 16` (to infinity), and half the smallest f16
subnormal (to `+0`).

### The `half` crate in terms of the model

vstd cannot specify the `half` crate (a separate crate), but its operations have these meanings
(half 2.7.1), which an `assume_specification` can state with the model:

| `half` | meaning |
|---|---|
| `f16::from_f32`, `from_f32_const`; `bf16::from_f32` | `convert` to `<5, 10>` / `<8, 7>` with `NearestTiesToEven`; a NaN keeps its sign and top payload bits with the quiet bit set |
| `to_f32`, `to_f64` (both types) | the widening conversion: exact |
| `f16::from_f64` | depends on the target: on aarch64 a single `convert` (ties to even); on x86 (and for slices) `convert` to `<8, 23>` then to `<5, 10>`; in software (and on loongarch) `convert` to `<11, 20>` with `TowardZero`, then to `<5, 10>`. All three are one of the two nearest values, but they can differ |
| `bf16::from_f64` | `convert` to `<11, 20>` with `TowardZero`, then to `<8, 7>` |
| `+ - * /` | the model's operation with `NearestTiesToEven` (computed in f32 and rounded back, which here is exact), up to `same_value` |
| `sqrt` (only with the `num-traits` feature, `num_traits::Float`) | `from_f32(to_f32().sqrt())`: the model's `sqrt` with `NearestTiesToEven` (24 >= 2 * 11 + 2 for f16, 24 >= 2 * 8 + 2 for bfloat16; compared for all 65536 patterns of each) |
| `hypot` (`num-traits`) | `f32::hypot` of the widened values, rounded back; std's `f32::hypot` is the platform's `hypotf`, whose precision Rust does not specify |
| `%` | `rem`, exact |
| `==`, `partial_cmp`, `total_cmp`, classification, `-`, `copysign`, `max`, `min`, `clamp`, `signum` | bit operations, exact and deterministic (unlike Rust's own `max`/`min`) |
| `mul_add` | the f32 fused result converted to f16, not the model's `mul_add` |
| `Sum`, `Product` on aarch64 with fp16 | both fold from +0 (a bug in half 2.7.1): `Product` gives a zero for finite factors and a NaN with an infinite or NaN one, and an empty `Sum` (or one of only -0) gives +0 where the other targets give -0 |

`core::num::f16b::from_bits(h.to_bits())` converts a `half::bf16` to core's bfloat16 losslessly.

## Targets

The specifications are those of IEEE 754 arithmetic, each operation rounded on its own. Rust
gives that on most targets, but not on all. When the crate being verified has a float type
(`f16`, `f32` or `f64`, anywhere in its Verus code, also only in specifications), Verus reads
rustc's target, the target features that are enabled and the cfg set, and reports once per crate:

| target | Verus |
|---|---|
| x86 or x86-64 without SSE2 and not soft-float (the i586 targets, or `-C target-feature=-sse2`): floats are computed with the x87 FPU | error. Rust's platform support: "Floating-point support on i586 targets is non-compliant: the x87 registers and instructions used for these targets do not provide IEEE-754-compliant behavior, in particular when it comes to rounding and NaN payload bits." With SSE2 enabled (`-C target-feature=+sse2`, or `-C target-cpu=pentium4` or later) there is no error |
| `f16`, where rustc does not set both `cfg(target_has_reliable_f16)` and `cfg(target_has_reliable_f16_math)` (in rustc 1.100: x86-64 Windows with the GNU toolchain, not `gnullvm`; with an LLVM older than 22, also Arm64EC, C-SKY, PowerPC, SPARC and WebAssembly) | error, for a crate that uses `f16` |
| PowerPC SPE (e500), m68k, Xtensa with its single-precision FPU (ESP32, ESP32-S3), C-SKY with an FPU, Hexagon, AMD GPUs (all tier 3) | warning: their floating point has not been checked |
| MIPS before r6: the legacy NaN encoding, where the quiet bit is inverted | nothing: the specifications say nothing about the bits of a NaN that an operation makes |
| i686 and the other x86 targets with SSE2: the C ABI returns floats in an x87 register, so "NaN payload bits can be lost" (Rust's platform support; "Functions with the default Rust ABI are not affected") | nothing. A specification that gives the bits of a NaN returned by an `extern "C"` function may not hold there |

Soft-float targets (compiler-builtins) and the other targets compute IEEE 754 arithmetic. vstd
itself is not checked, so that it can be built for any target: a crate that runs float operations
has float types itself, and is checked. bfloat16 (`f16b`) is not checked: it has no arithmetic,
and its widening to `f32` is exact on every target.

`-V float-target-test=<facts>` (for testing Verus) also checks a crate against a made-up target,
given by comma-separated facts: `arch:<target_arch>`, `abi:<target_abi>`, `rustc-abi:<abi>`,
`cpu:<cpu>`, `feature:<target feature>` (any number), `reliable:f16`, `name:<name>`. For example,
`-V float-target-test=arch:x86,feature:x87` is an i586 target. The real target is still checked.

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
IEEE-compliant are not covered: i586's x87 is rejected, and MIPS's NaN encoding and the C ABI of
i686 are only documented (see [Targets](#targets)).

The generic model (`vstd/float_model.rs`) is proved, except for two trusted parts. The per-width
axioms hold only where a proof calls them (see above). The specifications of the executable
`f16::sqrt`, `f32::sqrt` and `f64::sqrt` (and of `mul_add`) apply to every call: they give the
uninterpreted `sqrt_ensures(x, r)` (`mul_add_ensures(x, a, b, r)`), and assume that the method opens
no invariants, does not unwind, and neither allocates nor deallocates.

The specifications of the methods whose precision Rust does not specify (the end of
`vstd/float_exec.rs`) say nothing about a result. They assume that each method opens no invariants,
does not unwind, and neither allocates nor deallocates. Rust's code shows the first two: each
method is an intrinsic marked `#[rustc_nounwind]`, a C function declared `extern "C"` (std's
`sys/cmath.rs`, core's `num/imp/libm.rs`), or float arithmetic on those. That the C math library
calls no Rust allocator is assumed.
