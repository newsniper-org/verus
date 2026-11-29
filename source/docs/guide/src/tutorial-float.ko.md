# 따라 하기: 부동소수점 — 세 가지 동등, 분류, 비교, `bit_vector`, 상수 패턴, exec 코드 (fork, `fip+float`)

> **fork 확장.** 이 문서는 이 fork의 `fip+float` 브랜치가 `f32`·`f64`에 더한 것을 직접 따라 하며 익히는
> 안내서입니다. 규칙을 모두 적은 문서는 [부동소수점](./reference-float.ko.md)입니다. 영어판은
> [여기](./tutorial-float.md)에 있습니다.

## 시작하기 전에

이 문서의 코드는 저장소의 두 파일에 그대로 있습니다. 둘 다 시험(`rust_verify_test`의 `examples`)에서
검증되므로, 문서의 코드가 실제와 어긋나지 않습니다.

- `examples/guide/float_tutorial.rs`: 모두 검증되는 예
- `examples/guide/float_tutorial_errors.rs`: 일부러 실패하는 예(오류가 어떻게 보이는지 보는 용도)

빌드한 저장소(`fip+float` 브랜치)에서 다음처럼 돌립니다.

```
cd source
source ../tools/activate
./target-verus/release/verus ../examples/guide/float_tutorial.rs --crate-type lib
#   verification results:: 22 verified, 0 errors
./target-verus/release/verus ../examples/guide/float_tutorial_errors.rs --crate-type lib
#   verification results:: 0 verified, 4 errors
```

따라 할 때는 파일을 하나 복사해 두고, 각 단계의 "해 보기"대로 고쳐 가며 돌려 보세요.

**기억할 한 가지:** 명세에서 실수는 IEEE **bit 패턴**입니다. 그래서 실수에 대한 spec `==`는 bit 패턴이 같은지를
봅니다. Rust의 `==`(IEEE `==`)와는 다릅니다. 이 둘의 차이가 이 안내서의 대부분입니다.

## 1단계: 값은 bit 패턴이다

```rust
proof fn t_bits() {
    // spec `==` on floats compares bit patterns
    assert(f32_to_bits(0.0f32) == 0u32);
    assert(f32_to_bits(-0.0f32) == 0x8000_0000u32);
    assert(0.0f32 != -0.0f32);
    assert(f64_to_bits(1.0f64) == 0x3ff0_0000_0000_0000u64);
}
```

- `f32_to_bits`와 `f64_to_bits`가 bit 패턴을 돌려줍니다. vstd의 `x.to_bits_spec()`도 같습니다.
- `0.0`과 `-0.0`은 부호 bit만 다르므로 spec `==`로는 다릅니다.

**해 보기:** `assert(0.0f32 == -0.0f32);`를 넣어 보세요. 실패합니다.

## 2단계: 세 가지 동등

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

| | 뜻 | `-0.0`과 `0.0` | NaN과 NaN |
|---|---|---|---|
| `a == b`, `a.bits_eq(b)` | 같은 bit 패턴 | 다름 | 같은 패턴일 때만 같음 |
| `a.ieee_eq(b)` | IEEE `==` (Rust의 `==`) | 같음 | 언제나 다름 |
| `a.same_value(b)` | 같은 bit 패턴이거나, 둘 다 NaN | 다름 | 언제나 같음 |

- `bits_eq`와 `same_value`는 `vstd::float::FloatBitsProperties`에 있습니다(`use vstd::float::*;`).
- Rust에서 연산이 만든 NaN의 부호와 payload는 정해지지 않습니다(RFC 3514). 그래서 실수 연산의 결과는
  `same_value`까지만 약속할 수 있습니다. `same_value`는 이 때문에 있습니다.

vstd의 보조정리가 셋 사이를 잇습니다.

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

- `lemma_f64_ieee_eq`: `ieee_eq`는 NaN이 아닌 값에서 `same_value`와 같고, 다른 점은 `-0.0`과 `0.0`이 같다는
  것 하나뿐입니다.
- `lemma_f64_ieee_classification`: vstd의 bit 수준 술어(`is_nan_spec` 등)는 `ieee_is_nan` 등과 같습니다.

## 3단계: 분류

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

- `ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal`, `ieee_is_normal`, `ieee_is_negative`,
  `ieee_is_positive`가 있습니다.
- 모두 `by(bit_vector)` 없이 바로 증명됩니다. upstream에서는 `by(bit_vector)` 안에서만 뜻이 있습니다.
- `spec_literal_decimal::<f64>("5e-324")`처럼 문자열로 쓴 리터럴은 가장 가까운 실수로 반올림됩니다.

### 함정: `ieee_is_negative`는 부호 bit가 아니다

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

- `ieee_is_negative`는 SMT-LIB의 `fp.isNegative`입니다. NaN에서는 언제나 거짓이고, `-0.0`에서는 참입니다.
- 부호 bit 그대로가 필요하면 vstd의 `is_sign_negative_spec`을 씁니다.

## 4단계: 비교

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

- 실수의 spec 연산자 `<`, `<=`, `>`, `>=`는 `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`입니다.
- NaN이 끼면 비교는 모두 거짓입니다. 그래서 `a < b`에서 `a`와 `b`가 NaN이 아니라는 것이 나옵니다.

**해 보기:** `t_compare`의 `requires`를 지워 보세요. postcondition이 실패합니다. 예를 들어 `a`가 NaN이면
`a <= b`가 거짓이기 때문입니다.

## 5단계: bit로 증명하기 — `by(bit_vector)`

```rust
proof fn t_bit_vector(x: f32) {
    // the magnitude bits are zero exactly for the two zeros
    assert((f32_to_bits(x) & 0x7fff_ffffu32 == 0u32) == x.ieee_is_zero()) by (bit_vector);
    // NaN: all exponent bits set, and a nonzero fraction
    assert(x.ieee_is_nan() == (f32_to_bits(x) & 0x7f80_0000u32 == 0x7f80_0000u32 && f32_to_bits(x)
        & 0x007f_ffffu32 != 0u32)) by (bit_vector);
}
```

- `f32_to_bits`를 `by(bit_vector)` 안에서 쓸 수 있습니다(upstream은 여기서 거부합니다).
- `&` 같은 bit 연산이 들어간 사실은 `by(bit_vector)`가 잘 증명합니다.
- `by(bit_vector)` 안에서는 실수가 SMT-LIB의 부동소수점으로 다뤄집니다. 기본 인코딩의 정의는 그것과 같은 식이고,
  시험(`float_ieee_defs.rs`)이 두 쪽이 맞는지 확인합니다.

## 6단계: `match`로 실수 상수 다루기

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

- 실수 상수 패턴은 Rust에서처럼 IEEE `==`로 맞춰집니다. 그래서 `-0.0`도 `0.0` 갈래로 갑니다.
- NaN은 어떤 상수 패턴과도 맞지 않습니다(rustc는 NaN 패턴을 거부합니다).

`const`, 연관 const, 음수 리터럴도 됩니다.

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

- 범위 패턴(`0.0..=1.0`)은 아직 지원하지 않습니다(오류).
- upstream은 실수 상수 패턴을 모두 거부합니다(#3194, #3195).

## 7단계: exec 코드

exec 코드의 연산은 spec 연산으로 명세되어 있습니다(vstd의 `float_exec`, 기본으로 켜져 있음).

```rust
fn add(a: f32, b: f32) -> (r: f32)
    ensures
        r.same_value(a.ieee_add(b)),
{
    a + b
}

fn less(a: f64, b: f64) -> (r: bool)
    ensures
        r == a.ieee_lt(b),  // exactly; false if either is a NaN
{
    a < b
}

fn negate(x: f32) -> (r: f32)
    ensures
        r == -x,  // the sign bit flipped, also of a NaN
{
    -x
}

fn add_small(x: f32, y: f32) -> (z: f32)
    requires
        1.0f32 <= x <= 2.0f32,
        4.0f32 <= y <= 8.0f32,
    ensures
        5.0f32 <= z <= 10.0f32,
{
    let z = x + y;
    // `x + y` is not a NaN here, so `z` is exactly `x.ieee_add(y)`
    assert(5.0f32 <= x.ieee_add(y) <= 10.0f32) by (bit_vector)
        requires
            1.0f32 <= x <= 2.0f32,
            4.0f32 <= y <= 8.0f32,
    ;
    z
}
```

- `+`, `-`, `*`, `/`(그리고 `+=` 등)의 결과는 IEEE 결과와 `same_value`까지 같습니다. 결과가 NaN이 아니면
  정확히 같고, NaN이면 부호와 payload는 Rust가 정하지 않습니다.
- `==`, `<` 등과 `partial_cmp`는 IEEE 비교와 정확히 같고, `-x`는 `ieee_neg`(부호 bit를 뒤집음, NaN도)와
  정확히 같습니다.
- IEEE 결과가 NaN이 아니면 `same_value`에서 정확한 값이 나옵니다. NaN이 아니라는 것은 `by(bit_vector)`로
  보입니다.

`as` 변환:

```rust
fn to_byte(x: f32) -> (r: u8)
    ensures
        x.ieee_is_nan() ==> r == 0,
        x >= 256.0f32 ==> r == 255,
        x <= -1.0f32 ==> r == 0,
{
    x as u8
}

fn from_int(n: i32) -> (r: f64)
    ensures
        r == n as f64,  // exactly (an i32 fits in an f64)
{
    n as f64
}

fn sign_bit(x: f32) -> (r: bool)
    ensures
        r == x.is_sign_negative_spec(),  // the sign bit, also of a NaN
{
    x.is_sign_negative()
}
```

- 정수는 가장 가까운 실수(같은 거리면 짝수 쪽)로 정확히 바뀝니다.
- 실수는 0 쪽으로 버린 정수가 됩니다. NaN은 0이고, 범위를 벗어난 값(무한대 포함)은 최솟값이나 최댓값이 됩니다.
- `f32`↔`f64`는 `same_value`까지 정확합니다(NaN은 어떤 NaN으로 남음).
- bit만 보거나 바꾸는 메서드는 정확합니다: `to_bits`, `from_bits`, `is_nan`, `is_sign_negative`, `abs`,
  `copysign` 등.

## 8단계: 일부러 실패해 보기

`examples/guide/float_tutorial_errors.rs`의 예입니다. 각 `// FAILS` 줄이 실패합니다.

**`match` 결과를 spec `==`로 적기.** `-0.0`은 `0.0` 갈래로 가지만, `-0.0 != 0.0`(bit 동등)입니다.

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

`ensures r == x.ieee_eq(0.0f64)`로 고치면 검증됩니다(6단계).

**부호 bit와 `ieee_is_negative` 헷갈리기.**

```rust
proof fn e_sign(x: f32)
    requires
        x.is_sign_negative_spec(),
{
    assert(x.ieee_is_negative());  // FAILS: false when `x` is a NaN with the sign bit set
}
```

**`ieee_eq`에서 `same_value` 끌어내기.** 두 0이 반례입니다.

```rust
proof fn e_same_value(a: f32, b: f32)
    requires
        a.ieee_eq(b),
{
    assert(a.same_value(b));  // FAILS: `-0.0` and `0.0` are ieee_eq, but not the same value
}
```

**NaN 결과가 매번 같다고 기대하기.** 같은 연산을 두 번 돌려도 bit가 다른 두 NaN이 나올 수 있습니다(Rust,
RFC 3514). 그래서 `x == y`(bit 동등)는 따라 나오지 않습니다. `x.same_value(y)`로 쓰거나, 결과가 NaN이 아닐
때는 검증됩니다.

```rust
fn twice(a: f32, b: f32) {
    let x = a + b;
    let y = a + b;
    // if `a + b` is a NaN, the two runs may give NaNs with different bits
    assert(x == y);  // FAILS
}
```

## 부록: 한눈에 보기

| 하고 싶은 것 | 쓸 것 |
|---|---|
| 같은 bit 패턴 | `a == b` 또는 `a.bits_eq(b)` |
| Rust의 `==` | `a.ieee_eq(b)` |
| NaN 표현을 무시한 같음 | `a.same_value(b)` |
| NaN인가 | `a.ieee_is_nan()` 또는 `a.is_nan_spec()` |
| 음수인가(NaN 제외) | `a.ieee_is_negative()` |
| 부호 bit | `a.is_sign_negative_spec()` |
| 크기 비교 | `a < b` (= `a.ieee_lt(b)`) |
| bit 연산이 든 사실 | `assert(..) by(bit_vector)`와 `f32_to_bits` |
| 실수 상수로 분기 | `match x { 0.0 => .., _ => .. }` (IEEE `==`) |
| exec `a + b`의 결과 | `r.same_value(a.ieee_add(b))`(NaN이 아니면 정확히 같음) |
| exec `a < b`의 결과 | `r == a.ieee_lt(b)` |

더 자세한 규칙과 신뢰 범위는 [부동소수점](./reference-float.ko.md)에 있습니다.
