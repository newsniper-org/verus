# 부동소수점 (fork, `fip+float`)

> 예제로 따라 하는 안내서: [따라 하기: 부동소수점](./tutorial-float.ko.md).

fork의 `fip+float` 브랜치가 `f16`, `f32`, `f64`에 더하는 것을 설명합니다. 아직 진행 중인 작업입니다. 지금까지 된
것은 명세 언어(동등 관계, 분류, 비교, 부호 반전), 상수 패턴, 실행 연산(exec 코드의 `+`, `<`, `as`, `abs` 등)의
명세입니다. 다음 단계는 어떤 형식의 실수든 다루는 일반 모델입니다.

## 값

명세에서 실수는 IEEE bit 패턴입니다. 그래서 실수에 대한 spec `==`는 bit 패턴의 동등입니다. `-0.0 != 0.0`이고,
부호나 payload가 다른 두 NaN은 서로 다릅니다. `f32_to_bits(x)`(vstd: `x.to_bits_spec()`)가 그 패턴입니다.

## 세 가지 동등

| | 뜻 | `-0.0`과 `0.0` | NaN과 NaN |
|---|---|---|---|
| `a == b`, `a.bits_eq(b)` | 같은 bit 패턴 | 다름 | 같은 패턴일 때만 같음 |
| `a.ieee_eq(b)` | IEEE `==`, Rust의 실수 `==`와 같음 | 같음 | 언제나 다름 |
| `a.same_value(b)` | 같은 bit 패턴이거나, 둘 다 NaN | 다름 | 언제나 같음 |

`bits_eq`와 `same_value`는 `vstd::float::FloatBitsProperties`에 있습니다. Rust에서 연산이 만든 NaN의 부호와
payload는 정해지지 않습니다(RFC 3514). 그래서 산술 연산의 결과는 `same_value`까지만 명세할 수 있고, 이 때문에
`same_value`를 둡니다.

## 분류와 비교

다음이 이제 기본 인코딩에서 bit 패턴으로 정의됩니다.
- `ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal`, `ieee_is_normal`, `ieee_is_negative`,
  `ieee_is_positive`
- `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`
- 실수의 spec 연산자 `<`, `<=`, `>`, `>=`(뜻은 `ieee_lt` 등)

전에는 `assert(..) by(bit_vector)` 안에서만 뜻이 있었습니다. 그래서 이제 다음이 `by(bit_vector)` 없이 검증됩니다.

```rust
proof fn zeros(x: f64)
    requires x == -0.0f64,
{
    assert(x.ieee_eq(0.0f64) && x.ieee_is_zero() && x.ieee_is_negative());
    assert(!x.ieee_lt(0.0f64));
}
```

`ieee_is_negative`와 `ieee_is_positive`는 SMT-LIB의 `fp.isNegative`와 `fp.isPositive`입니다. NaN에서는 거짓이고,
`-0.0`(각각 `+0.0`)에서는 참입니다. vstd의 `is_sign_negative_spec`은 부호 bit 그대로여서(부호 bit가 켜진 NaN에서
참) 이것들과 다릅니다.

정의는 `by(bit_vector)`에서 쓰는 SMT-LIB의 부동소수점 술어와 같은 식입니다. 시험 `float_ieee_defs.rs`가 두
인코딩에서 모두 이를 확인하고, 일부러 틀린 정의는 두 인코딩에서 모두 실패합니다.

`ieee_neg`(spec `-x`)도 정의됩니다. IEEE 754의 `negate`처럼 부호 bit를 뒤집고, NaN에서도 그렇습니다.
`by(bit_vector)`도 같은 방식으로 인코딩합니다. upstream은 거기서 SMT-LIB의 `fp.neg`를 씁니다. SMT-LIB에는 NaN이
하나뿐이라, 모든 NaN `x`에서 `-x`가 알 수 없는 bit 패턴 하나가 됩니다. 실수를 돌려주는 다른 연산(`ieee_add`,
`ieee_floor` 등)은 `by(bit_vector)` 밖에서 여전히 해석되지 않습니다. `by(bit_vector)`에서는 NaN 결과가 모두 알 수
없는 bit 패턴 하나가 되므로, bit에 대한 어떤 정의도 그것과 맞을 수 없기 때문입니다. 이 연산들의 결과는 그 형식의
bit 패턴이고, spec 변환의 결과는 대상 타입의 값입니다.

vstd의 보조정리 `lemma_f32_ieee_classification`, `lemma_f32_ieee_eq`, `lemma_f32_bits_eq`,
`lemma_f32_same_value_equivalence`(와 `f64` 판)가 `FloatBitsProperties`의 bit 수준 술어를 이것들과 잇습니다.

## `by(bit_vector)` 안의 `to_bits`

`f32_to_bits`와 `f64_to_bits`를 `assert(..) by(bit_vector)` 안에서 쓸 수 있습니다(upstream은 거기서 거부합니다).
그래서 실수의 성질을 두 모드에서 모두 bit로 말할 수 있습니다.

```rust
assert(f32_to_bits(-0.0f32) == 0x8000_0000u32) by(bit_vector);
```

## 상수 패턴

`match`(와 `matches!`, `let .. else`)가 `f32`, `f64` 상수 패턴을 받습니다. 리터럴, `const`, 연관 const 모두
됩니다.
- 패턴은 Rust에서처럼 IEEE `==`로 맞춰집니다. `0.0`은 `-0.0`과 맞고, NaN과 맞는 패턴은 없습니다(rustc는 NaN 패턴을
  거부합니다).
- upstream은 이 패턴들을 거부합니다(#3194, #3195). 패턴을 spec `==`로 비교했는데, 그것이 컴파일된 프로그램이 하는
  일과 달랐기 때문입니다.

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

실수의 범위 패턴은 여전히 거부합니다.

## 실행 연산

vstd의 `float_exec`(기본 broadcast group에 들어 있음)가 exec 코드의 연산을 spec 연산으로 명세합니다.

| exec | 명세 |
|---|---|
| `a + b`, `a - b`, `a * b`, `a / b`(와 `+=` 등) | `r.same_value(a.ieee_add(b))` 등 |
| `a == b`, `!=`, `<`, `<=`, `>`, `>=` | `r == a.ieee_eq(b)` 등(정확히) |
| `a.partial_cmp(&b)` | `ieee_lt`/`ieee_gt`/`ieee_eq`에 따라 `Less`/`Greater`/`Equal`, 어느 쪽이든 NaN이면 `None` |
| `-x` | `r == -x`, 곧 `x.ieee_neg()`(정확히) |
| `n as f32`(정수 `n`) | `r == n as f32`(정확히: 가장 가까운 값, 같은 거리면 짝수 쪽) |
| `x as f64`, `x as f32`(실수 `x`) | `r.same_value(x as f64)` 등 |
| `x as i32`(실수 `x`) | NaN이면 0, `x <= -2^31`이면 `i32::MIN`, `x >= 2^31`이면 `i32::MAX`, 그 밖에는 `x as i32`(0 쪽으로 버림). 다른 정수 타입도 같고, `usize`/`isize`는 `usize::BITS`에 따라 나눔 |
| `to_bits`, `from_bits`, `is_nan`, `is_infinite`, `is_finite`, `is_normal`, `is_subnormal`, `is_sign_negative`, `is_sign_positive`, `abs`, `copysign`, `total_cmp` | bit로 정확히(`is_sign_negative`는 부호 bit이고 `ieee_is_negative`가 아님) |
| `max`, `min` | 한쪽이 NaN이면 다른 쪽, 둘 다 NaN이면 NaN, 그 밖에는 `ieee_lt`로 큰(작은) 쪽. `0.0`과 `-0.0`이면 어느 쪽이든 |
| `clamp` | 경계가 NaN이 아니고 `min <= max`여야 함(아니면 panic). NaN이면 NaN, 그 밖에는 `ieee_eq`까지 잘라낸 값(0이면 부호는 어느 쪽이든) |
| `signum` | 부호 bit에 따라 `1.0` 또는 `-1.0`, NaN이면 NaN |
| `floor`, `ceil`, `round`, `round_ties_even`, `trunc`(std) | `r.same_value(x.ieee_floor())` 등 |

결과를 Rust가 정해 주는 것은 `same_value`까지입니다. NaN 결과의 부호와 payload는 Rust가 정하지 않고(RFC 3514),
같은 연산을 두 번 돌려도 NaN의 bit가 다를 수 있습니다. IEEE 결과가 NaN이 아니면 `same_value`에서 정확한 값이
나오고, NaN이 아니라는 것은 `by(bit_vector)`로 보일 수 있습니다.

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

그래서 이제 exec 코드의 `if x == 0.0 { .. }`도 `match x { 0.0 => .. }`만큼 증명합니다.

아직 명세가 없는 것:
- `%`: Rust의 `%`는 0 쪽으로 버린 몫의 나머지이고, IEEE의 나머지(SMT-LIB의 `fp.rem`)가 아닙니다. 그래서 이을
  spec 연산이 없고, 거부됩니다.
- `sqrt`, `mul_add`: 대응하는 spec 연산이 아직 없습니다.
- Rust가 정밀도를 정하지 않은 메서드(`powf`, `exp`, `sin`, `to_degrees` 등).
- `f32::NAN` 등 연관 상수.
- 피연산자가 타입이 다른 참조인 연산자: `&f32 + f32`, `f32 * &f32`, `x += &y`(증명할 수 없는 전제 조건으로
  거부됨)와 `&&f32`의 비교. 먼저 역참조하세요: `*a + b`, `*a < *b`.
- `f128`.

### 정확한 IEEE 결과 가정하기(opt-in)

`vstd::contrib::assume_ieee_float`(upstream PR #2232의 모듈, 같은 파일)는 산술이 `ieee_add` 등과 NaN의 bit까지
정확히 같다고 더 가정합니다.

```rust
broadcast use vstd::contrib::assume_ieee_float::assume_ieee_float;
```

이 모듈을 켜면 `+ - * /`가 만드는 NaN은 피연산자나 그 순서, 연산과 상관없이 모두 같은 bit 패턴 하나가 됩니다.
Rust는 이것을 보장하지 않습니다. `a + b`를 두 번 돌리면 다른 NaN이 나올 수 있고, x86_64와 AArch64는 NaN
피연산자의 payload를 그대로 넘깁니다. 그래서 산술에서 NaN이 생기지 않거나 그 bit가 상관없을 때만 쓰세요. `float_exec`와 함께 쓰면 연산자에도 적용됩니다. upstream은 `a + b`를 `add_ensures`로 낮추므로
(#3068), 모듈의 `add_spec` 공리만으로는 연산자에 닿지 않습니다.

## `f16`

`f16`(IEEE binary16: 지수 5 bit, 저장되는 가수 10 bit)에도 위의 것이 모두 있습니다. ieee 연산과 bit 정의,
`f16_to_bits`(vstd: `to_bits_spec`), 리터럴, 상수 패턴, `by(bit_vector)`, exec 명세입니다. Rust에서 불안정
기능이라, 쓰는 crate에 `#![feature(f16)]`이 있어야 합니다.

- `f16` 십진 리터럴(spec `spec_literal_decimal::<f16>(..)`, exec `1.1f16`)은 rustc처럼 십진 숫자에서 binary16으로
  한 번만 반올림합니다. `f32`나 `f64`를 거쳐 반올림하면 값이 달라질 수 있습니다.
- 유한한 `f16`은 크기가 65504 이하라서, `u16` 이상이나 `i32` 이상으로의 `as` 변환은 무한대에서만 포화합니다.
  65520 이상은 무한대로 반올림됩니다.
- `f16`의 반올림 메서드(`floor`, `ceil`, `round`, `round_ties_even`, `trunc`)는 `core`에 있어서 명세에 `std`가
  필요 없습니다.

## bfloat16 (`core::num::f16b`)

Rust 1.100에서 bfloat16(부호 1 bit, 지수 8 bit, 저장되는 가수 7 bit)은 `u16`을 감싼 라이브러리 구조체
`core::num::f16b`입니다(불안정 기능 `f16b`). 산술은 없습니다. vstd(`std_specs::bfloat`)가 모두 명세합니다.

| exec | 명세 |
|---|---|
| `f16b::from_bits(b)`, `x.to_bits()` | `f16b_from_bits(b)`, `f16b_to_bits(x)`(spec 코드에서도 씀). 모든 `u16`이 bfloat16 값 |
| `f32::from(x)`, `x.into()` | `f16b_to_f32(x)`: bfloat16의 bit를 왼쪽으로 16 밀어 만든 f32(core가 계산하는 대로, 정확히) |
| `==`, `!=`, `<`, `<=`, `>`, `>=`, `partial_cmp` | 넓힌 값의 IEEE 비교. NaN은 무엇과도 같지 않고, `0.0 == -0.0` |
| `clone`, `default` | 복사, `+0.0` |

`f16b`에도 `FloatBitsProperties`(`to_bits_spec`, `is_nan_spec`, `bits_eq`, `same_value` 등)가 있고, 넓힌
f32와 잇는 보조정리(`lemma_f16b_widen_classification`, `lemma_f16b_widen_eq`)가 있습니다. `f16b`는 Verus의
실수 타입이 아닙니다. `ieee_*` 연산이 없고 `by(bit_vector)`에도 쓸 수 없습니다(먼저 f32로 바꾸세요).
`#[verifier::fip]` 코드에서 `f16b`의 `!=`, `<`, `<=`, `>`, `>=`는 trait이 제공하는 메서드라서 거부됩니다.
`==`와 `partial_cmp`를 쓰세요.

## 신뢰하는 것

기본 인코딩의 정의는 신뢰 기반의 일부입니다(`vir/src/prelude.rs`, `ieee_float_definitions`).
- 정의는 `bit_vector` 번역도 쓰는 형식 표(지수 bit, 유효숫자 bit) 하나에서 만듭니다.
- 위의 시험이 `by(bit_vector)`와 맞는지 확인합니다.

실행 연산의 명세(`vstd/float_exec.rs`)는 공리입니다. Rust가 문서로 정한 것을 적습니다.
- IEEE 754 산술(가장 가까운 값, 같은 거리면 짝수 쪽)
- bit가 정해지지 않은 NaN 결과(RFC 3514)
- Reference의 `as` 변환 규칙
- 각 메서드 문서의 내용

문서의 말을 넘어서는 가정이 하나 있습니다. 단항 `-`가 NaN의 부호 bit도 뒤집는다는 것입니다. Rust는 `-`를 NaN의
bit를 "부호 bit를 바꿀 수 있는 것 말고는" 그대로 두는 연산으로 적습니다. IEEE 754의 `negate`와 LLVM의 `fneg`는
부호 bit를 뒤집습니다. Rust가 IEEE를 따르지 않는다고 적은 target(i586의 x87, MIPS의 NaN 인코딩)은 다루지
않습니다.
