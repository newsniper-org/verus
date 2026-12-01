# 부동소수점 (fork, `fip+float`)

> 예제로 따라 하는 안내서: [따라 하기: 부동소수점](./tutorial-float.ko.md).

fork의 `fip+float` 브랜치가 `f16`, `f32`, `f64`에 더하는 것을 설명합니다. 아직 진행 중인 작업입니다. 지금까지 된
것은 명세 언어(동등 관계, 분류, 비교, 부호 반전), 상수 패턴, 실행 연산(exec 코드의 `+`, `<`, `as`, `abs` 등)의
명세, `f16`, bfloat16, 반올림 방식을 갖춘 이진 형식의 일반 모델입니다.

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

`by(bit_vector)` 안에서 float의 `x as real`은 거부됩니다. 고정된 Z3 4.16.0은 이를 `fp.to_real`로 받아 틀린 값을
증명합니다. symbolic `x`에 대해 `x == 0.5f32 ==> x as real == 2real`이 증명되었습니다([업스트림과 다른 점](./fork-changes.ko.md) 참고).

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
| `x.classify()` | `ieee_is_nan`, `ieee_is_infinite`, `ieee_is_zero`, `ieee_is_subnormal`에 따라 `Nan`, `Infinite`, `Zero`, `Subnormal`, `Normal`(`float_exec::f32_exec::classify_spec`, spec 코드에서도 씀). `core::num::FpCategory`의 `==`, `!=`, `clone`, `match`를 쓸 수 있음 |
| `&a + b`, `a + &b`, `-&a`, `a += &b` 등(core의 참조용 impl) | 값의 연산과 같음: `r.same_value((*a).ieee_add(b))` 등 |
| `a, b: &f32`의 `a < b`, `a == b` 등 | `r == (*a).ieee_lt(*b)` 등(정확히) |
| `recip` | `r.same_value(1.0.ieee_div(x))`(core는 `1.0 / x`로 계산) |
| `fract`(std) | `r.same_value(x.ieee_sub(x.ieee_trunc()))`: 정확. 정수면 `+0.0`, 무한대면 NaN |
| `next_up`, `next_down` | bit로 정확히(`f32_exec::next_up_bits`). `lemma_next_up`/`lemma_next_down`이 이것이 IEEE의 nextUp/nextDown임을 증명: NaN(과 +inf, 또는 -inf)은 그대로, 나머지는 `x`보다 큰 가장 작은 값(작은 가장 큰 값) |
| `to_le_bytes`, `to_be_bytes`, `to_ne_bytes`, `from_le_bytes` 등 | 정확히: bit는 byte를 256진법 자리로 읽은 수. 낮은 자리부터(`le`), 높은 자리부터(`be`), target의 순서(`ne`). byte에서 시작하는 왕복은 `float_exec::lemma_base256_unique`로 보임 |
| `f64::from(n)`, `n.into()`(`i8`, `u8`, `i16`, `u16`에서 f32·f64로, `i32`, `u32`에서 f64로, `f32`에서 f64로 가는 손실 없는 `From`) | `n as f64`와 같음: core가 `as`로 구현 |
| `f32::from(b)`(`bool`) | `1.0` 또는 `0.0`(양수) |
| `a % b`(와 `%=`) | `rem_ensures(a, b, r)`만: 받아들이되 공리는 아직 없음 |
| `mul_add`(std) | `mul_add_ensures(x, a, b, r)`. `f32_axioms::axiom_mul_add`와 `f64_axioms::axiom_mul_add`(직접 불러야 함, 아래 참고)가 모델의 `mul_add`라고 말함 |
| `exp`, `sin`, `powf`, `to_degrees` 등(정밀도가 정해지지 않음, 아래 참고) | 결과에 대해서는 아무것도 없음 |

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

float 타입은 `PartialEqSpecImpl`과 `PartialOrdSpecImpl`을 구현합니다(`obeys_eq_spec()`과
`obeys_partial_cmp_spec()`은 참, `eq_spec`은 `ieee_eq`, `partial_cmp_spec`은 `partial_cmp`처럼
`Less`/`Greater`/`Equal`/`None`). 그래서 std의 일반 명세도 IEEE 비교를 봅니다: 참조의 비교,
`Option<f32>`의 `==`, `<[f64]>::contains`, `Range::contains`. `eq_spec`은 spec `==`가 아닙니다. NaN은 자기
자신을 포함해 무엇과도 같지 않고, `0.0`과 `-0.0`은 같습니다. 그래서 float 타입은
`vstd::laws_eq::obeys_concrete_eq`를 만족하지 않고, `laws_eq`에 들어 있지 않습니다. `-V alloc-check`에서는
`f16`, `f32`, `f64`에 vstd의 `FbipPartialEq`/`FipPartialEq`/`FipStrictPartialEq`와 `PartialOrd` marker가
있어서(비교는 명령어 하나) 이 비교를 `#[verifier::fip]` 함수에서도 할 수 있습니다.

아직 명세가 없는 것:
- `%`가 계산하는 값: Rust의 `%`는 0 쪽으로 버린 몫의 나머지이고, IEEE의 나머지(SMT-LIB의 `fp.rem`)가
  아닙니다. 문서의 식 `x - (x / y).trunc() * y`는 core가 하지 않는 반올림을 합니다. 모델의 `rem`이 정확한
  나머지이고, 공리는 그것이 정확하다는 증명을 기다립니다. `sqrt`와 `mul_add`는 일반 모델로 명세합니다(아래 참고).
- f16의 `mul_add` 공리: LLVM에 f16 fma가 없으면 f32로 계산해 되돌리는데, fma에서는 이 이중 반올림이 결과를
  바꿀 수 있습니다.
- f16의 `From` impl(`From<i8>`, `From<u8>`, `From<bool>`, `f64: From<f16>`):
  `#[unstable_feature_bound(f16)]`가 붙어 있어 `assume_specification`이 아직 bound를 맞추지 못합니다.
- `f32::NAN` 등 연관 상수.
- spec과 proof 코드의 참조: 거기서는 비교의 오른쪽 피연산자가 참조이면(`b: &f32`의 `a < b`) 타입 검사를
  통과하지 않습니다. 정수 타입도 마찬가지입니다. 역참조하세요: `*a < *b`.
- `f128`.

### Rust가 정밀도를 정하지 않은 메서드

Rust는 float 메서드 몇 개를 "Unspecified precision" 아래에 문서화합니다. "The precision of this function is
non-deterministic. This means it varies by platform, Rust version, and can even differ within the
same execution from one invocation to the next." 곧 정밀도가 platform과 Rust 버전에 따라 다르고, 한 실행
안에서도 호출마다 다를 수 있습니다. Rust 1.100에서 그런 메서드는 다음과 같습니다.
- `f32`, `f64`: `powi`, `powf`, `exp`, `exp2`, `ln`, `log`, `log2`, `log10`, `cbrt`, `hypot`, `sin`,
  `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sin_cos`, `exp_m1`, `ln_1p`, `sinh`, `cosh`, `tanh`,
  `asinh`, `acosh`, `atanh`, `gamma`, `ln_gamma`, `erf`, `erfc`와 deprecated된 `abs_sub`(std),
  `to_degrees`, `to_radians`(core)
- `f16`: 위에서 `abs_sub`를 뺀 것. `powi`, `cbrt`, `to_degrees`, `to_radians`는 core에, 나머지는 std에
  있습니다.
- `f32`와 `f64`의 `gamma`, `ln_gamma`(`#![feature(float_gamma)]`)와 `erf`, `erfc`(`#![feature(float_erf)]`)는
  unstable입니다.

vstd는 exec 코드가 이 메서드를 부를 수 있게 하고, 결과에 대해서는 아무것도 말하지 않습니다.
- 호출마다 제 값을 돌려주고, 그 값은 인자의 함수가 아닙니다. 같은 `x`로 `x.exp()`를 두 번 불러도 같은 값이
  나온다는 보장이 없고, Verus도 같다고 증명할 수 없습니다. 그래서 결과와 같다고 할 spec 함수 `exp`가 없고,
  spec 코드에서는 이 메서드를 부를 수 없습니다.
- 범위, 특수값, NaN에 대한 사실도 없습니다. `x.sin() <= 1.0`, `0.0f64.exp() == 1.0`, 유한한 `x`의
  `x.sin()`이 NaN이 아니라는 것 모두 증명할 수 없습니다. 문서의 예제가 그런 값을 보여 주지만, 예제는 보장이
  아니고 정밀도는 정해지지 않았습니다.
- 가정하는 것: 불변식을 열지 않고, unwind하지 않으며, 할당도 해제도 하지 않습니다. 그래서
  `-V alloc-check` 아래에서도, `#[verifier::fip]` 함수 안에서도 부를 수 있습니다.

결과를 쓰려면 실행 중에 검사하세요. 검사한 분기는 검사한 것을 압니다.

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

앞으로 할 일: 값을 명세하려면 결과가 정해진 함수가 있어야 합니다. `libm` crate(musl의 libm을 Rust로 옮긴 것)는
이 함수들을 정해진 알고리즘으로, 보통의 Rust float 연산으로 계산합니다. 그래서 그 함수들은 위의 연산으로
명세하거나 검증까지 할 수 있습니다. std 메서드는 그럴 수 없습니다. 어떤 코드가 계산하는지가 정해져 있지 않기
때문입니다(target의 C 라이브러리, compiler-builtins, 또는 컴파일하면서 호출을 직접 계산하는 컴파일러).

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

`f16`(IEEE binary16: 지수 5 bit, 저장되는 가수 10 bit)에는 ieee 연산과 bit 정의, `f16_to_bits`(vstd:
`to_bits_spec`), 리터럴, 상수 패턴, `by(bit_vector)`, exec 명세가 있습니다. opt-in `assume_ieee_float` 모듈은
`f32`, `f64`만 다룹니다. Rust에서 불안정 기능이라, 쓰는 crate에 `#![feature(f16)]`이 있어야 합니다. exec 명세는
Rust의 `f16`이 믿을 만한 target(`target_has_reliable_f16`), 곧 연산마다 binary16으로 따로 반올림하는 target을
가정합니다. Verus가 이것을 검사합니다. rustc가 `cfg(target_has_reliable_f16)`와
`cfg(target_has_reliable_f16_math)`를 둘 다 켜지 않은 target에서는 `f16`을 쓰는 crate를 거부합니다([target
검사](#target-검사) 참고).

- `f16` 십진 리터럴(spec `spec_literal_decimal::<f16>(..)`, exec `1.1f16`)은 rustc처럼 십진 숫자에서 binary16으로
  한 번만 반올림합니다. `f32`나 `f64`를 거쳐 반올림하면 값이 달라질 수 있습니다.
- 유한한 `f16`은 크기가 65504 이하입니다. 그래서 `u16` 이상으로의 `as` 변환은 위쪽에서는 +inf에서만,
  `i32` 이상으로의 변환은 무한대에서만 포화합니다. (부호 없는 타입으로의 변환은, 다른 실수 타입과 마찬가지로
  -1 이하의 값을 모두 0으로 보냅니다.) 65520 이상은 무한대로 반올림됩니다.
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
`f16b`의 `!=`, `<`, `<=`, `>`, `>=`는 core의 trait이 제공하는 메서드라서(`f16b`의 impl은 `eq`와
`partial_cmp`만 정의함) 호출을 풀어 갈 impl이 없습니다. `-V alloc-check`에서는 vstd의 `f16b` marker impl
(`FipPartialEq`, `FipPartialOrd`)이 이들을 덮어서 `#[verifier::fip]` 함수에서도 쓸 수 있습니다
([할당 한계](./reference-allocates.ko.md)의 "연산자 trait" 참고).

## 일반 모델 (`vstd::float_model`)

`GenericFloat<EXPONENT, MANTISSA>`는 지수 `EXPONENT` bit, 저장되는 가수 `MANTISSA` bit인 IEEE 754 이진 형식의
값을 bit 패턴으로 나타냅니다(spec 전용). `MANTISSA`는 숨은 bit를 세지 않습니다. f16은 `GenericFloat<5, 10>`,
bfloat16은 `<8, 7>`, f32는 `<8, 23>`, f64는 `<11, 52>`입니다. `wf()`는 모델이 다루는 형식이고(2 <= E,
1 <= M, 1 + E + M <= 128, 그리고 IEEE 형식이 모두 그렇듯 M <= emax. f16, bfloat16, f32, f64에서는
`lemma_wf_format_ieee`가 증명함) bit가 맞게 들어간다는 뜻입니다.

- **형식:** `bias()`, `emin()`, `emax()`(IEEE의 뜻. Rust의 `MIN_EXP`/`MAX_EXP`는 하나 큼), `precision()`(M + 1,
  Rust의 `MANTISSA_DIGITS`), `overflow_threshold()`.
- **필드와 값:** `sign_bit()`, `biased_exponent()`, `mantissa_field()`, `from_fields(..)`, 그리고 유한값의 실수
  값 `value()` = `significand() * 2^quantum()`.
- **분류, 동등, 비교:** `is_nan`, `is_infinite`, `is_finite`, `is_zero`, `is_subnormal`, `is_normal`,
  `is_negative`, `is_positive`, `bits_eq`, `same_value`, `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt`,
  `ieee_ge`.
- **반올림:** `RoundingMode`(`NearestTiesToEven`, `NearestTiesToAway`, `TowardPositive`, `TowardNegative`,
  `TowardZero`), `round_real(r, rm)`(실수를 그 형식으로 반올림), `round_int(v, rm)`(실수를 정수로 반올림).
- **연산(모두 반올림 방식을 받음):** `add`, `sub`, `mul`, `div`, `mul_add`(한 번만 반올림), `sqrt`, `rem`(0 쪽
  몫의 나머지, Rust의 `%`: 정확), `round_to_integral`, `from_int`, 다른 형식으로의 `convert::<E2, M2>`.
  - 정확히 0인 결과의 부호와 특수한 경우(`0 * inf`, `inf - inf`, `x / 0` 등)는 `round_real`이 아니라 연산이
    정합니다.
  - NaN 결과는 조용한 NaN 하나이고, `same_value`로만 비교하세요.
  - `sqrt`는 실수 제곱근이 필요 없습니다. 정수 제곱근으로 반올림하고 제곱끼리 비교합니다(`round_sqrt`).

`Float<E, M>`이 타입에 형식을 줍니다. f16, f32, f64, `core::num::f16b`, `GenericFloat` 자신에 `x.model()`이
있습니다.

**증명된 것**(vstd, 신뢰 없음):
- `lemma_f16_model`, `lemma_f32_model`, `lemma_f64_model`: 모델의 분류, 동등, 비교(`<`, `<=`, `>`, `>=`),
  부호 반전이 builtin `ieee_*`와 같습니다. `lemma_f16b_model`: bfloat16은 NaN, 무한대, 유한, 부호 bit를 bit로
  주고, 분류와 동등과 비교는 넓힌 f32의 것과 같습니다.
- `lemma_compare_ieee`: 모든 bit 패턴 쌍의 비교를, 모두를 덮는 세 부류로 증명합니다.
  - NaN이 있으면 `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`가 모두 거짓입니다.
  - 둘 다 유한하면 `value()`의 `==`, `<`, `<=`, `>`, `>=`와 같습니다. 그래서 -0과 +0은 같고, 어느 쪽도
    다른 쪽보다 작지 않습니다.
  - 나머지(무한대가 있음)에서는 -inf가 다른 모든 값보다 작고 +inf가 크며, 무한대는 자기 자신과만 같습니다.
- `lemma_round_real_rne`, `lemma_round_real_nearest`: `NearestTiesToEven`의 `round_real`은 IEEE의 가장 가까운
  값 반올림입니다.
  - 실수 a > 0이 `overflow_threshold()`(최대 유한값 + 그 ulp의 절반)보다 작으면, 결과보다 a에 더 가까운 유한값은
    없습니다.
  - 값이 다른 유한값이 똑같이 가까우면 동점이고, 그때 결과의 유효숫자는 짝수입니다.
  - 그 경계부터는 결과가 +inf입니다.
- `lemma_round_representable`: 유한하고 0이 아닌 값은 어떤 방식으로 반올림해도 자기 자신입니다.
- `lemma_convert_widening`: 지수·가수 bit가 모두 같거나 많은 형식으로의 변환은 정확하고 반올림 방식과
  무관합니다(f16→f32, bfloat16→f32, f32→f64 등). `lemma_f16b_widen_is_convert`: core의 bfloat16→f32 넓힘이
  바로 그 변환입니다.
- `lemma_round_sqrt`: s >= 0, s * s == v인 모든 s에 대해 `round_sqrt(v, rm)`은 `round_real(s, rm)`, 곧 제곱근을
  한 번 반올림한 것입니다(모든 방식).
- `lemma_sqrt_ieee`: 모든 bit 패턴에서의 `sqrt`(아래).
- `lemma_round_int`(크기에 대해서는 `lemma_round_nonneg_to_int`): 방식마다 `round_int(v, rm)`이 주는 정수입니다.
  `TowardNegative`는 floor(v), `TowardPositive`는 ceil(v), `TowardZero`는 그 둘 중 0 쪽입니다. 가장 가까운 값
  방식은 v에서 다른 어떤 정수보다 멀지 않은 정수를 주고, 동점이면 0에서 먼 쪽(`NearestTiesToAway`)이나 짝수
  쪽(`NearestTiesToEven`)입니다.
- `lemma_round_to_integral_ieee`: 모든 bit 패턴에서의 `round_to_integral`을, 모두를 덮는 다섯 부류로
  증명합니다.
  - NaN은 NaN을, 0과 무한대는 자기 자신을 줍니다.
  - `quantum() >= 0`인 유한하고 0이 아닌 값(정수)은 자기 자신을 줍니다.
  - 그 밖의 유한값(크기가 2^M 미만)은 값이 `round_int(x.value(), rm)`인 유한값을 줍니다. M <= emax이므로
    그 정수는 표현할 수 있습니다.
  - 유한한 x의 결과는 x의 부호 bit를 지킵니다. 결과가 0이어도 그렇습니다(`ceil(-0.5)`는 -0).

### 모든 bit 패턴에서의 제곱근

`lemma_sqrt_ieee`는 한 형식의 bit 패턴을 모두 덮는 다섯 부류로 나누고, 부류마다 `sqrt`(가장 가까운 값, 같은
거리면 짝수 쪽)가 무엇을 주는지 증명합니다. f64에서 부류의 크기는 다음과 같고, 합하면 2^64입니다.

| 부류 | f64 bit 패턴 수 | `sqrt` |
|---|---|---|
| NaN | 2^53 - 2 | NaN |
| +0, -0 | 2 | 자기 자신 |
| +inf | 1 | +inf |
| 그 밖에 부호 bit가 켜진 것(-inf, 음의 유한값) | 2^63 - 2^52 | NaN |
| 양의 유한값 | 2^63 - 2^52 - 1 | 제곱근에 가장 가까운 양의 유한값(같은 거리면 짝수 쪽) |

이것이 IEEE 754의 squareRoot입니다. 마지막 부류는 그 원소 전부에 대한 정리 하나로 덮습니다.
- 결과는 제곱근의 `round_real`이고(`lemma_round_sqrt`), 그것이 가장 가까운 값입니다(`lemma_round_real_nearest`).
- 유한값의 제곱근은 2^emax보다 작아서 넘치지 않습니다.

### Rust가 `sqrt`를 계산하는 방법

Rust는 `f32::sqrt`, `f64::sqrt`를 "무한 정밀도 결과를 반올림한 것", 곧 IEEE 754의 `squareRoot`로 문서화합니다.
`f16::sqrt`는 core에 있습니다(unstable). 셋 다 `const fn`이 아니어서 제곱근은 compile 시점에 계산되지 않습니다.
Rust 1.100에서는 다음과 같습니다.

| 어디서 | 어떻게 | 모델의 `sqrt`와 같은가 |
|---|---|---|
| LLVM: x86_64(SSE2), aarch64, riscv 등 | `llvm.sqrt.f32`/`.f64`: hardware 명령(`sqrtss`, `sqrtsd`, `fsqrt`) | 같음 |
| LLVM, `f16` | `llvm.sqrt.f16`: 고유 명령이 있으면 그것, 없으면 f32로 계산해 되돌림 | 같음. 넓은 형식이 2p + 2 bit 이상이면 sqrt의 이중 반올림은 결과를 바꾸지 않음(24 >= 2 * 11 + 2) |
| Cranelift, GCC backend의 `f16` | core의 fallback `sqrtf32(x as f32) as f16`(Cranelift) 또는 GCC IR의 같은 계산 | 같음(같은 이유) |
| libm(compiler-builtins): hardware 제곱근이 없는 target | 정수 알고리즘(musl), 가장 가까운 값. libm 시험은 정확한 결과를 요구함 | 같음 |
| i586(x87, SSE2 없음) | x87 `fsqrt` | 다루지 않음(Rust가 x87을 IEEE 비준수로 적음. f64 결과가 두 번 반올림될 수 있음) |

`f128`은 Verus의 실수 타입이 아닙니다.

vstd는 실행 `f16::sqrt`, `f32::sqrt`, `f64::sqrt`를 `sqrt_ensures(x, r)`로 명세합니다. NaN 결과의 bit가 정해져
있지 않아서 함수가 아니라 관계로 둡니다. `f16_axioms::axiom_sqrt(x, r)`(와 f32, f64의 것)는 `r`이
`same_value`까지 `x`의 모델 `sqrt`라고 말합니다.

`mul_add`도 같은 방식입니다. f16, f32, f64 모두 `mul_add_ensures(x, a, b, r)`로 명세하고,
`f32_axioms::axiom_mul_add(x, a, b, r)`와 `f64_axioms::axiom_mul_add`가 `r`이 `same_value`까지 모델의
`mul_add`(가장 가까운 값으로 한 번 반올림, 같은 거리면 짝수 쪽)라고 말합니다. std는 `f32::mul_add`와
`f64::mul_add`를 이렇게 문서화합니다: "The result of this operation is guaranteed to be the rounded
infinite-precision result. It is specified by IEEE 754 as `fusedMultiplyAdd` and guaranteed not to
change." 이 공리는 실행 결과를 모델에 잇는 것이고, `by(bit_vector)`의 `fp.fma`(Verus가 쓰지 않음)에 잇지 않습니다.

모델의 `sqrt`를 정수 연산 Rust로 옮겨 core의 `sqrt`와 bit 단위로도 비교했습니다. 차이는 없었습니다.
- f16 65536개 전부(와 f32로 계산해 되돌린 f16, bfloat16의 제곱근)
- f32 2^32개 전부
- f64:
  - 제곱근이 정확한 입력 전부
  - 제곱근이 반올림 중점에서 2^-33 ulp 안에 있는 입력 전부(Hensel lifting으로 생성)
  - 모든 부호와 지수 × 가장자리·무작위 가수
  - 무작위 30억 개

**부를 때만 신뢰하는 것:** builtin ieee 연산과 실행 `sqrt`(가장 가까운 값, 같은 거리면 짝수 쪽)가 모델의 결과를
낸다는 공리입니다(NaN일 수 있으면 `same_value`까지).
- `f16_axioms::axiom_add`(와 `axiom_sub`, `axiom_mul`, `axiom_div`, `axiom_sqrt`, `axiom_mul_add`(f32, f64만), `axiom_round_to_integral`,
  `axiom_from_real`, `axiom_to_real`, `axiom_from_i32` 등 정수 타입별)
- `f32_axioms`, `f64_axioms`의 같은 공리
- `axiom_convert_f16_f32`/`_f16_f64`/`_f32_f64`

broadcast group에 들어 있지 않습니다. 시험은 경계 경우를 이 공리와 `by(bit_vector)` 양쪽으로 계산해 맞춰 봅니다:
`(-0) + (-0) = -0`, `1 - 1 = +0`, `0 * inf`는 NaN, `1 / -0 = -inf`, f16의 넘침 동점 `65504 + 16`(무한대로),
가장 작은 f16 서브노멀의 절반(`+0`으로).

### `half` crate를 모델로 말하면

vstd는 `half` crate(별도 crate)를 명세할 수 없습니다. 하지만 그 연산(half 2.7.1)의 뜻은 다음과 같고,
`assume_specification`에서 모델로 적을 수 있습니다.

| `half` | 뜻 |
|---|---|
| `f16::from_f32`, `from_f32_const`, `bf16::from_f32` | `<5, 10>` / `<8, 7>`로 `NearestTiesToEven` `convert`. NaN은 부호와 payload 상위 bit를 남기고 quiet bit를 켬 |
| `to_f32`, `to_f64`(두 타입 모두) | 넓어지는 변환: 정확 |
| `f16::from_f64` | target마다 다름. aarch64는 `convert` 한 번(짝수 쪽), x86(과 slice)은 `<8, 23>`로 `convert` 후 `<5, 10>`로, 소프트웨어(와 loongarch)는 `<11, 20>`로 `TowardZero` `convert` 후 `<5, 10>`로. 셋 다 가장 가까운 두 값 중 하나지만 서로 다를 수 있음 |
| `bf16::from_f64` | `<11, 20>`로 `TowardZero` `convert` 후 `<8, 7>`로 |
| `+ - * /` | 모델의 연산(`NearestTiesToEven`)과 `same_value`까지 같음(f32로 계산해 되돌리는데, 여기서는 정확함) |
| `sqrt`(`num-traits` feature의 `num_traits::Float`에만 있음) | `from_f32(to_f32().sqrt())`: 모델의 `NearestTiesToEven` `sqrt`와 같음(f16은 24 >= 2 * 11 + 2, bfloat16은 24 >= 2 * 8 + 2. 각각 65536개 전부 비교함) |
| `hypot`(`num-traits`) | 넓힌 값의 `f32::hypot`을 되돌려 반올림. std의 `f32::hypot`은 platform의 `hypotf`이고, Rust가 정밀도를 정하지 않음 |
| `%` | `rem`, 정확 |
| `==`, `partial_cmp`, `total_cmp`, 분류, `-`, `copysign`, `max`, `min`, `clamp`, `signum` | bit 연산, 정확하고 결정적(Rust 자체의 `max`/`min`과 다름) |
| `mul_add` | f32에서 한 번 반올림한 결과를 f16으로 바꾼 것. 모델의 `mul_add`가 아님 |
| aarch64 fp16의 `Sum`, `Product` | 둘 다 +0에서 접기 시작함(half 2.7.1의 버그). `Product`는 유한한 인수면 0, 무한대나 NaN 인수가 있으면 NaN. 빈 `Sum`(이나 -0만의 합)은 다른 target에서는 -0인데 여기서는 +0 |

`core::num::f16b::from_bits(h.to_bits())`는 `half::bf16`을 core의 bfloat16으로 손실 없이 바꿉니다.

## target 검사

명세는 연산마다 따로 반올림하는 IEEE 754 산술의 명세입니다. Rust는 대부분의 target에서 이를 지키지만 모든
target에서 지키지는 않습니다. 검증하는 crate에 float 타입(`f16`, `f32`, `f64`)이 있으면(Verus 코드 어디든,
명세에만 있어도) Verus가 rustc의 target, 켜진 target feature, cfg 집합을 읽고 crate마다 한 번 알립니다.

| target | Verus |
|---|---|
| SSE2가 없고 soft-float도 아닌 x86, x86-64(i586 target들, 또는 `-C target-feature=-sse2`): x87 FPU가 float을 계산 | 오류. Rust platform support 문서: "Floating-point support on i586 targets is non-compliant: the x87 registers and instructions used for these targets do not provide IEEE-754-compliant behavior, in particular when it comes to rounding and NaN payload bits." SSE2를 켜면(`-C target-feature=+sse2`, 또는 `-C target-cpu=pentium4` 이후) 오류가 없습니다 |
| rustc가 `cfg(target_has_reliable_f16)`와 `cfg(target_has_reliable_f16_math)`를 둘 다 켜지 않은 target의 `f16`(rustc 1.100에서: GNU toolchain의 x86-64 Windows(`gnullvm` 제외). LLVM이 22보다 오래되면 Arm64EC, C-SKY, PowerPC, SPARC, WebAssembly도) | `f16`을 쓰는 crate는 오류 |
| PowerPC SPE(e500), m68k, 단정밀도 FPU가 있는 Xtensa(ESP32, ESP32-S3), FPU가 있는 C-SKY, Hexagon, AMD GPU(모두 tier 3) | 경고: 이들의 floating point는 확인하지 않았습니다 |
| r6 이전 MIPS: quiet bit가 뒤집힌 legacy NaN 인코딩 | 없음: 명세는 연산이 만드는 NaN의 bit를 약속하지 않습니다 |
| i686과 SSE2가 있는 다른 x86 target: C ABI가 float을 x87 register로 반환해서 "NaN payload bits can be lost"(Rust platform support. "Functions with the default Rust ABI are not affected") | 없음. `extern "C"` 함수가 반환하는 NaN의 bit를 정하는 명세는 여기서 성립하지 않을 수 있습니다 |

soft-float target(compiler-builtins)과 나머지 target은 IEEE 754 산술을 계산합니다. vstd 자신은 검사하지 않아서
어느 target으로도 빌드할 수 있습니다. float 연산을 실행하는 crate에는 그 자신에 float 타입이 있으므로 검사를
받습니다. bfloat16(`f16b`)은 검사하지 않습니다. 산술이 없고, `f32`로의 넓힘은 모든 target에서 정확합니다.

`-V float-target-test=<facts>`(Verus 시험용)는 지어낸 target에 대해서도 crate를 검사합니다. target은 쉼표로
구분한 사실로 줍니다: `arch:<target_arch>`, `abi:<target_abi>`, `rustc-abi:<abi>`, `cpu:<cpu>`,
`feature:<target feature>`(여러 개 가능), `reliable:f16`, `name:<name>`. 예를 들어
`-V float-target-test=arch:x86,feature:x87`은 i586 target입니다. 실제 target도 그대로 검사합니다.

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
부호 bit를 뒤집습니다. Rust가 IEEE를 따르지 않는다고 적은 target은 다루지 않습니다. i586의 x87은 거부하고, MIPS의
NaN 인코딩과 i686의 C ABI는 문서로만 적습니다([target 검사](#target-검사) 참고).

일반 모델(`vstd/float_model.rs`)은 증명되어 있습니다. 신뢰하는 부분은 둘입니다.
- 폭별 공리: 증명이 부르는 곳에서만 성립합니다(위 참고).
- 실행 `f16::sqrt`, `f32::sqrt`, `f64::sqrt`(와 `mul_add`)의 명세: 모든 호출에 적용됩니다. 해석되지 않은
  `sqrt_ensures(x, r)`(`mul_add_ensures(x, a, b, r)`)를 주고, 메서드가 불변식을 열지 않고, unwind하지 않으며,
  할당도 해제도 하지 않는다고 가정합니다.

Rust가 정밀도를 정하지 않은 메서드의 명세(`vstd/float_exec.rs`의 끝)는 결과에 대해 아무것도 말하지 않습니다.
- 각 메서드가 불변식을 열지 않고, unwind하지 않으며, 할당도 해제도 하지 않는다고 가정합니다.
- 앞의 둘은 Rust 코드가 보여 줍니다. 각 메서드는 `#[rustc_nounwind]` intrinsic이거나, `extern "C"`로 선언한
  C 함수(std의 `sys/cmath.rs`, core의 `num/imp/libm.rs`)이거나, 그것들 위의 float 연산입니다.
- C 수학 라이브러리가 Rust allocator를 부르지 않는다는 것은 가정입니다.
