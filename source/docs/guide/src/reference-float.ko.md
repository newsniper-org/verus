# 부동소수점 (fork, `fip+float`)

> 예제로 따라 하는 안내서: [따라 하기: 부동소수점](./tutorial-float.ko.md).

fork의 `fip+float` 브랜치가 `f32`과 `f64`에 더하는 것을 설명합니다. 아직 진행 중인 작업입니다. 지금까지 된
것은 명세 언어(동등 관계, 분류, 비교)와 상수 패턴입니다. 실행 연산(exec 코드에서 실수의 `+`, `*`, `==` 등)은
아직 이것들과 이어지지 않았습니다(다음 단계).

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
인코딩에서 모두 이를 확인하고, 일부러 틀린 정의는 두 인코딩에서 모두 실패합니다. 실수를 돌려주는 연산
(`ieee_add`, `ieee_neg` 등)은 `by(bit_vector)` 밖에서 여전히 해석되지 않습니다. `by(bit_vector)`에서는 NaN 결과가
모두 알 수 없는 bit 패턴 하나가 되므로, bit에 대한 어떤 정의도 그것과 맞을 수 없기 때문입니다.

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

실수의 범위 패턴은 여전히 거부합니다. exec 연산이 정의와 이어지기 전까지는, exec 코드의 `if x == 0.0 { .. }`가
`match x { 0.0 => .. }`보다 덜 증명합니다. 실수의 exec `==`는 아직 명세가 없기 때문입니다.

## 신뢰하는 것

기본 인코딩의 정의는 신뢰 기반의 일부입니다(`vir/src/prelude.rs`, `ieee_float_definitions`).
- 정의는 `bit_vector` 번역도 쓰는 형식 표(지수 bit, 유효숫자 bit) 하나에서 만듭니다.
- 위의 시험이 `by(bit_vector)`와 맞는지 확인합니다.
