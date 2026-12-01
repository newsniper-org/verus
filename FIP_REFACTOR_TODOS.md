# FIP/FBIP: 남은 작업과 한계

이 fork의 FIP/FBIP는 FP² 논문(ICFP 2023)의 fully in-place 함수 분류를 Verus의 exec 코드에 옮긴
것이다. `allocates n`과 `deallocates n` 절은 한 호출이 할당기를 부르는 횟수의 상한이며
`-V alloc-check`에서 SMT로 증명된다(FP²의 `fbip(n)`). `#[verifier::fip]`는 정상 반환 경로에서
해제가 없기를 요구한다. 호출은 VIR에서, 컴파일러가 넣는 drop은 MIR에서 검사한다.
`#[verifier::fip(strict)]`는 여기에 더해 `become`(rustc `explicit_tail_calls`)으로만 재귀하게 해서
스택 사용량을 상수로 묶고, `-V alloc-check-strict`는 상한이 있는 함수에 `no_unwind`까지 요구한다.
제네릭 코드는 연산자 마커 trait(`FipPartialEq`, `FipOrd`, `FipStrictOrd` 등,
`source/vstd/alloc_check.rs`)과 bound 명세 `T: Tr with { .. }`로 쓴다. 스택을 키우는 재귀(꼬리 호출,
TRMC)는 `-V fip-lint`(`=fix`)와 fork verus-analyzer의 quick fix가 고친다. 할당기 자신의 코드는
런타임으로 보고 세지 않으며, 할당기 호출 하나를 1로 센다. `fip-refactor` 브랜치는 `fip`(a092e3ee5)
위에 Z3 5.4.2를 고정하는 커밋 두 개(47eacc11a, 5e2df71d1)를 얹은 것이다. 5.4.2가 아직 릴리즈되지
않아서 `source/tools/get-z3.sh`는 Z3의 nightly 빌드를 받는다. 아래 측정은 fip a092e3ee5 +
Z3 4.16.0에서 했고(첫 건전성 항목은 d743fd451까지에서 고침) Z3 5.4.2로 다시 돌리지는 않았다. 항목마다 무엇이 문제인지, 왜 중요한지, 어디에
있는지, 다음에 할 일을 적었다. 다른 일에 막힌 항목에는 무엇에 막혔는지도 적었다. 각 절 안에서는
중요한 것부터 적었다. 경로는 저장소 루트를 기준으로 하며, 문서 이름만 적은 것(`fip-fbip.md`,
`reference-allocates.md`, `fork-changes.md`)은 `source/docs/guide/src/` 아래에 있다.

## 건전성(soundness)

- **(고침, fip `dc4f6aa99`, `3de46f2d5`, `d743fd451`) `Structural`을 우회하는 경로들과 type alias의 ghost 코드.**
  이미 전달한 fip pin에 있던 구멍이다. 아래 방법들로 `ensures false`가 기본 옵션과 `--no-cheating`에서 검증되었고,
  `eq`가 할당하게 만들면 `allocates 0`과 `#[verifier::fip]`도 우회되었다.
  - 손으로 쓴 `PartialEq`를 `S<NotEq>`, `&S<NotEq>`, `Box<S<NotEq>>`, projection(`<u8 as Tr>::A`) 중 하나에
    두고, 그 옆에 `unsafe impl Structural for S<NotEq>`를 둔다(필드는 `PhantomData<NotEq>`). 처음에는 derive 여부를
    `S<!>`에서만 확인했고, `dc4f6aa99`는 손으로 쓴 impl을 정규화하지 않은 머리로 나열했다.
  - `trait Tr: Structural {}`의 `dyn Tr`에 손으로 쓴 `impl PartialEq for dyn Tr`를 둔다.
  - `#![feature(specialization)]`에서 derive된 impl의 부모 `default impl`이 `ne`를 준다.
  - `--no-cheating`의 derive 모양 `PartialEqSpecImpl` 면제가 `Rhs = &S`도 받아들였다.
  - type alias 안의 배열 길이에 둔 `proof` 블록이 mode 검사를 받지 않아, 검증과 컴파일에서 타입이 달라졌다.
  - 지금 규칙
    - impl 자신의 타입에서 `Self: PartialEq<Self>`가 성립하고, rustc가 고르는 impl이 built-in derive여야 한다.
      where 절의 `T: Structural`은 `T: PartialEq`로 본다. 그러면 coherence가 나머지 impl을 막는다.
      bound 없는 `unsafe impl<T> Structural for S<T>`는 거부된다.
    - `Structural`은 dyn-incompatible이고(연관 상수), specialization을 켠 crate에서는 구현할 수 없다.
    - derive 모양 `PartialEqSpecImpl` 면제는 `Rhs = Self`만이다.
    - 필드 검사는 필드 타입 안 어디서든 `Box`/`Rc`/`Arc`를 벗긴다(`Option<Box<Node>>` 허용).
    - `verus!` 안의 type alias도 Verus 항목이라 그 안의 익명 상수가 mode 검사를 받는다.
    - 코드: `source/rust_verify/src/rust_to_vir_impl.rs`(`translate_impl`, `derived_structural_eq_spec`),
      `source/builtin/src/lib.rs`, `source/builtin_macros/src/syntax.rs`. 시험: `traits.rs`, `structural.rs`의
      `structural_*`, `modes.rs`의 `type_alias_anon_const_*`.
    - 수정은 따로 네 차례 공격해 보았다. 마지막 회차에서는 `Structural` 쪽 구멍이 나오지 않았다.
  - 남은 한계(건전성 문제 아님): upstream에서 온 `S<!>` 얕은 검사 때문에, const generic 타입의 `Structural`
    impl은 rustc ICE를 내고, `!`가 만족하지 않는 bound(`T: Tr`)를 가진 타입은 잘못 거부된다. 위 규칙이 같은 것을
    impl 자신의 타입에서 확인하므로, 이 검사는 빼도 된다.
  - 남은 일: upstream 이슈 초안(u8)에 새 경로들을 반영한다(maintainer가 게시 여부 결정).
- **Verus가 원래 만드는 `call_ensures` FnDef 공리가 impl 타입 매개변수를 `typ_bounds` 가드 없이
  양화한다 (재측정 필요).** 2026-11-05 alloc-check 건전성 검토 기록에는, 겹치는 blanket impl을 쓰면
  플래그 없이 `false`가 증명된다고 되어 있다. fork는 할당 공리(`call_allocations` 계열)에만 가드를
  넣었고 원래 공리는 그대로 두었다(코드 주석: "the requires/ensures FnDef axioms are as upstream has
  them").
  - 왜: 사실이라면 alloc-check와 상관없는 일반 구멍이다. 7d5fce777 등 trait 모델 수정 뒤에 다시
    잰 기록이 없고 재현 파일도 남아 있지 않다.
  - 어디: `add_fndef_axioms_to_function`(`source/vir/src/ast_simplify.rs`), 가드를 씌우는 곳
    (`source/vir/src/ast_to_sst_func.rs`, `mentions_call_allocates`인 공리에만). 할당 공리의 가드는
    `source/vir/src/alloc_check.rs`(`guard_forall_body`).
  - 다음: 재현을 다시 만들어 fip-refactor에서 잰다. 아직 살아 있으면 할당 공리와 같은 가드를 넣는다.
  - 막힘: upstream에 보고할지는 사용자가 결정해야 한다.

- **이름 붙인 수명으로 "broadcast lemma에는 higher-ranked bound를 둘 수 없다" 규칙을 피해 가는 것이
  건전한지, 하류에 답하지 않았다.** VIR이 `for<'a>`를 버리기 때문에 7d5fce777이 이 규칙을 오류로
  만들었다. 하류 프로젝트는 `F: Fn(&T) -> bool`을 `<'a, T: 'a, F: Fn(&'a T) -> bool>`로 바꿔서
  통과시켰고(정의와 broadcast는 그대로), 이것이 규칙의 취지에 어긋나는지 물었다. 이름 붙인 형태가
  오류 없이 통과하는 것은 a092e3ee5에서 확인했다.
  - 왜: 수명을 지운 모델에서 두 형태가 같은 공리가 된다면, 이 규칙이 막으려던 구멍이 다시 열린다.
  - 어디: `source/rust_verify/src/rust_to_vir_func.rs`(오류 메시지), `fork-changes.md` "Trait impls
    that Verus cannot model".
  - 다음: 수명을 지운 뒤 그 lemma가 어떤 인스턴스에 대해 증명된 것인지 분석한다. 건전하면
    문서화하고, 아니면 모델이 지우는 이름 붙은 수명에도 규칙을 적용한다. 결론을 하류에 알린다.

- **다른 crate의 매크로가 검증 실행과 컴파일 실행을 다르게 만들 수 있다 (문서화된 신뢰 경계).**
  `-V alloc-check`에서는 지금 이런 것을 막는다. alloc-check 없이 검증할 때는 upstream처럼 cfg 분기를
  믿으므로, `--no-cheating`에서도 `#[cfg(verus_keep_ghost_body)]` 함수와 `#[cfg(not(..))]` 함수를 나란히
  두면 `ensures`가 실행과 어긋날 수 있다. alloc-check에서는 crate 자신의 소스가 `verus_keep_ghost_body`, `cfg_accessible`,
  `macro_metavar_expr_concat`과 예약 접두어 이름(`VERUS_`, `_VERUS_`, ...)을 쓸 수 없다. 컴파일
  실행이 읽은 파일은 검증 실행이 읽은 파일(sha256)에 포함되어야 하고, cfg 집합과
  `#[verifier::fip]`의 위치가 같아야 하며, MIR의 drop은 교차 검사한다(66c6c2b2f). 하지만 다른
  crate의 `macro_rules!`나 proc macro가 넣는 토큰은 검사하지 않는다. proc macro는 이름을 쓰지 않고도
  `expand_expr`로 두 실행을 구별할 수 있다. 호출은 검증된 프로그램에서만 세므로, 컴파일된
  프로그램에만 있는 호출은 보이지 않는다. 두 실행의 exec 타입 비교도 span을 기준으로 하므로 proc
  macro가 직접 만든 토큰은 비교되지 않는다. 하류 프로젝트가 잰 예로,
  `#[cfg(not(verus_keep_ghost_body))] mem::forget(Box::new(x));`를 넣는 `macro_rules!`가 있으면
  `allocates 0 deallocates 0`이 통과한다.
  - 왜: 증명된 상한이 실제로 컴파일된 프로그램과 맞지 않을 수 있다.
  - 어디: `reference-allocates.md` "Checking bounds: `-V alloc-check`"와 "Trust and limitations"의
    신뢰 목록 마지막 항목, `source/rust_verify/src/fip_mir.rs`, `source/rust_verify/src/exec_types.rs`.
  - 다음: 컴파일된 MIR의 호출을 VIR의 호출과 대조하는 검사를 다시 검토한다(전에는 비현실적이라고
    판단했다). 그러지 않을 거면 신뢰 경계로 두고, 위의 측정 예를 문서에 넣는다.

- **vstd prelude의 exec trait 메서드가, vstd 없이 하는 일반 빌드에서는 다른 메서드로 해석될 수
  있다 (상태 불명, 범위 밖이라고 선언했다).** 어떤 하류 프로젝트는 같은 exec 코드를 Verus(`use
  vstd::prelude::*`)로도, vstd 없는 일반 빌드로도 컴파일한다. 배열의 `a.set(0, 1)`이 Verus에서는
  vstd의 `ArrayAdditionalExecFns::set`으로, 일반 빌드에서는 그 crate 자신의 slice `set`으로
  해석되었고, 증명된 `ensures r == 20`이 실행 중에 panic했다.
  - 왜: fork의 두 실행 검사는 두 실행 모두 vstd를 쓰므로 이런 차이를 볼 수 없다. 이런 구조를 가진
    하류 프로젝트가 더 있다.
  - 어디: 아직 문서가 없다(`reference-allocates.md` "Trust and limitations"에 들어가야 한다).
  - 다음: 신뢰·한계 문서에 적는다. vstd prelude가 가져오는 exec trait 메서드를 부르는 곳을 알려
    주는 lint를 검토한다.

- **`.vir`에 `--no-cheating` 여부가 기록되지 않아서, 의존 crate의 신뢰 코드는 그대로 믿어진다.**
  `--no-cheating`은 지금 검증하는 crate에만 적용된다. 그 옵션 없이 검증된 의존 crate의
  `trusted_call` 블록과 `external_body` 함수는 그대로 믿어지고, 가져오는 쪽에서 이를 요구할 방법이
  없다.
  - 왜: `--no-cheating`으로 검증한 crate의 보장이 의존 crate 때문에 조용히 약해진다.
  - 어디: `reference-allocates.md` "Trust and limitations"(`trusted_call` 항목)와 "Libraries and
    other crates".
  - 다음: `.vir`에 `--no-cheating` 여부를 기록하고, 의존 crate가 `--no-cheating`으로 검증되었기를
    요구하는 옵션을 더한다.
  - 막힘: Verus의 crate 단위 신뢰 모델을 바꾸는 일이라 설계 결정이 먼저다.

- **`--no-cheating`이 사용자 `encapsulates alloc(a, d)`를 받아들여서, 이것으로 할당을 숨길 수 있다
  (측정함).** `encapsulates alloc(a, d)` 함수의 본문은 런타임으로 보므로 할당·해제·스택을 검사하지
  않는다. `fn hidden() -> u8 encapsulates alloc(0, 0) { let b = Box::new(1u8); *b }`와 그것을 부르는
  `allocates 0 deallocates 0` 함수가 `-V alloc-check --no-cheating`에서 검증된다. 같은 이유로
  할당기의 `Allocator`/`Clone`/`Drop` impl도 검사하지 않는다. 사용자 `grow`/`grow_zeroed`/`shrink`는
  `external_body`(신뢰)일 때만 받는다.
  - 왜: calls-only 모델이 의도한 경계이고 신뢰 목록에도 적혀 있다. 그러나 사용자가 쓴
    `encapsulates`는 `external_body`와 같은 힘을 가지는데, `--no-cheating`은 `external_body`와 달리
    이것을 막지 않는다.
  - 어디: `source/rust_verify/src/rust_to_vir_func.rs`(`encapsulates_alloc`), `reference-allocates.md`
    "Custom allocators", "Allocators of their own API: `encapsulates alloc(a, d)`", "Trust and
    limitations".
  - 다음: `--no-cheating`에서 사용자 `encapsulates`를 거부할지(또는 보고할지) 정한다. 그대로 둔다면
    `--no-cheating`이 막지 않는다는 것을 문서에 적는다.

- **불변식에 넣어 둔 tracked `FreedBlock`을 나중에 `reclaim`해도 건전한지 확인하지 않았다.**
  사용자 할당기의 블록 권한(`hand_out`/`reclaim`) 설계에서 아직 열려 있는 질문이다.
  - 왜: `reclaim`은 std `Allocator` 계약(받은 블록은 이 할당기가 내준 살아 있는 블록이다)을 믿는다.
    reclaim을 늦추었을 때 이 전제가 깨질 수 있는지는 따져 보지 않았다.
  - 어디: `source/vstd/alloc_check.rs`(`hand_out`, `reclaim`), `source/vir/src/alloc_check.rs`,
    `reference-allocates.md` "Custom allocators".
  - 다음: `FreedBlock`을 불변식 안에 보관했다가 다른 경로에서 reclaim하는 예를 만들어, 거짓을
    끌어낼 수 있는지 시험한다.

- **unwind 경로는 검사하지 않는다.** `allocates`, `deallocates`, fip의 보장은 모두 정상 반환
  경로에 대한 것이다. unwind 중의 할당과 해제(panic payload `Box`, cleanup drop)는 세지 않는다. 이
  때문에 검사되는 함수 안의 `catch_unwind`는 거부한다. 결과가 `dyn Any + Send`를 담고 있어서 명세할
  수도 없다.
  - 왜: "fip 함수는 해제하지 않는다"를 panic까지 포함하는 주장으로 읽으면 틀린다.
  - 어디: `fip-fbip.md` "What is not covered", `reference-allocates.md` "What a bound means"와 "Trust
    and limitations", 시험 `alloc_check_catch_unwind_unspecifiable`
    (`source/rust_verify_test/tests/allocates.rs`).
  - 다음: 문서화된 한계로 둔다. unwind 경로까지 덮으려면 할당하는 코드도 `no_unwind`일 수 있어야
    한다.
  - 막힘: 아래 "`-V alloc-check-strict`는 할당하는 함수를 받아들이지 못한다".

- **신뢰 기반 가운데 감사하거나 기계적인 검사로 바꿀 후보가 있다.** 지금 믿고 있는 것은 다음과
  같다.
  - vstd의 std 명세에 적힌 상한과 `deallocates_when` 조건.
  - 원시 타입에 대한 vstd의 마커 impl(`FipAdd`, `FipOrd`, ...)과 `#[verifier::alloc_check_skip_drops]`
    표시.
  - std/core/alloc/vstd/verus_builtin이 사용자 코드에 trait bound로만 닿고 유한한 스택을 쓴다는
    것.
  - rustc의 `become`. 고정한 툴체인에서는 incomplete feature이고, 근거는 `fip_strict_tail_calls_*`
    시험이 10^8 깊이 재귀를 `opt-level=0`과 `3`에서 돌린 것뿐이다.
  - core의 C 헬퍼(`memcpy` 등)가 할당기를 부르지 않는다는 것.
  - 시그니처가 평범한 core 함수는 받은 포인터를 통해 코드를 부르지 않는다는 것. core 1.100 소스를
    손으로 확인했고, `core_plain_fn` 기본 규칙의 근거다.
  - std의 trusted drop과 불투명 타입.
  - 왜: 이 중 하나라도 틀리면 상한이 틀린다. 특히 core 기본 규칙과 `become`은 툴체인이 바뀌면
    달라질 수 있다.
  - 어디: `reference-allocates.md` "Trust and limitations"와 "Specifications of functions of
    `core`", `fip-fbip.md` "What is not covered".
  - 다음: rustc를 올릴 때마다 "기타" 절의 체크리스트를 따른다. 마커 impl과 skip-drops 표시는 vstd
    안에서 검증하는 쪽을 검토한다.

- **컴파일러가 할당기 호출을 새로 넣지 않는다는 보장이 없다.** 상한은 추상 기계에서의 할당기 호출
  수다. LLVM과 `GlobalAlloc` 문서는 할당을 없애거나 합치는 것은 허용하지만, 새로 넣는 것을 금지하는
  문서는 없다. 근거는 `alloc_check_runtime` 시험(할당을 세는 `#[global_allocator]`로 여러
  opt-level에서 실행)뿐이다. 상한은 바이트 수나 최대 메모리 사용량에 대해서는 아무것도 말하지 않는다.
  - 어디: `reference-allocates.md` "What a bound means",
    `source/rust_verify_test/tests/alloc_check_runtime.rs`.
  - 다음: 툴체인을 올릴 때마다 `alloc_check_runtime`을 돌린다. LTO, `codegen-units`, `panic=abort`
    조합을 더하는 것을 검토한다.

## 아직 구현되지 않은 것

- **`-V alloc-check-strict`는 할당하는 함수를 받아들이지 못한다 (막힘).** strict 모드는 상한이 있는
  모든 함수(그리고 상한이나 fip이 있는 클로저)에 `no_unwind`를 요구한다. 그런데 할당하는 std
  함수(`Box::new`, `Vec::push`, ...)에 대한 vstd 명세는, 용량 overflow로 unwind할 수 있어서
  `no_unwind`가 아니다.
  ```rust
  fn h() -> Box<u64> no_unwind allocates 1 { Box::new(1) }
  // -V alloc-check-strict: cannot show this call will not unwind, in function marked `no_unwind`
  ```
  strict 모드는 `no_unwind when c`를 일부러 받지 않는다. 받으면 `no_unwind when false`로 strict
  검사가 아무 의미 없이 통과하기 때문이다(`no_unwind when true`는 받는다). 대안은 `requires c` +
  `no_unwind`다(오류의 help도 이렇게 권한다). 이 거부는 작업 항목이 아니라 설계상 한계다.
  - 왜: unwind하지 않는 strict FIP는 할당하지 않는 코드에서만 가능하다. 하류 프로젝트의 slice 복사
    헬퍼도 fip(strict)이지만 `no_unwind`는 아니다. 위 건전성 절의 unwind 경로 문제도 이것에 막혀
    있다.
  - 어디: `source/vstd/std_specs/smart_ptrs.rs`(`Box::<T>::new`), `source/vstd/std_specs/vec.rs`,
    `reference-allocates.md` "`-V alloc-check-strict`".
  - 다음: 두 가지 중에서 고른다. (a) 용량 overflow가 없다는 `requires` 아래에서 `no_unwind`라고
    명세한다(OOM은 `handle_alloc_error`가 abort한다는 것을 근거로). (b) `panic=abort` 빌드를
    모델링한다.
  - 막힘: OOM 처리(upstream의 OOM 논의 포함)에 대한 설계 결정.

- **`Box`처럼 해제하는 값을 move로 캡처한 클로저는 drop 수가 정의되어 있지 않다.** 클로저의
  `drop_deallocations`를 by-move 캡처들의 합으로 정의하는 일(phase-3 sum fact)을 미뤄 두었고, drop
  glue가 없는 경우(0)만 들어가 있다. 이 때문에 생기는 증상은 다음과 같다.
  ```rust
  fn g(o: Option<u8>, b: Box<u8>) -> (r: Option<u8>) deallocates 1 {
      let c = move |x: u8| -> (y: u8) { let k = &b; x };
      o.map(c)        // postcondition not satisfied (어떤 상한으로도)
  }
  fn f(b: Box<u64>) -> (r: u64) allocates 0 deallocates 100 {
      let c = move || -> (y: u64) allocates 0 deallocates 1 { let bb = b; *bb };
      c()             // FnOnce 클로저를 직접 부름: deallocates 100으로도 실패
  }
  ```
  캡처를 읽기만 하는 `move` 클로저(`b: Box<u8>`에 대한 `move || { let x = *b; x }`)는
  `deallocates 2`로 VIR을 통과하더라도, MIR 교차 검사가 `{closure@..}`의 drop을 "Verus cannot count
  this drop"으로 거부한다. fip 함수는 이런 클로저를 std 함수에 값으로 넘길 수 없다. std가 그 클로저를
  drop할 수도 있고, FnOnce shim으로 부른 뒤 환경을 drop할 수도 있기 때문이다. `T: Clone`만 있는
  값을 캡처한 경우도 마찬가지다.
  - 왜: `Option::map` 같은 고차 std 함수와 FnOnce 클로저는 함수형 코드의 기본 도구다. 지금은 해제
    상한 함수와 fip 함수에서 참조로만 캡처해야 한다.
  - 어디: `source/vir/src/resolution_inference.rs`(`no_drop_closures`),
    `source/rust_verify/src/fip_mir.rs`, 시험 `deallocates_closure_drops_counted`,
    `deallocates_drop_move_closure`(`source/rust_verify_test/tests/alloc_check_deallocates.rs`),
    `reference-allocates.md` "Deallocation bounds"와 "Trust and limitations"(Known limitations).
  - 다음: 클로저의 `drop_deallocations`를 by-move 캡처들의 `drop_deallocations` 합으로 정의한다.
    이렇게 하려면 클로저를 만든 함수가 스코프 끝에서 캡처된 값을 세는 방식부터 바꿔야 한다(이것이
    미룬 이유다). 그다음 MIR의 클로저 drop을 이 값과 맞춘다. FnOnce kind 클로저를 직접 부를 때 생기는
    이중 계수도 이때 함께 없앤다("정밀도" 절).

- **소유 반복자 `for x in v`(`Vec`)는 해제를 셀 수 없고, 오류도 원인을 알려 주지 않는다.**
  `vec::IntoIter`를 drop하면 버퍼가 해제되는데 이 drop을 세지 않는다. fip 함수에서는 MIR 검사가
  "a value of type `std::vec::IntoIter<u64>` is dropped here"라고 분명히 거부한다. 하지만 `deallocates`
  상한 함수에서는 `deallocates 1000`으로도 증명되지 않고 "postcondition not satisfied"만 나온다.
  ```rust
  pub fn f(v: Vec<u64>) -> (r: u64) allocates 0 deallocates 1 {
      let mut s: u64 = 0;
      for x in v invariant allocated() == 0, deallocated() == 0 { s = x; }
      s               // deallocates 1 실패
  }
  ```
  - 어디: `source/vstd/std_specs/vec.rs`(`IntoIter`), 시험 `deallocates_for_loops_fail`(`owning`,
    `alloc_check_deallocates.rs`), `reference-allocates.md` "Deallocation bounds"(`Iterator::next`
    항목).
  - 다음: `IntoIter`와 다른 소유 반복자의 `drop_deallocations`를 정의한다(남은 원소의 drop + 버퍼
    1). 그 전에라도 이 경우에는 원인을 알려 주는 오류를 낸다.

- **반복자 어댑터(`rev`, `map`, `filter`, `zip`, ...)를 도는 루프에는 해제 사실이 없다.**
  `for x in v.iter().rev()`에서 `invariant allocated() == 0`은 성립하지만, `deallocated() == 0`은
  루프에 들어가기 전과 본문 끝에서 실패한다.
  - 어디: `source/vstd/std_specs/iter.rs`.
  - 다음: 할당 쪽에서 한 것처럼, 어댑터의 `iter_next_deallocations`를 안쪽 반복자(와 클로저)의 값으로
    정의한다.

- **`next`가 해제하는 사용자 `impl Iterator`, 사용자 `external_trait_specification`의 상한.**
  `-V alloc-check`에서 사용자 `impl Iterator`는 `deallocates iter_next_deallocations(&*self)`에 대해
  검사된다. 그래서 `next`가 무언가를 해제하면 사용자가 `iter_next_deallocations`를 axiom으로 적어야
  하는데, `--no-cheating`은 axiom을 금지한다. 외부 trait 메서드에 상한을 두는 것은 vstd만 할 수
  있다(`iter_next_cost` 같은 구현별 항으로). 사용자가 `external_trait_specification`에 적은 상한은,
  그 trait의 impl과 기본 메서드가 검사되지 않으므로 거부한다.
  - 왜: 자기 컬렉션에 소유 반복자를 만들어 `for`로 도는 코드를 `--no-cheating`으로 검증할 수 없다.
  - 어디: `source/vir/src/alloc_check.rs`(외부 trait 상한 거부), `reference-allocates.md`
    "Callbacks, closures and traits"와 "Deallocation bounds".
  - 다음: impl의 `next`에 적힌 `deallocates` 절로부터 그 impl의 `iter_next_deallocations`를
    정의하는, 검증된 방법을 만든다.

- **사용자 코드를 부르는 std 함수 중 일부에는 `deallocates` 명세가 없다: 해싱하는
  `HashMap`/`HashSet` 연산, `to_string`, `format!`, `Formatter::write_fmt`, `Vec::from_fn`.** 이
  명세들은 사용자 코드(`Hash`, `Eq`, `Display`, 클로저)를 부르는데, vstd가 그 코드의 해제를 나타낼
  방법이 없어서 해제 상한을 적지 못했다. 그래서 `deallocates` 상한 함수와 fip 함수에서 부를 수 없다.
  `contains_key`처럼 키를 읽기만 하는 연산도 마찬가지다.
  ```rust
  #[verifier::fip]
  fn g(x: u8) -> String allocates 10 { x.to_string() }
  // this call may deallocate memory ... is not `#[verifier::fip]` and has no `deallocates_when` condition
  ```
  - 어디: `source/vstd/std_specs/hash.rs`(해싱 연산 명세 11개, `HashMap::clone`은 아래 항목),
    `source/vstd/std_specs/fmt.rs`, `source/vstd/string.rs`, `source/vstd/std_specs/rust_1_100.rs`
    (`Vec::from_fn`), `reference-allocates.md` "Deallocation bounds".
  - 다음: 할당 쪽의 `hash_ops_cost`처럼 콜백의 해제를 나타내는 구현별 항을 둔다. 키와
    `RandomState`가 해제하지 않는 경우(`hash_alloc_free`와 같은 조건)를 먼저 0으로 준다.

- **할당 쪽에서도 상수 상한이 증명되지 않거나 명세가 없는 std 함수가 있다: `format!`/`to_string`,
  `HashMap::clone`, `String` 용량, `collect`, 그 밖의 반복자 어댑터, `println!`, 사용자
  `fmt::Write` sink, `Formatter::pad`/`debug_struct`.** `format!`/`to_string`은 불투명한
  `format_growth`/`sink_growth` 항 때문에 상수 상한이 증명되지 않는다. `format!("{}", x)`는
  `allocates 1`에서 실패하고, `format!("{0}{0}", x)`는 `allocates 100`에서도 실패한다. 해싱 비용
  `hash_ops_cost`는 키와 `RandomState`가 `hash_alloc_free`일 때만 0이다. `println!`/`io::_print`는
  libtest의 출력 캡처가 `Vec`을 늘리므로 일부러 명세하지 않았다.
  - 왜: 진단이나 로그를 출력하는 코드는 상한 함수로 옮길 수 없다.
  - 어디: `source/vstd/std_specs/fmt.rs`, `source/vstd/std_specs/hash.rs`, `source/vstd/string.rs`,
    `source/vir/src/alloc_check.rs`(`fmt_template_counts`).
  - 다음: `fmt::Arguments` 템플릿 해독(`fmt_template_counts`)이 반복되는 자리표시자와 `Display`
    구현의 할당을 어디까지 다루는지 확인한다. 유한한 상한이 가능한 모양(정수나 `&str` 인자)부터
    상수 상한을 준다.

- **`BTreeMap`/`BTreeSet`, `HashMap::clone`, `ManuallyDrop::clone`, `cmp::min_by_key`/`max_by_key`에
  `allocates` 명세가 없다.** `source/vstd/std_specs/btree.rs`의 `assume_specification` 33개 가운데
  `allocates` 절이 있는 것이 하나도 없다. 그래서 `BTreeMap::new`나 `len`조차 상한 함수에서 부를 수
  없다("`..btree::map::impl&%18::new` has no `allocates` specification").
  - 왜: 이 함수들은 문서의 "상한 없는 명세" 목록에도 없어서, 사용자가 미리 알 수 없다.
  - 어디: `source/vstd/std_specs/btree.rs`, `source/vstd/std_specs/hash.rs`(`HashMap`의 `Clone`),
    `source/vstd/std_specs/manually_drop.rs`, `source/vstd/std_specs/cmp.rs`.
  - 다음: 할당하지 않는 연산(`new`, `len`, `get`, `contains_key`, `iter`, ...)에 먼저 `allocates 0
    deallocates 0`을 준다. 삽입과 `clone`은 노드 수가 트리 높이에 비례하므로, 길이에 기반한 신뢰
    상한을 둘지 정한다. 문서의 목록에도 넣는다.

- **`dyn` 값, 불투명 `impl Trait` 값, projection 타입(`Cow` 등)은 drop할 수 없다.** `Box<dyn Tr>`를
  move하는 것은 되지만(d61f6cb6b), 실제로 drop하는 곳(스코프 끝, `drop(b)`, `*r = b`, 필드,
  `Vec::clear`, `external_body` 함수에 넘김)에서는 거부되거나 상한이 증명되지 않는다. 상한이 있는
  클로저는 `dyn` 값을 다룰 수 없다. `--no-lifetime`/`--no-erasure-check`에서는 모든 `dyn`을
  거부한다.
  ```rust
  pub trait Tr { fn m(&self) -> u64; }
  pub fn f(b: Box<dyn Tr>) allocates 0 deallocates 1 { }   // postcondition not satisfied
  ```
  - 어디: `source/vir/src/alloc_check.rs`(drop 규칙), `source/rust_verify/src/fip_mir.rs`, 시험
    `alloc_check_dyn_dropped`, `alloc_check_dyn_dropped_by_callee`, `alloc_check_dyn_no_lifetime`
    (`allocates.rs`), `reference-allocates.md` "Drops"와 "Trust and limitations".
  - 다음: trait object를 drop할 때의 해제 상한을 trait 선언에 적는 방법을 설계한다. projection
    타입은 정규화한 뒤의 drop glue를 따르게 한다.

- **fip(strict) 함수와 `total` 함수는 함수 값, 제네릭 `F`, 다른 crate의 고차 함수를 부를 수
  없다.** 상수 스택 검사는 호출 가능한 매개변수가 스택을 얼마나 쓰는지 모른다. 그래서 strict 함수는
  콜백을 받아서 부를 수 없고, 콜백을 부르는 다른 crate의 함수(예: `update(f, ..)`)도 부를 수 없다.
  부를 수 있는 것은 그 함수 안에서 만든 strict 클로저뿐이다.
  ```rust
  #[verifier::fip(strict)]
  fn apply<F: Fn(u8) -> u8>(f: &F, x: u8) -> (r: u8)
      requires f.requires((x,)), !f.deallocates(x), !f.allocates(x),
  { f(x) }   // ... makes a call whose callee is not known here
  ```
  - 왜: 하류 프로젝트는 `total`(= `no_unwind` + strict + 상한 0)과 호출 가능한 매개변수를 함께 쓰면
    자기 매크로에서 오류를 내게 해 두었다. 이 제한이 풀리면 알려 달라고 했다(그때 실패할 대조
    시험이 있다).
  - 어디: `source/rust_verify/src/fip_mir.rs`(strict 호출 그래프), `fip-fbip.md` "Closures and
    function values", `reference-allocates.md` "Constant stack space"와 "Callbacks from other
    crates".
  - 다음: 함수 값이 strict라는 것을 bound로 나타내는 방법(예: strict 함수 값을 뜻하는 마커 bound)을
    설계하고, 그 값이 만드는 호출 간선을 비순환 검사에 넣는다. 풀리면 하류에 알린다.

- **strict에 남은 그 밖의 공백: 타입 매개변수 값의 drop, `mem::take`, `Ord::max`/`min`/`clamp`,
  `Clone::clone_from`.** strict 함수는 타입 매개변수 값을 drop할 수 없다. 소멸자를 모르기 때문이며,
  `Copy` bound만 도움이 되고 `T: NoDeallocDrop`은 strict에서 쓸 수 없다. `mem::take`는
  `T::default`를 부르므로 `alloc_check_skip_drops`가 아니다. `Ord`의 기본 메서드 `max`/`min`/`clamp`와
  `clone_from`은 `Self`를 drop하므로 `FipStrictOrd`/`FipStrictClone`을 통해 부를 수 없다.
  - 어디: `fip-fbip.md` "Generic code"와 "Common rejections", `reference-allocates.md` "Constant
    stack space"와 "Operator traits".
  - 다음: 타입 매개변수에 쓸 strict 소멸자 마커(스택이 유한하고 해제하지 않는 drop)를 더한다.
    `max`/`min`/`clamp`는 버리는 쪽의 drop을 따로 다루는 명세를 검토한다.

- **async 함수는 `#[verifier::fip]`일 수 없고 `deallocates` 상한을 가질 수 없다.** coroutine 본문의
  drop은 아직 컴파일된 프로그램에서 교차 검사하지 않는다("an async function cannot be
  `#[verifier::fip]` or have a `deallocates` bound yet").
  - 어디: `source/rust_verify/src/rust_to_vir_func.rs`, 시험 `deallocates_async_rejected`.
  - 다음: 지금은 계획이 없다. 필요해지면 coroutine MIR(상태 기계)의 drop을 원래 본문의 drop에
    대응시키는 방법을 설계한다.

- **drop 계수에 남은 공백: 내용을 move해 낸 `Box`, 갈래마다 다른 부분을 move하는 or-pattern, 일부
  경로에서만 move된 값.** `fn f(b: Box<Box<u64>>) -> Box<u64> deallocates 1 { *b }`는 "a `Box` whose
  contents were moved out of it is freed here"로 거부된다. `resolution_inference`는 이런 지역 변수를
  `box_split`으로 추적하지만 그 drop을 세지는 않는다. `#[verus_spec(with ..)]` 함수도 같다. `match t
  { (true, x, _, _) | (false, _, x, _) => x }`도 거부된다(갈래가 서로 다른 enum variant라면 된다).
  Verus가 따라갈 수 없는 위치에서 일부 경로에서만 move된 값은 "move or drop the value explicitly on
  every path"로 거부된다. 참고로 fip 함수에서 `*b`가 해제로 취급되는 것은 설계대로다.
  - 왜: 셀 수 있는 해제인데도 `deallocates`로 나타낼 수 없다.
  - 어디: `source/vir/src/resolution_inference.rs`(`box_split`, or-pattern 거부),
    `source/rust_verify/src/fip_mir.rs`, 시험 `deallocates_drop_box_moved_out`,
    `deallocates_or_pattern_moves`, `reference-allocates.md` "Deallocation bounds".
  - 다음: `box_split` 지역 변수의 바깥 블록 해제를 1로 세고 MIR의 해당 drop과 맞춘다. or-pattern은
    갈래별로 move된 집합으로 drop flag를 만든다.

- **선형(누수 없는) 모드가 없다.** FP²는 소유한 셀을 정확히 한 번 쓰게 한다. 반면 여기서
  `#[verifier::fip]`은 "해제하지 않는다"만 약속하므로 `mem::forget`이 허용되고 누수를 막지 않는다.
  구멍 채우기 패턴 `mem::forget(mem::replace(hole, v))`이 이것에 기대고 있다.
  - 어디: `fip-fbip.md` "What is not covered"(Leaks)와 "Common rejections".
  - 다음: 필요하면 `forget`과 누수를 금지하는 별도의 수준을 설계한다. 그때 구멍 채우기는,
    placeholder가 아무것도 소유하지 않는다는 증명이 있을 때 허용해야 한다.

- **할당기를 전달하는 impl과 raw API.** 가진 할당기에 일을 넘기는 `Allocator` impl(`Box<A>`,
  `Rc<A>`, `Arc<A>`, `Pin`)의 비용은 해석되지 않는 항이다(`&A`, `&mut A`는 `A`와 같은 비용).
  `Box::from_raw_in`, `Vec::into_raw_parts_with_allocator` 등 할당기를 받는 raw 생성·분해 함수에는
  명세가 없다. vstd에 raw `Box`/`Vec` 명세 자체가 없기 때문이다. 할당기로 쓰인
  `Box<A>`/`Rc<A>`/`Arc<A>`의 drop은 블록을 해제한다.
  - 어디: `source/vstd/std_specs/rust_1_100.rs`, `reference-allocates.md` "Drops", 시험
    `deallocates_allocator_drop_not_free`.
  - 다음: 전달하는 impl의 비용을 안쪽 할당기의 비용과 같다고 두는 명세를 검토한다. raw API는
    필요해질 때 더한다.

- **사용자 할당기(블록 권한 `hand_out`/`reclaim`)에 남은 질문과 임시 규칙.** 남은 질문: (1) handouts
  검사를 "길이까지 같음"으로 둘지 "돌려받은 범위 ⊆ 내준 범위"로 둘지. (2) `Allocator` impl 본문이
  헬퍼 함수를 거쳐 안쪽 할당기의 `allocate`를 부르면 그 블록이 기록되지 않아서 돌려줄 수 없다
  (보수적으로 실패한다). (3) 건전성 절의 `FreedBlock` 질문. 본문이 있는 사용자
  `grow`/`grow_zeroed`/`shrink`는 내용이 보존되는지 검사할 수 없어서 거부하고 `external_body`만
  받는다. 그래서 `--no-cheating`에서는 쓸 수 없다. vstd `pcell::PCell::write`는 옛 값을 drop하는데
  상한이 없어서(소스 주석: "no `allocates` bound: it drops the old contents"), alloc-check 코드에서는
  `replace`를 써야 한다.
  - 어디: `source/vstd/alloc_check.rs`, `source/vstd/cell/pcell.rs`(`write`),
    `source/vir/src/alloc_check.rs`, `source/vir/src/ast_to_sst.rs`, 시험
    `source/rust_verify_test/tests/alloc_check_handout.rs`와 `alloc_check_custom_allocator.rs`,
    `reference-allocates.md` "Custom allocators".
  - 다음: (1)과 (2)를 정한다. `PCell::write`에 `deallocates drop_deallocations(old)`를 준다.
    `grow`류의 "내용 보존"을 `PointsToRaw` 권한으로 나타낼 수 있는지 검토한다.

- **`derive`가 만든 impl의 지원 범위.** 검사하는 것은 derived `Clone`뿐이다(`allocates 0`, fip
  수준은 필드에서 정한다). enum의 필드별 derived `Clone`(match 본문)에는 `allocates` 명세가 없다
  (Verus는 "autoderive Clone impl does not take the form Verus expects" 경고를 내고 명세 없이
  넘어간다). 필드별 derived clone에는 값 명세(ensures)도 없다. 타입 매개변수 필드가 있는 필드별
  clone은 strict까지는 안 되고 fip까지만 된다. `#[derive(PartialEq)]` 등 다른 derive는
  `FbipOp`/`FipOp`/`FipStrictOp` 마커 impl의 근거가 될 수 없어서, 그런 impl은 손으로 써야 한다.
  ```rust
  #[derive(Clone)] pub enum E { A(u64), B(bool) }
  pub fn fe(e: &E) -> (r: E) allocates 0 deallocates 0 { e.clone() }   // E::clone has no `allocates` specification
  ```
  - 어디: `source/rust_verify/src/rust_to_vir_impl.rs`, 시험 `fip_op_marker_impl_derived_rejected`,
    `fip_derived_fieldwise_clone_marker_rejected`(`alloc_check_fip.rs`), `reference-allocates.md`
    "Operator traits".
  - 다음: derived `PartialEq`/`Eq`/`PartialOrd`/`Ord`도 derived `Clone`처럼(수준을 필드의 마커에서
    정해) 받아들인다. enum의 필드별 clone을 더한다.

- **포팅하다 만난 vstd 명세 공백.** `Rc::get_mut`, `Rc::strong_count`, `Option::replace`,
  `Vec::into_boxed_slice`, `slice::fill`, `i64::abs`는 vstd 명세가 없어서 "is not supported"가 된다.
  `core::mem::take`도 "is not supported"이며, `T::default()`를 부르므로 `Default`를 고려한
  할당·해제 명세가 필요하다. 이 함수들은 명세 자체가 없어서 core 기본 규칙(`core_plain_fn`)도
  적용되지 않는다. 제네릭 impl을 거치는 `.min()`(`Option<usize>`)은 `allocates 0 deallocates 0`에서
  실패한다. `bool`/`char`의 `clamp`는 `min <= max` 전제(`obeys_partial_cmp_spec`)를 증명할 모델이
  없어서 "precondition not satisfied"가 된다.
  - 어디: `source/vstd/std_specs/` 아래의 해당 파일(`option.rs`, `slice.rs`, `num.rs`, `cmp.rs`,
    `smart_ptrs.rs`).
  - 다음: 우선순위는 낮다. 하류가 요청하면 값 명세와 상한을 하나씩 더한다.

- **제네릭 `T`의 drop 해제를 적는 bound 명세 형식이 없다 (거절한 설계, 대안 있음).** 할당 쪽에는
  `T: Tr with { fn drop allocates 0; }`가 있지만, 해제 쪽 `with { fn drop deallocates .. }`는 더하지
  않았다. 대신 `deallocates drop_deallocations(x)`나 `requires`를 쓰거나 `T: NoDeallocDrop`을 쓴다.
  `drop_deallocations::<T>`는 타입 매개변수와 사용자 struct에 대해서는 정의되어 있지 않다.
  - 어디: `source/vstd/alloc_check.rs`, `reference-allocates.md` "Bound specifications".
  - 다음: 비대칭이 헷갈린다는 반응이 오면 문서에 대응표를 넣는다. 형식을 더할지는 다시 요청이
    오면 정한다.

## 쓰기 불편한 점

- **루프마다 카운터 불변식을 손으로 적어야 한다.** `allocates`/`deallocates`/`#[verifier::fip]`
  함수(와 상한이 있는 클로저) 안의 `while`, `loop`, `for`에는 모두 `invariant allocated() == 0`이
  필요하다(해제 상한이 있으면 `deallocated() == 0`도). 적지 않으면 원인을 알려 주지 않는
  "postcondition not satisfied"가 나온다(클로저에서는 "unable to prove post-condition of closure").
  ```rust
  fn last(v: &Vec<u64>) -> (r: u64) allocates 0 deallocates 0 {
      let mut s: u64 = 0;
      for x in v.iter()
          invariant allocated() == 0, deallocated() == 0,   // 빼면 postcondition not satisfied
      { s = *x; }
      s
  }
  ```
  - 왜: 기존 Verus 코드를 상한 함수로 옮길 때 가장 자주 부딪히는 문제다.
  - 어디: `reference-allocates.md` "Deallocation bounds"(`Iterator::next` 항목), 시험
    `deallocates_for_loops_fail`(`no_invariant`).
  - 다음: 본문이 아무것도 청구하지 않으면 카운터가 바뀌지 않는다는 frame식 기본 불변식을 자동으로
    넣는다. 그게 어렵다면 적어도 루프 불변식에 카운터가 없을 때 그 점을 알려 주는 진단을 낸다.

- **`v[i] = x`(인덱스 대입으로 옛 값을 drop)를 셀 수 없다.** VIR 검사는 통과한다. 하지만 drop이
  `IndexMut::index_mut`가 돌려준 임시 `&mut` 뒤에서 일어나므로 VIR이 센 drop과 맞지 않고, MIR 교차
  검사가 거부한다(건전한 거부다).
  ```rust
  fn set0(v: &mut Vec<Box<u8>>, x: Box<u8>) requires old(v)@.len() > 0, allocates 0 deallocates 1 {
      v[0] = x;   // Verus cannot count this drop of a value of type `std::boxed::Box<u8>` yet
  }
  ```
  우회 방법: `let r = &mut v[0]; *r = x;`, `v.set(0, x)`, `mem::replace(&mut v[0], x)`.
  - 어디: `source/rust_verify/src/fip_mir.rs`, 시험 `deallocates_only_overwrite_index_rejected`,
    `reference-allocates.md` "Deallocation bounds".
  - 다음: 인덱스 대입을 VIR에서 `index_mut` + 대입으로 풀어 drop 지점을 세고, MIR 키와 맞춘다.

- **세지 못하는 임시값이 있다: `&&`/`||` 피연산자 안의 임시값, `let`이 수명을 늘린 임시값, 일부
  경로에서만 만들어지는 임시값.** 구체적으로는 다음과 같다. (a) `let b = c && mk().is_some();`처럼
  단락 평가 피연산자 안에서 만든, drop glue가 있는 임시값. 두 edition 모두에서 `let`에 묶이면
  거부되고, 꼬리 식이면 2024에서는 통과하고 2021에서는 거부된다. (b) `let r = &mk();`, 블록 꼬리
  `{ &mk() }`, if/match 갈래, 리터럴 필드 `(&mk(), 1)`, `Some(&mk())`처럼 수명이 늘어난 임시값.
  (c) 일부 경로에서만 만들어지는 임시값. (d) edition 2021에서 `open_local_invariant!` 블록 꼬리 식의
  임시값.
  ```rust
  fn mk() -> (r: Box<u64>) allocates 1 deallocates 0 { Box::new(1) }
  fn f() -> (r: u64) allocates 1 deallocates 1 {
      let r = &mk();   // 함수 끝: Verus cannot count this drop of a value of type `std::boxed::Box<u64>` yet
      **r
  }
  ```
  우회 방법: 값을 지역 변수에 묶거나 move한다(오류 메시지도 이렇게 권한다). `if let`/`match`
  scrutinee의 임시값은 이미 센다.
  - 어디: `source/rust_verify/src/fip_mir.rs`, 시험 `deallocates_drop_logical_operand_temporary`,
    `deallocates_drop_extended_temporary`, `reference-allocates.md` "Deallocation bounds".
  - 다음: rustc의 edition별 임시값 수명 규칙을 VIR의 drop 위치 계산에 넣는다. 가장 흔한 (b)부터
    한다.

- **trait 모델의 구멍을 막으면서 남긴 보수적 거부들.** 7d5fce777 이후 다음을 거부한다.
  - 사용자 trait impl의 `Send`/`Sync`/`Unpin` bound와 `for<'a>` bound. impl 안의 생략형
    `F: Fn(&T)`도 포함하며, std/vstd의 impl만 허용한다.
  - 그런 bound를 가진 broadcast lemma, 그리고 어디에 있든 `dyn for<'a> ..`.
  - 선언에 없는 where 절을 가진 impl 메서드, supertrait을 blanket impl이 채우는 "clone box" 관용구,
    지역 specializable impl.
  - `--no-cheating`에서 `verus!` 밖 impl의 bounded associated type과 `verus!` 밖의 `Structural`.

  함수 bound의 `for<'a>`는 괜찮다. 이 거부 때문에 `examples/iterators/map_and_filter.rs`는
  expect-errors가 되었다. 이 밖에 정밀도 문제도 남아 있다. associated type을 Verus가 모르거나
  선언되지 않은 trait으로 묶인 impl은 충돌 검사에서 보이지 않는다(충돌을 덜 보고할 수 있다).
  associated-type bound가 빠진 impl의 메서드에는 `call_allocations` 공리가 없으므로, 함수 값으로
  부르면 상한이 없다.
  ```rust
  pub trait Pred { fn test(&self, x: &u8) -> bool; }
  pub struct W<F>(pub F);
  impl<F: Fn(&u8) -> bool> Pred for W<F> { /* .. */ }   // 오류: 생략된 for<'a>
  ```
  - 왜: predicate를 담는 반복자 어댑터 같은 고차 FIP 추상화를 사용자 trait으로 짤 수 없다.
  - 어디: `fork-changes.md` "Trait impls that Verus cannot model",
    `examples/iterators/map_and_filter.rs`.
  - 다음: VIR이 binder(`for<'a>`)와 auto trait bound를 나타내게 하는 설계(upstream 초안 u5/u6과 같은
    문제).
  - 막힘: VIR의 binder 지원. 큰 설계 변경이라 upstream과 맞춰야 한다.

- **`--edition`을 cargo 밖에서는 직접 넘겨야 하고, fip은 `--no-lifetime`/`--no-erasure-check`와 함께
  쓸 수 없다.** 어디서 drop을 세는지는 span마다의 edition을 따른다(2024의 꼬리 식, `if let` 범위).
  `--edition`이 없으면 Verus는 2021로 검증하고 컴파일하며, `-V alloc-check`에서는 경고만 낸다. 그래서
  2024 crate를 `--edition` 없이 돌리면 실제 빌드가 아니라 2021 빌드에 대한 상한이 나온다. drop과
  스택 검사는 MIR에서 하므로, `--no-lifetime`이나 `--no-erasure-check`가 있으면 `#[verifier::fip]`
  함수를 거부한다.
  예: `verus --crate-type=lib -V alloc-check f.rs`는 "no `--edition` was given" 경고를 낸다.
  - 어디: `reference-allocates.md` "Deallocation bounds"(edition), "Fully in-place functions".
  - 다음: cargo-verus는 이미 edition을 넘긴다. 직접 호출하는 도구(사이드카 생성기, 시험 harness)도
    넘기게 한다. `-V alloc-check`에서 edition이 없으면 오류로 할지 정한다.

- **선언되지 않은 trait bound에 남은 한계.** #3438 채택(fa27fcac2, 시험 정리 308bec9fa)과 trait impl
  bound 거부(ad65d0e87) 뒤에도 vstd와 함께 쓸 때 세 가지가 남는다. (1) `A: FromStr<Err = B>`처럼,
  지워진 등식으로만 제약되는 impl 매개변수는 E0207이 된다. (2) 유지되는 bound 안의 projection
  `C::Err: Tr2`는 "cannot find trait"이 된다. (3) struct의 `C: Iterator`와 impl의 `C: FusedIterator`는
  E0277이 된다.
  - 어디: 아직 문서가 없다(`fork-changes.md` "Trait impls that Verus cannot model" 근처에 들어가야
    한다).
  - 다음: 지워지는 bound를 lifetime 생성 코드에서 어떻게 다시 만들지 정한다. upstream이 u2/u4
    panic을 고치면 다시 잰다.

- **Ghost/Tracked 인자로만 정해지는 타입 매개변수에는 turbofish가 필요하다.** 검증 실행과 컴파일
  실행이 exec 코드에 같은 타입을 주는지 비교하는 검사는, 컴파일 실행에서 `!`가 되는 타입 매개변수를
  거부한다.
  ```rust
  fn note<A>(Ghost(a): Ghost<A>) { }
  note(Ghost(s));        // 거부: `fn note::<!>` in the compiled program, but `fn note::<S>` in the verified program
  note::<S>(Ghost(s));   // 된다
  ```
  - 어디: `source/rust_verify/src/exec_types.rs`, `erasure.md` "Exec types must not depend on ghost
    code", `fork-changes.md` "Exec types decided by ghost code".
  - 다음: 그 타입 매개변수가 exec 값에 쓰이지 않으면 비교에서 빼는 규칙을 검토한다.

- **`bound_drop_alloc_free`와 bound 명세 `with { .. }`는 좁은 위치에서만 인식된다.**
  `requires vstd::alloc_check::bound_drop_alloc_free::<F>()`는 requires 절 전체이거나 `&&`의 한 항일
  때만 `F: Tr with { fn drop allocates 0; }`처럼 동작한다. `||`, `==>`, `!`, `if` 안이나 spec 함수
  안에서는 해석되지 않는 술어가 되고, spec fn의 recommends에서는 효과가 없다. 타입 매개변수가 아닌
  타입에 대해서는 호출 지점에서만 검사한다. fip MIR 검사는 `NoDeallocDrop`만 인정하므로,
  `!drop_may_deallocate::<F>()`로 fip 함수의 drop을 허용할 수 없다. 이런 전제를 가진 함수는
  `-V alloc-check`로 검증한 crate에서만 부를 수 있다(그렇지 않으면 같은 전제를 다시 적어야 한다).
  `T: Tr with { .. }`는 `verus!` 안에서만 쓸 수 있고(attribute 모드는 없다), trait impl에서는
  메서드에 requires를 둘 수 없으므로 거부한다. 클로저로 타입 매개변수를 채우려면 그 클로저에
  `allocates`가 있거나 `Copy`여야 한다.
  ```rust
  fn f<F: Fn(u8) -> u8>(g: F, n: u8)
      requires n > 0 ==> vstd::alloc_check::bound_drop_alloc_free::<F>(),   // 인식하지 못한다
      allocates 0
  { }   // cannot bound the allocations of dropping a value of type `F`
  ```
  - 어디: `reference-allocates.md` "Bound specifications: `T: Tr with { .. }`".
  - 다음: 인식하는 모양을 넓히기보다, 인식하지 못하는 위치에 쓰면 경고한다. 연산자 마커와
    `with`의 관계도 문서에 정리한다(설계에서 아직 정하지 않았다).

- **다른 crate나 공개 API와 관련된 제약.** 다른 crate의 상한, `NoDeallocDrop`/`AllocFreeDrop`/연산자
  마커 impl, strict 함수는 그 crate가 `-V alloc-check`로 검증 **그리고** 컴파일되어 `.vir`와 라이브러리
  파일로 들어왔을 때만 믿는다. `--compile` 없이 검증한 lib의 상한은 검사하지 않은 것으로 내보내진다.
  상한이나 fip이 있는 trait 메서드의 impl은 프로그램 어디에 있든(쓰이지 않아도) Verus가 검사해야
  한다. `-V check-api-safety`는 공개 safe trait 메서드의 상한을 거부한다. 이 중 하나만 어겨도 crate
  전체가 거부된다.
  - 어디: `reference-allocates.md` "Libraries and other crates"와 "Callbacks, closures and traits".
  - 다음: 거부 메시지에 원인 crate와 빠진 조건(`--compile`, `-V alloc-check`, `.vir`)을 적는다.

- **`#[verifier::fip]`을 struct 필드와 `let` 문에 붙이면 조용히 무시된다.** `-V alloc-check`에서
  Verus가 무시하는 함수나 클로저에 붙은 `#[verifier::fip]`은 오류이고, 함수가 아닌 항목에 붙은
  것은 항상 오류다. 하지만 필드와 `let`에 붙은 것에는 아무 반응이 없다. `-V alloc-check` 없이는
  무시되는 fip 함수도 경고만 받는다(검증되는 fip 함수는 "`#[verifier::fip]` needs -V alloc-check"
  오류다).
  ```rust
  fn f() { #[verifier::fip] let x = 1u8; }   // 조용히 무시
  ```
  - 어디: `source/rust_verify/src/attributes.rs`, `fip-fbip.md` "How the fork checks them".
  - 다음: 필드와 `let`에 붙은 `#[verifier::fip]`도 오류로 한다.

## 정밀도(상한의 과대 근사)

- **`FnOnce` 호출은 클로저 drop을 따로 센다.** `F: FnOnce(..)`인 `f`를 `f(x)`로 부르면 호출 비용에
  `drop_deallocations(f)`를 더한다. `Fn` kind 클로저를 `FnOnce`로 부르면 본문을 실행한 뒤 자기 자신을
  drop하므로 이렇게 하는 것이다. 그래서 제네릭 `apply`에는 `deallocates f.deallocations(x)`만으로
  부족하다. 그런데 FnOnce kind 클로저는 본문이 이미 자기가 소유한 것을 drop하므로, 이 경우에는 drop을
  두 번 세는 셈이다.
  ```rust
  pub fn apply<F: FnOnce(u64) -> u64>(f: F, x: u64) -> (r: u64)
      requires f.requires((x,)),
      deallocates f.deallocations(x),   // 실패
  { f(x) }
  ```
  - 어디: 시험 `deallocates_closure_drops_counted`(`apply`), `reference-allocates.md` "Deallocation
    bounds".
  - 다음: kind를 아는 호출(직접 호출)에서 FnOnce kind면 drop을 세지 않는다. 제네릭 호출에서는
    `call_deallocations`가 kind에 따라 환경 drop을 포함하게 정의할지 검토한다. "move로 캡처한
    클로저" 항목과 같이 한다.

- **캡처 변수를 쓰는 클로저 `allocates` 상한은 값 단위로만 내보내지므로 `map`/`filter` 안에서 쓸 수
  없다.** 매개변수만 쓰는 상한은 타입 단위(`forall c: ClosureTy`)로도 내보내서, `Map::next`를
  여러 번 부른 뒤의 상태에서도 비용을 안다. 캡처 변수를 쓰는 상한을 그렇게 내보내면 불건전하다.
  그래서 `v.iter().map(|x| ... allocates n ...)`가 할당하지 않는다는 것을 알 수 없다.
  - 어디: 시험 `alloc_check_closure_capturing_bound`(`allocates.rs`), `reference-allocates.md`
    "Operator traits".
  - 다음: 어댑터가 담은 클로저 값이 바뀌지 않는다는 사실을 `iter_next_cost`에 실어서, 값 단위
    상한을 이후의 `next`에도 쓰게 한다.

- **타입 매개변수가 있는 마커 impl(`Option<T>`, `&T`)은 닫힌 타입의 마커처럼 자동으로 세지 않는다.**
  a092e3ee5부터 타입 매개변수가 없는 타입의 마커 impl은 모든 함수에서 bound처럼 센다. 하지만 vstd의
  `Option<T>`나 참조에 대한 impl처럼 매개변수가 있으면 여전히 bound를 적어야 한다.
  - 어디: `reference-allocates.md` "Operator traits".
  - 다음: 인스턴스의 타입 인자가 모두 닫힌 타입이고 그 타입들에 마커가 있으면 같은 규칙을 적용하는
    것을 검토한다.

- **필드 하나만 캡처한 클로저를 struct 전체를 캡처한 것으로 본다.** `Box`도 가진 struct에서 `Copy`
  필드만 캡처한 클로저를, `Box`를 소유한 것으로 본다.
  - 어디: `reference-allocates.md` "Trust and limitations"(Known limitations).
  - 다음: rustc의 place 단위 캡처 정보를 drop 규칙에 쓴다.

- **strict 마커 콜백은 그 trait의 모든 strict 메서드로 간선을 만든다.** strict 함수가 `FipStrictOp`를
  통해 부를 때는 어느 타입의 마커인지 알 수 없다. 그래서 이 crate에 있는 그 trait(과 supertrait)
  impl의 모든 `#[verifier::fip(strict)]` 메서드로, 꼬리 호출이 아닌 간선을 둔다. 이 때문에 가짜
  순환이 생겨 strict 재귀가 거부될 수 있다.
  - 어디: `source/rust_verify/src/fip_mir.rs`, `reference-allocates.md` "Operator traits"와 "Callbacks
    from other crates".
  - 다음: 호출 지점에서 타입 인자가 정해져 있으면 그 impl로만 간선을 둔다.

- **많은 타입에서 `drop_deallocations`는 상한일 뿐이거나 정의되어 있지 않다.** 정확한 값을 주는 것은
  `Box`, `Vec`, 배열, `Option`, `Result`, 튜플뿐이다. 나머지는 상한이다. `String`은 1 이하,
  `VecDeque`는 원소 수 + 1 이하, `Rc`/`Arc`는 1 + 내용 이하이고, `HashMap`/`HashSet`은 키·값·hasher가
  해제하지 않을 때만 1 이하다. 타입 매개변수와 사용자 struct에는 정의되어 있지 않으므로, 사용자가
  `deallocates drop_deallocations(x)`를 적거나 `NoDeallocDrop`을 써야 한다.
  - 어디: `source/vstd/alloc_check.rs`(`drop_deallocations`), `reference-allocates.md` "Drops".
  - 다음: `Drop` impl이 없는 사용자 struct는 필드의 `drop_deallocations` 합으로 자동 정의한다.

- **`sort_unstable`/`binary_search`의 비교 횟수가 명세되어 있지 않다.** 그래서 할당 상한은 해석되지
  않는 항이고, `T`가 `FbipOrd`일 때만 0이다. 마커가 없는데 비교가 할당하는 타입에는 상한을 줄 수
  없다.
  - 어디: `source/vstd/std_specs/slice.rs`, `reference-allocates.md` "Operator traits".
  - 다음: std가 보장하는 비교 횟수가 없으므로 지금은 그대로 둔다. 필요하면 신뢰 명세로 둘지 정한다.

## 도구

- **`-V fip-lint`의 TRMC 재작성이 처리하지 못하는 모양이 많다.** 다음의 경우에는 재작성하지 않는다.
  - 메서드(모듈에 바로 선언된 자유 함수만 재작성한다).
  - `&mut`, ghost, tracked, 패턴 매개변수.
  - 매개변수 이름을 다시 묶는 본문. 이름으로 판단하므로 무해한 shadowing, match 갈래의 같은 이름
    바인딩, 위생 매크로의 지역 변수도 막힌다.
  - `__trmc`로 시작하는 이름, 그리고 매크로가 만든 함수.
  - 재귀 호출 뒤의 생성자 필드가 리터럴이나 이름이 아닌 경우.
  - drop이 사용자 코드를 부르는 바인딩이나 임시값. 모든 타입 매개변수가 여기에 들어가므로 제네릭
    `T`를 거치는 재귀는 재작성하지 않는다.
  - `decreases`가 없음, `returns` 절, `?`(조기 반환은 `return e`만 된다), 재귀 호출의 인자나 생성자
    안의 `return`, trait 기본 ensures.
  - 필드 없는 variant가 없는 반환 타입, 아무것도 반환하지 않는 함수, Verus가 모르는 datatype의
    생성자.
  - 제네릭이나 decreases가 서로 다르거나 일부 함수에만 `allocates`가 있는 SCC.
  - 왜: lint가 TRMC를 찾고도 고쳐 주지 못하면 strict로 옮기는 비용이 커진다.
  - 어디: `source/vir/src/fip_lint.rs`(`block(..)` 이유들), `source/rust_verify/src/fip_trmc.rs`,
    `reference-allocates.md` "Constant stack space"(fip-lint 부분).
  - 다음: 가장 흔한 과잉 거부인 이름 기반 재바인딩 검사를 바인딩 id 기반으로 바꾸고, 메서드를
    지원한다. 제네릭 `T`는 재귀 호출이 돌아올 때 drop이 남는지 MIR 수준에서 분석해야 한다.

- **`-V fip-lint=fix`의 운영상 한계.** 부분 검증이나 검사를 건너뛰는 옵션(`--no-verify`,
  `--verify-*`, `--no-lifetime`, `--no-erasure-check`, `--no-trait-conflicts`, `-V allow-inline-air`,
  `-V ignore-unexpected-smt`)과 함께 쓸 수 없다. BOM이나 CRLF가 있는 파일과 쓸 수 없는 파일은
  건너뛴다. 실행 중에는 다른 도구가 시험 삼아 바꾼 내용을 볼 수 있다. 프로세스가 죽으면 백업
  (`.fip-lint-orig`)과 journal(`.fip-lint-journal`)이 남아서, 정리할 때까지 다음 실행을 막는다.
  "마지막 실행 실패 → 출력 표시, exit 1" 경로(c2c2c87ca)는 끝에서 끝까지 재현해 보지 못했다.
  - 어디: `reference-allocates.md` "Constant stack space"(`=fix`), `source/rust_verify/src/fip_trmc.rs`.
  - 다음: 남은 백업과 journal로 원래 파일을 되살리거나 지우는 명령을 더한다. 실패 경로를 끝에서
    끝까지 시험한다.

- **verusfmt와 verus-analyzer는 fork 브랜치에서만 fork 문법을 파싱한다.** `allocates`/
  `deallocates`/`encapsulates` 절, `T: Tr with { .. }`, Verus 코드 안의 `become`(그리고 `by(tactic)`
  등 그 뒤에 더한 문법)은 두 도구의 fork에 있는 `fip` 브랜치에서만 파싱된다. 릴리즈 버전은 문법
  오류를 낸다. `vargo fmt`는 PATH에 있는 verusfmt를 쓰므로 fork verusfmt를 PATH 앞에 두어야 한다.
  verus-analyzer의 ide-assists는 verusfmt fork의 `branch = "fip"`에 묶여 있다. TRMC quick fix와
  `become` assist도 fork analyzer에만 있다. 두 fork를 최신 rust-analyzer와 verusfmt 위로 옮기는
  일(1.100 계획의 3·4단계)은 하지 않았다.
  - 어디: `fork-changes.md` "Tools and tests"(Formatter and editor), `fip-fbip.md` "Tools".
  - 다음: fork 문법이 늘 때마다 두 fork에 반영하고, 변이 검사를 거친 시험을 더한다. 두 fork를 최신
    upstream 위로 rebase한다.

- **cargo-verus로 clean build할 때의 SVH 불일치 (상태 불명).** fip-beta를 검토할 때 보고되었는데,
  하류가 회귀가 아니라고 해서 낮은 우선순위로 두었다. 그 뒤 기록이 없어서 fip에서는 어떤지 모른다.
  - 어디: `source/cargo-verus`.
  - 다음: fip-refactor에서 alloc-check crate 두 개(lib + bin)를 clean build해서 재현되는지 본다.

## 문서와 시험

- **alloc-check 없이 검증된 crate의 연산자 마커 impl: 확인했고 구멍은 없다. 시험은 `fip+float`에만 있다.**
  - 확인한 경로: where 경로, 닫힌 타입 경로, private 타입, `--no-verify` export, VIR 없이 link만 한 경우. 모두 거부된다.
  - 시험 `fip_op_markers_from_unchecked_crate_rejected`(`alloc_check_fip.rs`)는 `fip+float`에만 있다.
  - 다음: 이 시험을 `fip`과 `fip-refactor`에도 옮긴다.
  - 남은 불완전성(건전성 문제는 아님): 닫힌 타입의 마커가 crate를 넘으면, 컴파일된 프로그램 검사(`fip_mir`)가 그것을
    보지 못해 fip 함수가 거부된다.
- **문서의 목록이 실제와 어긋난다.** `reference-allocates.md` "Deallocation bounds"의 상한 없는 명세
  목록에 `BTreeMap`/`BTreeSet`, `HashMap::clone`, `ManuallyDrop::clone`, `min_by_key`/`max_by_key`가
  빠져 있다. "Trust and limitations"에는 vstd prelude 해석 차이와, 다른 crate의 `macro_rules!`로
  `allocates 0`을 통과시킨 측정 예가 없다. 소유 반복자 루프가 거부된다는 것은 적혀 있지만, 그
  오류가 원인을 알려 주지 않는다는 것은 적혀 있지 않다.
  - 다음: 위 항목들을 고칠 때 함께 적는다. 영어 문서를 바꾸면 `fip-fbip.ko.md`,
    `reference-allocates.ko.md`, `fork-changes.ko.md`도 맞춘다.

- **참조에 대한 `min`에는 회귀 시험이 없다.** `fn g<'a>(a: &'a usize, b: &'a usize) -> (r: &'a usize)
  allocates 0 deallocates 0 { a.min(b) }`와 `(&a).min(&b)`는 검증되지만 시험이 없다. 정수의
  `min`/`max`/`clamp`(`deallocates_ord_methods`), `deallocates` 상한 함수 안의 빌린 반복자
  `for`(`deallocates_for_loops`), `Box`의 `*b`를 1로 세는 것(`deallocates 0`이면 실패, 클로저 시험들)은
  `alloc_check_deallocates.rs`에 시험이 있다.
  - 다음: 참조 `min`을 `source/rust_verify_test/tests/alloc_check_deallocates.rs`에 넣는다.

- **이 저장소 밖의 코드로 upstream과 비교해 본 적이 없다.** fork의 동작, 특히 모든 crate에서 도는
  추가 검사(예: trait 모델 거부)를 저장소 시험 밖의 코드에서 upstream과 비교하지 않았다.
  - 어디: `fork-changes.md` 마지막 줄.
  - 다음: verita로 외부 프로젝트 몇 개를 fork와 upstream에서 돌려 결과를 비교한다. 이것은 옵션을
    켜지 않으면 동작 변화가 0이라는 upstream PR 1의 전제를 확인하는 일이기도 하다.

- **저장소 밖의 설계 메모가 구현과 어긋난다.** exec 할당 계수 설계 메모는 아직 "PROPOSED"이고,
  해제 추적을 범위 밖이라고 적어 두었다. 할당기 블록 권한 메모도 "구현하지 않았다"로 남아 있다. 둘
  다 이미 구현되었다(해제 계수 S1–S3, `hand_out`/`reclaim`). 앞 메모의 할당기 비용/heap 부분은
  calls-only 모델로 대체되었다.
  - 왜: upstream Discussion의 재료로 쓸 문서다.
  - 다음: Discussion을 쓰기 전에 상태와 범위를 고친다.

## upstream

- **FIP 기능을 upstream에 기여하는 일(Discussion → PR)이 시작되지 않았다 (막힘).** 계획은 사람이 쓴
  GitHub Discussion으로 시작해 PR 1(문법 + VIR 필드, 옵션이 꺼져 있으면 동작 변화 0), PR 2(VIR 검사
  패스), PR 3(고스트 카운터), PR 4 이후(vstd 명세를 파일 단위로) 순서로 가는 것이다. `fip` 브랜치는
  upstream용 규칙(옵션은 기본으로 꺼짐, `Assisted-by` trailer, PR 설명은 사람이 씀)을 지킨다. 그
  사이 fork에 해제 계수, fip/strict, fip-lint, 마커, tactic이 더해졌으므로 PR을 나누는 방식도 다시
  짜야 한다.
  - 막힘: Discussion 본문은 사용자가 직접 써야 한다.
  - 다음: 지금 있는 기능을 기준으로 PR 분할안(할당 계수 → 해제 계수 → fip → strict → lint)을 다시
    짠다. 각 PR이 옵션을 끈 상태에서 동작 변화가 0이라는 것을 보이는 시험을 준비한다.

- **FIP 작업 중에 찾은 upstream 이슈 초안이 게시되지 않았다 (막힘).** 초안은 u1(E0275), u2(선언되지
  않은 supertrait panic), u4(trait 충돌 panic), u5(auto-trait bound), u6(HR binder), u7(where 절을
  거치는 종료성), u8(Structural), u9(`--no-cheating`이 검증되지 않은 impl을 믿음), u10(impl 항목이
  VIR에서 빠짐), u11(specialization/coinductive), 그리고 #3172 댓글이다. u3은 upstream이 #3269로
  고쳤으므로 게시하지 않는다. (u12, u13은 float 작업에서 나온 것이라 여기에 넣지 않았다.)
  - 막힘: 게시하기 전에 사용자가 다시 써야 한다.
  - 다음: 최신 upstream 릴리즈에서 재현을 모두 다시 잰다. u8의 `PhantomData` 변형 메모를 측정
    결과(건전성 절의 첫 항목)로 바꾼다. 건전성 절의 `call_ensures` 항목도 다시 잰 뒤 이슈로 낼지
    정한다.

- **`fip`을 upstream의 Rust 1.100 릴리즈 위로 rebase하는 일이 남았다.** `fip`은 upstream의 1.100
  릴리즈를 기다리지 않고 1.100.0 stable로 옮겼다. upstream 0.2026.11.22.1ce6a59가 이미 1.100.0
  툴체인을 쓰므로 rebase할 수 있다. 예상되는 상호작용: #3269가 fork의 u3 커밋을 대신한다. #3438은
  이미 cherry-pick했다(fa27fcac2). `source/vstd/std_specs/rust_1_100.rs`(FIP 할당기 모델이 기대는
  `Allocator`/`Layout` 명세)는 upstream의 1.100 지원으로 바꾸거나 비교해야 한다.
  - 어디: `fork-changes.md` "Toolchain: Rust 1.100", `source/vstd/std_specs/rust_1_100.rs`.
  - 다음: rebase할 때 vstd `Allocator` 명세의 차이, `fmt_template_counts`(rustc 버전에 묶인
    `fmt::Arguments` 템플릿 해독), `TRUSTED_STD_DROPS`의 경로 이름, 전체 시험과 vstd 검증 수, core
    기본 규칙("기타"의 체크리스트)을 확인한다. 그 뒤 fip-refactor도 그 위로 옮긴다.

- **Verus 자체의 한계: `dyn Fn`/함수 포인터, `proof_fn` 클로저, `&T`의 `Display` 위임.** Verus가
  `dyn Fn`과 함수 포인터를 지원하지 않으므로 alloc-check 함수에서도 쓸 수 없다. `proof_fn` 클로저에는
  `allocates`를 붙일 수 없다. `write!(f, "{}", s)`(`s: &S`)는 vstd에 `&T`용 `DisplaySpecImpl`이 없어서
  alloc-check와 상관없이 실패한다.
  - 다음: upstream이 지원하면 상한을 더한다. `&T` 위임은 upstream vstd에 작은 PR로 낼 수 있다.

## 기타

- **Z3 5.4.2 고정은 정식 릴리즈를 기다리고 있다 (막힘).** fip-refactor의 `source/tools/get-z3.sh`는
  Z3 nightly 빌드를 받고, 시험한 빌드(Z3 커밋 433f6dc, 2026-12-01)와 다르면 경고한다. 알려진
  문제는 다음과 같다.
  - nightly의 Linux x64 빌드는 glibc 2.43이 필요해서 Ubuntu 24.04에서는 돌지 않는다.
  - 5.x는 같은 질의에 rlimit을 약 1.2배(중앙값) 쓰고, 일부 증명은 힌트가 더 필요했다. 상한 근처의
    FIP 증명은 다시 맞춰야 할 수 있다.
  - fip+float에서 `smt.random_seed=1`이면 `float_model` 모듈이 끝나지 않는다.
  - 하류 FIP 프로젝트의 증명 두 개가 5.x에서 unknown이다.
  - 막힘: Z3 5.4.2 릴리즈.
  - 다음: 릴리즈되면 nightly 대신 릴리즈 태그를 받게 바꾼다(릴리즈 asset의 glibc 요구도 확인한다).
    FP 전 연산 harness를 다시 돌린다. 전체 시험을 fip과 fip+float에서 돌린 뒤 pin을 올리고 브랜치
    체인을 따라 rebase한다. unknown인 증명 두 개를 포함해 하류에 알린다.

- **rustc를 올릴 때마다 할 일 (체크리스트).**
  - core 기본 규칙(`core_plain_fn`: 명세가 없는 평범한 core 함수는 `allocates 0 deallocates 0`)의
    근거를 다시 감사한다. core에서 `*const ()`를 fn으로 바꾸는 곳(`transmute::<*const (), fn`, `as
    fn(`, `from_ptr(`), fn 포인터를 담는 새 static(`OS_FUNCTIONS` 같은 것), `extern "C"`/`extern
    "Rust"`/`#[eii]` 항목을 다시 찾는다. `in_arch`가 기대는 모듈 이름도 확인한다. `io::Error`는
    `NonNull<()>` 뒤에 콜백을 숨기는데, 지금은 `Drop`이 있어서 빠졌을 뿐이다.
  - `become` 런타임 시험(`fip_strict_tail_calls_*`)과 `alloc_check_runtime`을 돌린다.
  - `fmt_template_counts`와 `TRUSTED_STD_DROPS`가 새 std와 맞는지 본다.

  잰 결과 하나: strict는 기본값을 받은 본문 없는 명세를 거부하지 않고, 오류가 호출자의 `allocates`에
  뜬다. 기본 규칙은 -V 스위치 없이 유지하기로 했다(2026-11-29).
  - 어디: `source/rust_verify/src/rust_to_vir_func.rs`(`core_plain_fn`), `reference-allocates.md`
    "Specifications of functions of `core`".

- **두 번째 오류에서 rlimit을 넘는다 (고치지 않음).** 하류 변이체에서 두 번째 오류가 rlimit을
  넘었다. 그 함수만 검사하면 두 오류를 다 찾고 모듈 전체를 검사하면 못 찾으므로, Z3 incremental
  상태 때문이라고 보았다. 그때 함께 나온 rlimit-count 32비트 panic은 0fa89d09b로 고쳤다.
  - 다음: Z3 5.4.2에서 다시 잰다. 계속 생기면, 오류가 난 뒤의 질의를 새 solver 프로세스에서 다시
    돌리는 방법을 검토한다.

## 이미 끝난 것 (다시 하지 말 것)

- 사용자 할당기의 블록 권한 `hand_out`/`reclaim`과 `allocator_block_fits`: 구현됨(fip-beta
  43b573dd5 → ad55cd10a). 설계 메모의 상태 줄만 낡았다.
- `deallocates` 상한 함수 안에서 빌린 반복자로 도는 `for`(`for x in v.iter()`): 된다(aff79ccea,
  시험 `deallocates_for_loops`).
- `Box<u8>`처럼 내용이 `Copy`인 `Box`의 `*b`: 정확히 1로 센다. 내용을 move해 내는 `Box<Box<..>>`는
  아직 안 된다("drop 계수에 남은 공백" 참고).
- 클로저 본문 안의 `allocated()`/`deallocated()`: 클로저 자신의 카운터(클로저에 들어갈 때 0)라서
  루프 불변식에 쓸 수 있다. 클로저의 `requires`/`ensures`/`allocates`/`deallocates`에서만 거부하는데,
  거기서는 바깥 함수의 카운터로 읽히기 때문이며 설계대로다(시험
  `alloc_check_allocated_in_closure_spec_rejected`).
- `-V alloc-check`에서 `VERUS_`/`_VERUS_`/`__VERUS_`/`_verus_` 접두어 이름 거부(66c6c2b2f). 손으로 쓴
  `_VERUS_VERIFIED_g`가 twin 매칭을 느슨하게 하던 문제도 이것으로 닫혔다.
- `(&a).min(&b)`: 검증된다(시험은 "문서와 시험" 절 참고).
- 기본 메서드 안의 `Self::m` 비용: `call_allocations(Self::…)`로 쓸 수 있다.
- `if let`/`match`/`while let` scrutinee의 임시값(`v.pop()`, `o.take()`): 센다(0dcafca5c, f2998b743).
- std가 Fn/FnMut 클로저를 FnOnce shim으로 부른 뒤 환경을 drop하는 경로: 비용을 청구한다(2292ad737,
  c11c0609e).
