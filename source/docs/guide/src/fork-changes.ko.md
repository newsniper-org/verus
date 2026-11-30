# 업스트림 Verus 대비 변경 사항 (fork)

> **이 페이지는 Verus의 fork를 설명합니다.** 이 fork의 `fip` 브랜치가 업스트림 Verus
> ([verus-lang/verus](https://github.com/verus-lang/verus))에서 무엇을 바꾸는지 정리하고, 각 변경을 설명하는
> 페이지로 안내합니다. 영어판은 [여기](./fork-changes.md)에 있습니다.

## 기준점과 브랜치

fork는 업스트림 커밋 `8bf68ee74`(2026-11-02, "Update no-cheating to disallow various command-line flags
that violate the spirit of not cheating", #3392)에서 갈라졌습니다. 변경은 처음에 두 브랜치에서 두 층으로
만들어졌습니다.

2026-12-02에 업스트림 main(`c012fb033`, 2026-12-01)을 `fip`에 병합했습니다. 감사에서 `8bf68ee74` 이후 업스트림이 고친 건전성
수정 가운데 약 40개가 `fip`에 없음을 찾았기 때문입니다(`by(compute)`, `HashMap`/`BTreeMap` 키 모델, `await`, ghost 코드로의 이동,
exec 코드의 `imply`, const 본문, state machine, `subst_exp`, logatom, 알 수 없는 trait의 `unsafe impl`, rustc MIR을 통한 암묵적 drop
등). 업스트림과 fork가 같은 것을 고친 곳은 더 엄격한 규칙을 남겼습니다(FnDef 공리 가드, `Structural`). 두 규칙은 합쳤습니다.
`#[verus::trusted]` 범위 안의 `#[verifier::assume_external_impl]` 명세 impl은 `--no-cheating`에서도 감사된 가정으로 봅니다(업스트림
#2568/#3589). `Structural` 타입에 대해 `#[derive(StructuralEq)]`와 같은 모양으로 손으로 쓴 `PartialEqSpecImpl`은 가정이 아니므로(fork
규칙) 그 속성이 필요 없습니다. `call_ensures`와 fork의 `call_allocations`/`call_deallocates`/`call_allocates`/`call_deallocations`/
`call_unwinds`는 prophetic입니다(#3510). `allocated()`와 `deallocated()`는 아닙니다.

| 브랜치 | 당시 툴체인 | 더하는 것 |
|---|---|---|
| `fip` | Rust 1.99.1 (업스트림과 같음) | 할당 상한: `allocates` 절, `-V alloc-check`, `-V alloc-check-strict`, vstd의 std 명세에 붙은 상한 |
| `fip-beta` | Rust 1.100.0-beta.10 (`beta-2026-11-05`) | `fip`의 전부, 그리고 Rust 1.100, 사용자 정의 할당기와 할당기 상태, 완전한 제자리 함수, `-V fip-lint`, `trusted_only`/`trusted_call` |

Rust 1.100.0이 나오면서 `fip-beta`를 그 버전으로 옮겼고, `fip`을 `fip-beta`로 맞췄습니다. 그래서 이 페이지의
내용은 두 브랜치에 모두 있습니다. 다만 아래 표의 "도입" 열이 `fip` (1.100)인 것은 그 뒤에 `fip`에 더한 것입니다.
나머지는 이 열이 두 층 중 어디서 들어왔는지를 나타냅니다. `fip` (1.100)의 변경 하나는 없앤 것도 있습니다.
할당기를 런타임으로 보고 프로그램이 할당기를 부르는 호출만 세게 되면서, `BoundedAllocator`,
`FipAllocator`/`FipStrictAllocator`, 할당기 상태(`vstd::alloc_heap`), `PreorderAuth`가 `fip`에서 없어졌습니다.
(동결된 `fip-beta`에는 이전 비용 모델이 그대로 있습니다.)

새 검증 기능은 모두 실험적입니다.

## 툴체인: Rust 1.100

`rust-toolchain.toml`과 CI workflow는 Rust 1.100.0을 씁니다. 업스트림은 1.99.1을 씁니다. Verus가 자기 소스
트리에 들고 있는 rustc 부분(`rustc_hir_analysis`, `rustc_hir_typeck`, `rustc_mir_build`)도 같은 버전으로
올렸습니다. (먼저 1.100.0-beta.10으로 올렸고, 그 beta와 1.100.0 사이에 이 부분의 파일은 바뀌지 않았습니다.)

검증 코드에 생기는 차이는 다음과 같습니다.

* **`box` 패턴이 없어졌습니다.** Rust 1.100에서 제거되었습니다. 대신 Verus는 `Box`, `Rc`, `Arc`를 통과하는
  `deref!(p)` 패턴을 받습니다. 뜻은 예전의 `box p`와 같습니다. 예전에 `box_patterns` feature를 켰던 것처럼,
  검증하는 crate에 `deref_patterns` feature를 켭니다. 다른 타입을 통과하는 deref 패턴은 지원하지 않습니다.
* **`core::convert::Infallible`이 이제 `!`의 별칭입니다.** 그래서 Verus는 `Infallible` 타입의 필드가 있는
  데이터 타입을 거부합니다("never-to-any coercion is not allowed in spec mode"). Rust 1.99.1에서는 받았습니다.
  never 타입 `!` 자체는 안정화되었고 명세가 필요 없습니다.
* **`allocator_api`가 일부만 안정화되었습니다.** 안정화되지 않은 부분은 이제 `allocator_ext` feature입니다.
  vstd는 이 feature를 켭니다. 그 부분을 쓰는 crate도 켜야 합니다.
* **`BTreeMap`과 그 반복자는 `A: AllocatorClone`을 요구합니다.** vstd의 명세도 그렇게 적습니다.
* **`[const] Destruct` bound**는 std 1.100이 `Iterator for Range<A>` 등에 붙였습니다. const 문맥 밖에서는
  무시합니다.
* **새 std 항목.** `vstd::std_specs::rust_1_100` 모듈이 Rust 1.100에서 안정화된 std 항목 가운데 Verus가 쓸 수
  있는 것들을 명세합니다. `bool::toggle`, `mem::DropGuard`,
  `UnsafeCell::{as_ref_unchecked, as_mut_unchecked, replace}`, 타입으로서의 `Allocator`, `AllocError`,
  `Layout`과 `Global`, `System`의 `Allocator` impl, `Vec::from_fn`, `Vec::allocator`, `Box::allocator`,
  `Box::new_in`, `Box::take`, `Box::map`, `Rc::map`, `Arc::map`, `Default for Once`입니다. 다루지 않는 것과
  그 이유는 모듈 문서에 있습니다(예: 사전조건으로 적을 수 없는 `mem::conjure_zst`). `alloc::Global`은 더
  이상 `external_body`가 아니어서 검증 코드에서 만들 수 있습니다.

## 새 기능

| 기능 | 쓰는 법 | 도입 | 문서 |
|---|---|---|---|
| 할당 상한 | `exec` 함수나 클로저에 `allocates n`, `-V alloc-check`로 검사 | `fip` | [할당 상한](./reference-allocates.ko.md) |
| 할당 상한이 있으면 unwind 없음 | `-V alloc-check-strict` | `fip` | [할당 상한](./reference-allocates.ko.md)의 `-V alloc-check-strict` 절 |
| 사용자 정의 할당기 | 어떤 할당기든 `Vec<T, A>`, `Box<T, A>` 등. 할당기 호출마다 1이고, 할당기가 스스로 하는 일은 세지 않음 | `fip-beta`. 호출만 세는 것은 `fip` (1.100)부터 | [할당 상한](./reference-allocates.ko.md)의 "사용자 정의 할당기" 절 |
| bound 명세 | 타입 매개변수, `where` 절, impl, struct의 `T: Tr with { .. }` | `fip-beta` | [할당 상한](./reference-allocates.ko.md)의 "bound 명세" 절 |
| 완전한 제자리 함수 (해제 없음) | `#[verifier::fip]` | `fip-beta` | [FIP와 FBIP](./fip-fbip.ko.md), [레퍼런스](./reference-allocates.ko.md) |
| trait 선언의 해제 상한 | trait 메서드 선언에 `deallocates d`(모든 구현의 계약) | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "해제 상한" 절 |
| 함수 값의 상한과 해제 조건 | `call_deallocates(f, args)`, `verus!` 안의 `f.allocations(args)`와 `f.deallocates(args)` | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "콜백, 클로저, trait" 절 |
| 완전한 제자리 클로저 | 클로저 식에 `#[verifier::fip]`, fip 코드에서 `!f.deallocates(x)`로 함수 값 호출 | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 `#[verifier::fip]` 절 |
| 함수 값의 unwind | 클로저의 `no_unwind [when c]`, ghost 코드의 `call_unwinds(f, args)`와 `f.unwinds(args)` | `fip` (1.100) | [Unwinding signature](./reference-unwind-sig.md) |
| 자체 API의 할당기 | 함수와 `assume_specification`의 `encapsulates alloc(a, d)` | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "자체 API의 할당기" 절 |
| 해제 상한 | `deallocates d`, `deallocates_when(d, c)`, `allocates_when(a, c)`, `deallocated()`, `call_deallocations`; 횟수 `call_allocations`와 (이제 `bool`인) `call_allocates`; `vstd::alloc_check::drop_deallocations`와 vstd의 std 명세가 적는 해제 횟수; 암묵적 drop도 셈(컴파일된 프로그램과 대조); 클로저의 `deallocates` | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "해제 상한" 절 |
| 상수 스택 공간 | `become`과 함께 `#[verifier::fip(strict)]` | `fip-beta` | [FIP와 FBIP](./fip-fbip.ko.md), [레퍼런스](./reference-allocates.ko.md) |
| fip 코드의 제네릭 연산자 호출 | `T: FipAdd`, `T: FipOrd` 등 (`core`의 연산자 trait마다 `FbipOp`, `FipOp`, `FipStrictOp`) | `fip-beta` | [할당 상한](./reference-allocates.ko.md)의 "연산자 trait" 절 |
| fip 코드의 제네릭 `clone`과 slice 복사 | `T: FipClone` 등 (`Clone`에 대한 같은 세 단계), `<[T]>::to_vec`, `Box::<[T]>::from(&[T])`, `Vec::<T>::from(&[T])`, 파생 `clone`은 필드에 따라 `allocates 0`과 fip/strict | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "연산자 trait" 절 |
| fip 코드의 변환 | `U: FipFrom<T>`, `T: FipInto<U>` 등, `x.into()`를 `U::from(x)`로 검사 | `fip` (1.100) | [할당 상한](./reference-allocates.ko.md)의 "연산자 trait" 절 |
| 스택 증가 린터 | `-V fip-lint`, `-V fip-lint=fix` | `fip-beta` | [FIP와 FBIP](./fip-fbip.ko.md)의 "도구" 절 |
| 안전 조건을 명세할 수 없는 호출 | `#[verifier::trusted_only]`, `#[verifier::trusted_call]` | `fip-beta` | [Attributes](./reference-attributes.md#verifiertrusted_only-and-verifiertrusted_call) (영어) |
| solver가 막힌 proof obligation 찾기 | `-V triage` | `fip` (1.100) | [assert ... by(tactic)](./reference-assert-by-tactic.ko.md)의 `-V triage` 절 |
| tactic script (검사되는 증명 코드로 펼쳐짐) | `assert(P) by(tactic) { split(); intro(); cases(e); induct(n); induct(t); unfold(f, k); unfold(f); split(); apply(L(a)); inst(..); smt(..); show(); .. }` | `fip` (1.100) | [assert ... by(tactic)](./reference-assert-by-tactic.ko.md) |
| 증명을 따로, 자기 rlimit이나 solver로 검사 | `by(tactic)` script 안의 `isolate()`, `isolate(rlimit = N, backend = cvc5)`. `ensures` 절의 `#![verifier::tactic(isolate(..))]`, 함수의 `#[verifier::tactic(isolate(..))]` | `fip` (1.100) | [assert ... by(tactic)](./reference-assert-by-tactic.ko.md)의 `isolate` 절 |
| rlimit과 `isolate`를 소스 밖에 두고, hash로 코드에 묶기 | `.verus-hints` 파일 (`-V hints=<path>`, `-V hints-locked`) | `fip` (1.100) | [assert ... by(tactic)](./reference-assert-by-tactic.ko.md)의 `.verus-hints` 절 |

이 기능들을 위한 새 vstd 항목은 `vstd::alloc_check`(`AllocFreeDrop`, `NoDeallocDrop` 같은 marker trait, 그리고
`FipAdd`, `FipOrd` 같은 연산자 marker)와 `vstd::tactic`(`by(tactic)` script의 `induct` step이 부르는
`lemma_induct_nat`, `lemma_induct_int_from`)에 있습니다.

tactic 관련 기능을 예제를 따라 한 단계씩 익히려면 [따라 하기](./tutorial-tactics.ko.md)를 보세요. 그 코드는
시험이 검증하는 `examples/guide/tactics_tutorial.rs`와 `tactics_tutorial_errors.rs`에 있습니다.

## 새 옵션 없이도 적용되는 변경

새 검사는 해당 옵션(`-V alloc-check`, `-V alloc-check-strict`, `-V fip-lint`)을 줄 때만 돕니다. 다음은 모든
실행에 적용됩니다.

* **새 구문.** `allocates` 절은 언제나 파싱해서 보관합니다. `-V alloc-check`가 없으면 검사하지 않고, 그 상한을
  가정하지도 않습니다.
* **`trusted_only` 함수.** `#[verifier::trusted_only]`가 붙은 함수는 `#[verifier::trusted_call]` 블록 안에서만
  부를 수 있고, 값으로 쓸 수 없습니다. vstd는 `Allocator::{deallocate, grow, grow_zeroed, shrink}`(와 그
  구현)와 `UnsafeCell::{as_ref_unchecked, as_mut_unchecked, replace}`에 이 표시를 붙입니다.
* **`--no-cheating`**은 검증하는 crate 안의 `#[verifier::trusted_call]`을 거부합니다. 또, Verus가 검증하는 trait
  가운데 proof나 exec 함수가 있는 trait의 impl을 Verus가 검증하지 않는 경우(`verus!` 밖, `#[verifier::external]`,
  또는 Verus가 검증하지 않는 crate)에도 거부합니다. trait을 통한 호출은 그런 impl에 대해 trait의 명세를 검사 없이
  쓰기 때문입니다(`fn lem() ensures false;`로 `ensures false`가 검증됐습니다. upstream에서도). 같은 이유로,
  `external_trait_extension`의 `impl TSpecImpl for S`(vstd의 `PartialEqSpecImpl`, `IteratorSpecImpl` 등)도 `S`의
  해당 trait impl을 Verus가 검증하지 않으면(`verus!` 밖, 또는 `#[derive(PartialEq)]` 같은 derive) 거부하고,
  `verus!` 밖의 `Structural` impl도 거부합니다(`verus!` 안에 두면 검사합니다). `obeys_eq_spec`이 `true`이고
  `eq_spec`이 `spec_eq(self, other)`인, `Structural` 타입에 대한 명세(`#[derive(StructuralEq)]`가 만드는 것)는
  괜찮습니다.
* `Structural` impl은 impl 자신의 타입에서 `Self: PartialEq<Self>`가 성립하고, 그것이 built-in derive여야 합니다
  (where 절의 `T: Structural`은 `T: PartialEq`를 줍니다. 그런 bound가 없는 generic impl, 즉
  `unsafe impl<T> Structural for S<T>`는 거부합니다). 그러면 coherence가, 그 impl이 덮는 인스턴스의 `==`에 쓰일 수 있는
  다른 `PartialEq` impl을 모두 막습니다. 예전에는 derive를 `S<!>`에서만 확인했고, 그 뒤에는 손으로 쓴 impl을 정규화하지
  않은 머리로 찾았습니다. 그래서 `PhantomData<NotEq>` 필드가 있으면 `unsafe impl Structural for S<NotEq>` 옆에
  `S<NotEq>`, `&S<NotEq>`, `Box<S<NotEq>>`(`Box<S<NotEq>>` 필드를 가진 `Structural` 구조체를 거쳐서), projection
  `<u8 as Tr>::A`에 손으로 쓴 `PartialEq`를 두어 `ensures false`가 `--no-cheating`에서도 검증되었고, 그 `eq`의 할당이
  `-V alloc-check`에 보이지 않았습니다. 서로 다른 인스턴스 사이의 impl(`impl PartialEq<S<u16>> for S<u8>`)이나
  `Structural` impl이 덮지 않는 인스턴스의 impl은 괜찮습니다. upstream이 `S<!>`에서 하던 `StructuralPartialEq` marker
  검사는 뺐습니다(위 규칙이 같은 것을 확인합니다). 그 검사는 const generic 타입에서 rustc ICE를 냈고, `!`가 만족하지
  않는 bound를 가진 타입을 거부했습니다.
* `specialization`이나 `min_specialization`을 켠 crate에서는 `Structural`을 구현할 수 없습니다. 손으로 쓴
  `default impl<T> PartialEq for S<T>`가 derive된 impl의 부모가 되어 다른 `ne`를 줄 수 있었고, `!=`로 `ensures false`가
  검증되었습니다.
* `--no-cheating`에서 derive 모양의 `PartialEqSpecImpl`(`obeys_eq_spec`이 `true`, `eq_spec`이 `spec_eq(self, other)`)은
  `Rhs`가 `Self`일 때만 검증되지 않은 `PartialEq`에 대해 받아들입니다. `impl PartialEqSpecImpl<&S> for S`와 손으로 쓴
  `impl PartialEq<&S> for S`로 `ensures false`가 검증되었습니다.
* trait 메서드 impl을 함수 값(`FnDef`)으로 쓸 때 Verus가 내는 requires/ensures 공리는 impl의 bound로 가드하고, 표현할 수
  없는 impl의 bound(auto trait)가 있으면 내지 않습니다(메서드 자신의 bound는 모든 impl이 같이 가지므로 세지 않습니다). upstream은 가드 없이 냅니다. 그래서
  `impl<T: Copy> Tr for T { fn m(..) ensures r == 1 }`과 `impl Tr for S { fn m(..) ensures r == 2 }`(`S`는 `Copy`가 아님)가 있으면
  blanket impl의 공리가 `<S as Tr>::m`도 기술했고, 그것을 함수 값으로 넘겨 `ensures false`가 `--no-cheating`에서도
  검증되었습니다.
* `verus!` 안의 type alias는 Verus의 항목이므로, 그 안의 익명 상수(배열 길이 등)도 다른 항목처럼 mode 검사를 받습니다.
  `verus!`는 컴파일할 때 그 안의 ghost 코드를 지우므로, `type F = <[(); { let mut n = 1; proof { n = 2; } n }] as Pick>::T;`가
  검증할 때와 컴파일할 때 다른 타입이 되어 `ensures false`가 검증되었습니다(`--no-cheating`, `-V alloc-check`에서도).
* `Structural`은 dyn-incompatible입니다(연관 상수가 있음). 예전에는 `trait Tr: Structural {}`이면 검사할 impl 없이
  `dyn Tr: Structural`이 되어, 손으로 쓴 `impl PartialEq for dyn Tr`로 `ensures false`가 검증되었습니다(`&dyn Tr`
  필드나 다른 crate를 거쳐서도).
* `Structural` impl은 각 필드가 impl 자신의 타입에서 `Structural`이어야 합니다(`Box<T>`, `Rc<T>`, `Arc<T>`는
  `Option<Box<Node>>`처럼 `Option`, `Result`, 튜플, 배열, `&` 아래에 있어도 `T`로 보고(그 밖의 타입은 그대로 검사하므로
  `W<Box<L>>`에는 `W<Box<L>>: Structural`이 필요합니다), `PhantomData`는 괜찮습니다)(`verus!` 안에 손으로 쓴
  `unsafe impl Structural`이, `PartialEq`가 `false`를 돌려주는 필드를 가지거나, 손으로 쓴
  `impl PartialEq for S<NotEq>` 옆의 `S<NotEq>`에 대한 것이면, exec `==`가 SMT 등식이 되어 `ensures false`가
  검증됐습니다. upstream에서도). 이런
  검증되지 않은 impl은 proof나 exec 함수, const, 또는 trait에서 trait bound가 있는 연관 타입(그 값의 사전을
  넘겨줍니다)을 직접 정의할 때 거부합니다(trait의 기본 본문은 검증되었습니다). Verus가 검증하지 않은 의존 crate의
  impl에도 적용됩니다.
  `verus!` 안의 trait impl이 정의하는 proof·exec 함수는 모두 Verus가 검증하는 함수여야 합니다
  (`#[verifier::external]`이면 안 되고, 메서드 이름의 `broadcast group`처럼 다른 것으로 바뀐 항목도 안 됩니다).
* **ghost 코드가 정하는 exec 타입.** Verus는 crate를 검증할 때는 ghost 코드와 함께, 컴파일할 때는 ghost 코드
  없이 타입 검사합니다. exec 코드의 타입을 ghost 코드만 정하면(예: `proof` 블록이 `u64`로 쓰는 정수 리터럴)
  컴파일된 프로그램은 다른 타입(`i32`)을 얻고, 검증되지 않은 코드를 실행합니다(업스트림 이슈 #3172). 이제
  컴파일 run이 exec 코드의 타입, 무엇을 어떤 타입 인자로 부르는지, 리터럴을 검증된 프로그램과 비교하고, 다르면
  오류를 냅니다. [Ghost erasure](./erasure.md#exec-types-must-not-depend-on-ghost-code)를 보세요.
* **`-V fip-lint=fix`**는 crate의 일부만 검증하는 옵션(`--no-verify`, `--verify-module`, `--verify-function`,
  `--no-lifetime` 등)과 함께 쓸 수 없습니다. 재작성은 crate 전체가 여전히 검증될 때만 남기 때문입니다.
* **Verus가 모델링할 수 없는 trait impl.** Verus의 모델에는 `Send`, `Sync`, `Unpin` bound와 higher-ranked
  lifetime(`for<'a> ..`. `C: Tr<&u8>`나 `F: Fn(&u8)`처럼 lifetime을 생략한 것도 포함)이 없습니다. 이런 bound가 있거나
  header의 타입에 이런 lifetime이 있는 trait impl은 모델에서 Rust보다 더 많은 타입에 적용됩니다. 그래서 rustc가 그것
  하나로만 갈라 두는 impl 둘이 모델에서는 겹치고, `ensures false`가 검증됐습니다(upstream에서도). 그래서:
  * Verus가 쓰는 자리(`verus!` 안, 또는 `assume_specification`이 만드는 impl)의 이런 impl은 오류입니다. Verus 밖에
    두려면 `#[verifier::external]`을 붙이세요. 사용자 impl의 `F: Fn(&T) -> R`도 여기에 해당합니다(그래서 upstream
    예제 `examples/iterators/map_and_filter.rs`는 실패가 기대값입니다).
  * `verus!` 밖(또는 Verus가 검증하지 않는 crate)의 이런 impl은 모델이 쓰지 않지만, trait 충돌 검사는 여전히 봅니다.
    그래서 모델에서 그것과 겹치는 impl은 그대로 보고됩니다. `F: Unpin`을 요구하는 std의 `&mut F`와 `Box<F>`의
    `Future` impl도 여기에 해당합니다.
  * 예외: std의 impl과 vstd 자체 impl은 `Fn`에 대한 higher-ranked bound를 가질 수 있습니다. 예를 들어 `Filter`의
    `P: FnMut(&I::Item) -> bool`입니다. 이것과 겹칠 사용자 impl은 rustc가 보고합니다.
  * broadcast lemma(`broadcast proof fn`)도 이런 bound를 가질 수 없습니다. 그 공리는 모델에서 bound를 채우는 모든
    타입에 쓰이기 때문입니다.
  * higher-ranked lifetime을 가진 `dyn` 타입(`dyn for<'a> Tr<&'a u8>`)은 지원하지 않습니다. 모델이
    `dyn Tr<&'static u8>`과 구별하지 못하기 때문입니다.
  * specialization은 지원하지 않습니다. crate의 trait impl은 `default`이거나 `default` 항목을 가질 수 없습니다
    (`#![feature(specialization)]`).
  * trait의 연관 타입에 붙은 `Send`, `Sync`, `Unpin`(또는 `for<'a>`가 있는) where 절(`type X: Val where Self: Send;`)은
    지원하지 않습니다. 그런 where 절이 있는 가져온 impl은 모델이 쓰지 않습니다(`where Self: 'a` 같은 outlives 절은
    괜찮습니다).
  * coinductive trait(`#[rustc_coinductive]`)은 지원하지 않습니다. impl의 bound가 그 impl 자신을 가정할 수 있기
    때문입니다.
  * `verus!`가 `external_trait_extension`의 blanket impl에 붙이는 `#[verus::internal(external_trait_blanket)]`을
    다른 impl에 쓰면 거부합니다(그 항목들은 검증되지 않았습니다).
* rustc가 where 절로 충족시키는 trait bound를 거친 재귀를 종료 검사가 보지 못했습니다(`ensures false`가
  검증됐습니다. upstream에서도).
  * supertrait이 다른 impl의 bound를 거쳐 그 impl 자신으로 충족되는 trait impl(`trait Sub: Tr`,
    `impl<C: Sub> Tr for C`, `impl Sub for W`)은 오류입니다(그렇게 닿는 trait에 항목이 없어도 마찬가지입니다.
    `trait Shape: ShapeClone`과 `impl<T: Shape + Clone> ShapeClone for T`를 쓰는 "clone box" 관용구도 거부됩니다).
  * trait 메서드 구현은 trait의 그 메서드 선언(과 그것이 함축하는 것)에도 impl에도 없는 trait where 절을 가질 수
    없습니다(정규화한 뒤 비교합니다). 자기 `requires`를 가질 수 없는 것과 같습니다(Rust는 impl이 함축하는 where
    절을 허용하는데, 그러면 메서드가 그 사전을 impl 자신으로 만듭니다).
  * impl이나 trait의 함수에서 rustc가 그 함수 자신의 where 절(`proof fn lem() where Self: Tr`)로 충족시키고
    impl이나 trait은 주지 않는 bound는, 그 where 절을 빼고 다시 고릅니다. impl이 골라지면 그것이 필요한 호출은
    그 impl에 의존하고, 그 impl이 `verus!` 안에 있으면 `Self::lem()`은 그 impl의 `lem` 호출이 됩니다.
  * coinductive인 외부 trait(`external_trait_specification`)도 로컬 trait처럼 거부합니다. auto trait과
    sizedness trait은 예외입니다.

  그 밖의 함수 bound에는 영향이 없습니다. Verus에 선언되지 않은 trait에 대한 bound를 가진 trait impl은 이미
  오류였습니다.
* **`no_unwind when true`**는 [참조 문서](./reference-unwind-sig.md)대로 `no_unwind`입니다. 그래서
  `-V alloc-check-strict`가 받아들입니다.
* **부동소수점(브랜치 `fip+float`, 진행 중).**
  - Bool 값 ieee 연산이 기본 인코딩에서 bit 패턴으로 정의됩니다(분류, `ieee_eq`, `ieee_lt` 등, 그리고 실수의 spec
    `<`, `<=`, `>`, `>=`). 이 정의는 `by(bit_vector)`와 맞는지 확인합니다.
  - `f32_to_bits`, `f64_to_bits`를 `by(bit_vector)` 안에서 쓸 수 있습니다.
  - vstd에 `bits_eq`와 `same_value`가 생겼습니다.
  - `f32`, `f64` 상수 패턴을 받고, Rust처럼 IEEE `==`로 맞춥니다.
  - `ieee_neg`는 두 인코딩에서 모두 부호 bit를 뒤집습니다(NaN도). exec `-x`를 지원합니다.
  - vstd의 `float_exec`가 exec 연산을 명세합니다. 산술은 `same_value`까지, 비교와 부호 반전은 정확히, `as` 변환
    (정수로는 포화), `to_bits`, `abs`, `max`, `floor` 같은 메서드.
  - `f16`에도 이것이 모두 있습니다.
  - bfloat16(`core::num::f16b`)은 bit와 `f32`로의 정확한 넓힘으로 명세합니다.
  - `vstd::float_model`: 이진 형식의 일반 모델(`GenericFloat<E, M>`, 반올림 방식, `sqrt`를 포함한 연산, IEEE의
    가장 가까운 값 반올림과 모든 bit 패턴에서의 `sqrt` 같은 증명된 정리, builtin 연산과 실행 `sqrt`를 잇는
    opt-in 공리)([부동소수점](./reference-float.ko.md) 참고).
* **`core` 함수의 명세**는 `-V alloc-check`에서, 그 함수가 할당기에 닿을 수 없으면(타입 매개변수가 없고,
  시그니처가 평범하며, foreign이 아님) 기본으로 할당도 해제도 세지 않습니다([`core` 함수의
  명세](./reference-allocates.ko.md#core-함수의-명세) 참고).
* **Z3는 upstream의 4.16.0이 아니라 5.4.2입니다.** Z3 4.16.0은 bit-blasting 경로에서 부동소수점에 틀린 값을
  증명합니다. `by(bit_vector)`에서 symbolic `x: f32`에 대해 `x == 0.5f32 ==> x as real == 2real`이, symbolic
  `r: real`에 대해 `r as f32 == 0.75f32 ==> r == 0.75real`이 증명되었고, `fp.fma`와 `fp.rem`도 틀립니다. Z3 5.4.2는
  맞는 값을 냅니다. 그래서 fork는 5.4.2를 고정합니다. (4.16.0을 고정했던 동안에는 `bit_vector`에서 float의
  `as real`과, literal이 아닌 `real`을 float으로 바꾸는 것을 거부했습니다.)
  - 자원 계산이 다릅니다. 같은 질의에 5.x는 rlimit을 중앙값으로 약 1.2배 씁니다. rlimit에 가까운 증명은 더 큰
    rlimit이 필요할 수 있습니다.
  - 4.16.0이 찾던 증명 중 일부는 5.x에서 힌트가 더 필요했습니다. vstd, 시험, 예제의 것에는 넣었습니다.
* **float와 target.** float 명세는 연산마다 따로 반올림하는 IEEE 754 산술을 가정합니다. 검증하는 crate에 float
  타입(`f16`, `f32`, `f64`)이 있으면(Verus 코드 어디든, 명세에만 있어도) Verus가 rustc의 target, 켜진 target
  feature, cfg 집합을 읽고 crate마다 한 번 알립니다.
  - SSE2가 없고 soft-float도 아닌 x86, x86-64(i586 target들, 또는 `-C target-feature=-sse2`)는 오류입니다. 여기서는
    x87 FPU가 float을 계산합니다. Rust의 platform support 문서는 이 floating point가 IEEE 754를 따르지 않는다고
    적습니다("in particular when it comes to rounding and NaN payload bits").
  - rustc가 `cfg(target_has_reliable_f16)`와 `cfg(target_has_reliable_f16_math)`를 둘 다 켜지 않은 target의 `f16`은
    오류입니다(브랜치 `fip+float`).
  - PowerPC SPE, m68k, 단정밀도 FPU가 있는 Xtensa, FPU가 있는 C-SKY, Hexagon, AMD GPU(모두 tier 3)는 경고입니다.
    이들의 floating point는 확인하지 않았습니다.

  두 가지 차이는 문서로만 적습니다. r6 이전 MIPS의 legacy NaN 인코딩(명세는 연산이 만드는 NaN의 bit를 약속하지
  않습니다)과, float을 x87 register로 반환해서 NaN의 payload가 바뀔 수 있는 i686의 C ABI(`extern "C"` 함수.
  Rust ABI 함수는 해당하지 않습니다)입니다. vstd 자신(그리고 `--is-core`)은 검사하지 않아서 어느 target으로도
  빌드할 수 있습니다. `-V float-target-test=<facts>`는 Verus 시험용으로, 지어낸 target에 대해서도 검사합니다.
* **vstd.** 위의 모듈 말고도, std 명세에 `allocates` 상한이 붙었습니다. `vstd::std_specs::ptr`는
  `ptr::NonNull`을 명세합니다. 기준 커밋 시점에 병합되지 않았던 업스트림 pull request #3258에서 가져왔습니다.
* **ghost 코드의 접미사 없는 소수 literal.** `1.5`처럼 타입(`real`, `f32`, `f64`)을 타입 추론으로 정하는
  literal을 이제 이런 형태로도 쓸 수 있습니다. 부호를 붙인 형태(`let a: f32 = -1.5;`, 괄호를 친 `-(1.5)`와
  `-(-1.5)`도. 부호가 literal에 들어가므로 `-0.0`은 음의 0입니다), `==`와 `!=`(`x == -1.5`. 두 피연산자가
  한 타입입니다), `<`, `<=`, `>`, `>=`의 왼쪽(`2.5 > x`는 `x < 2.5`입니다), `+`, `-`, `*`, `/`의
  왼쪽(`2.0 * x`. 두 피연산자가 한 타입이고 순서도 그대로여서, `2.0 + x`는 `x + 2.0f32`가 아니라
  `2.0f32 + x`입니다), 연쇄 비교(`0.0 <= r < 1.0`. 모든 원소가 한 타입입니다). 예전에는 이 형태들을 모두
  타입 추론이 거부했습니다(E0282, E0283). 그래서 받아들여지던 프로그램의 뜻은 바뀌지 않습니다. 다른 곳에서
  타입을 정해 주지 않으면 여전히 접미사가 필요합니다(`1.5 == 1.5`, `1.5 + 2.5 == 4.0`). (업스트림에도
  제안합니다.)

## 도구와 테스트

* **verita**에 `use_verus_repo` 키가 생겼습니다. 이 키가 있는 프로젝트는 `git_url` 대신 테스트하는 Verus
  저장소에서 가져옵니다. `run_configuration_all.toml`은 vstd에 이 키를 씁니다. vstd의 소스는 검증기와 맞아야
  하기 때문입니다.
* **rust_verify_test**는 `target-verus`를 실행된 경로 그대로의 테스트 바이너리 옆에서 찾습니다. 그래서
  `source/target`이 심볼릭 링크여도 테스트가 돕니다. cargo 1.100의 빌드 디렉터리 구조에서도 테스트 바이너리를
  찾습니다.
* **`alloc_check_runtime`** 테스트 스위트는 검증된 프로그램을 호출 횟수를 세는 `#[global_allocator]`로 여러
  최적화 수준에서 실행합니다. 그리고 실제 할당기 호출을 검증된 상한과 비교합니다.
* **포매터와 편집기.** 이 fork가 더한 구문(`allocates` 절, bound 명세 `T: Tr with { .. }`, Verus 코드 안의
  `become`)은 [verusfmt](https://github.com/newsniper-org/verusfmt)와
  [verus-analyzer](https://github.com/newsniper-org/verus-analyzer)의 fork의 `fip` 브랜치가 파싱합니다.
  두 도구의 배포판은 이 구문을 구문 오류로 보고합니다. (vstd는 그 verusfmt로 포맷합니다.)

## 바뀌지 않은 것

* **SMT 쪽.** solver는 업스트림이 고정한 4.16.0이 아니라 Z3 5.4.2입니다(위 참고). SMT 질의로의 인코딩을 맡는 `air`는
  업스트림과 같은 방식으로 질의를 만듭니다. 다만 두 가지가 더해졌습니다.
  - `-V triage`는 진단 검사를 별도 solver 프로세스에서 돌립니다.
  - `isolate(..)`는 질의를 부분으로 나눠 검사합니다. 이 검사가 신뢰해야 할 대상에 새로 들어간 유일한 것입니다([assert ... by(tactic)](./reference-assert-by-tactic.ko.md)의 `isolate` 절). `backend = cvc5`인 부분(소스에서, 또는 `.verus-hints`에서)은 Z3로 실행해도(`-V cvc5-smtlib`) cvc5만 증명합니다. 그래서 그 부분에서는 `-V cvc5`로 실행할 때처럼 cvc5를 신뢰하게 됩니다. (`-V cvc5` 실행에서 `backend = z3`인 부분은 마찬가지로 Z3를 신뢰합니다.)
* **명령줄 옵션.** 업스트림 옵션 가운데 없어지거나 뜻이 바뀐 것은 없습니다. fork는 옵션을 더하기만 합니다.

이 저장소의 테스트 밖에 있는 코드에서 업스트림과 fork를 비교해 본 적은 아직 없습니다.
