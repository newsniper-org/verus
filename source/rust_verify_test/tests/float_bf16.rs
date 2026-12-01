#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork (fip+float): bfloat16 is `core::num::f16b` (unstable feature `f16b`), specified in
// vstd::std_specs::bfloat by its bits and its exact widening to f32. These tests only verify (no
// code is run: `target_has_reliable_f16b` is false on x86_64).

test_verify_one_file_with_options! {
    #[test] f16b_bits_and_comparisons ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::std_specs::bfloat::*;
        use core::num::f16b;
        verus! {
        fn bits(v: u16) {
            let x = f16b::from_bits(v);
            let b = x.to_bits();
            assert(b == v);
            assert(f16b::from_bits(v).to_bits() == v);
        }
        fn compare() {
            let one = f16b::from_bits(0x3f80);
            let two = f16b::from_bits(0x4000);
            let l = one < two;
            assert(l);
            let g = one >= two;
            assert(!g);
            let pz = f16b::from_bits(0);
            let nz = f16b::from_bits(0x8000);
            let e = pz == nz;
            assert(e);
            let n = pz != nz;
            assert(!n);
            assert(pz.to_bits_spec() != nz.to_bits_spec());
            let nan = f16b::from_bits(0x7fc0);
            let s = nan == nan;
            assert(!s);
            let o = nan.partial_cmp(&one);
            assert(o.is_none());
        }
        fn widen(x: f16b) -> (r: f32)
            ensures
                f32_to_bits(r) as int == x.to_bits_spec() as int * 0x10000,
        {
            f32::from(x)
        }
        fn widen_into() {
            let one = f16b::from_bits(0x3f80);
            let w: f32 = one.into();
            assert(w == 1.0f32);
        }
        fn misc(x: f16b) {
            let c = x.clone();
            assert(c == x);
            let d = f16b::default();
            assert(d.to_bits_spec() == 0);
        }
        proof fn lemmas(a: f16b, b: f16b) {
            lemma_f16b_widen_classification(a);
            lemma_f16b_widen_eq(a, b);
            lemma_f16b_bits_eq(a, b);
            assert(a.is_nan_spec() == f16b_to_f32(a).ieee_is_nan());
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16b_alloc_check ["no-auto-import-verus_builtin", "-V alloc-check"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use core::num::f16b;
        verus! {
        fn cmp(a: f16b, b: f16b) -> (r: bool)
            allocates 0
        {
            let w: f32 = a.into();
            (a < b || a == b) && w == w
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] f16b_fails ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::float::*;
        use vstd::std_specs::bfloat::*;
        use core::num::f16b;
        verus! {
        // IEEE `==`, not bit equality: a NaN is not equal to itself
        fn nan_eq(x: f16b)
            requires
                x.is_nan_spec(),
        {
            let s = x == x;
            assert(s); // FAILS
        }
        // and the two zeros are equal
        fn zeros() {
            let e = f16b::from_bits(0) == f16b::from_bits(0x8000);
            assert(!e); // FAILS
        }
        fn sentinel(a: f16b, b: f16b)
            ensures
                false, // FAILS
        {
            let l = a < b;
            let e = a == b;
            let n = a != b;
            let o = a.partial_cmp(&b);
            let w = f32::from(a);
            let t = a.to_bits();
            let f = f16b::from_bits(t);
        }
        }
    } => Err(err) => assert_fails(err, 3)
}

// `!=`, `<`, `<=`, `>` and `>=` are provided methods of the traits, with no implementation to
// resolve to: vstd's (closed) marker impls `FipPartialEq`/`FipPartialOrd` for `f16b` cover them,
// as a bound `where f16b: FipPartialOrd` would
test_verify_one_file_with_options! {
    #[test] f16b_fip ["no-auto-import-verus_builtin", "-V alloc-check"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16b))]
        use vstd::prelude::*;
        use vstd::std_specs::bfloat::*;
        use core::num::f16b;
        verus! {
        // `==` and `partial_cmp` have specifications
        #[verifier::fip]
        fn eq(a: f16b, b: f16b) -> bool {
            a == b
        }
        #[verifier::fip]
        fn lt(a: f16b, b: f16b) -> (r: bool)
            ensures r == f16b_to_f32(a).ieee_lt(f16b_to_f32(b))
        {
            a < b
        }
        #[verifier::fip]
        fn others(a: f16b, b: f16b) -> (r: bool)
            ensures r == (!f16b_to_f32(a).ieee_eq(f16b_to_f32(b)) && f16b_to_f32(a).ieee_le(f16b_to_f32(b)))
        {
            let n = a != b;
            let le = a <= b;
            let _g = a > b;
            let _ge = a >= b;
            n && le
        }
        fn counted(a: f16b, b: f16b) -> bool
            allocates 0
            deallocates 0
        {
            a < b || a != b
        }
        }
    } => Ok(())
}
