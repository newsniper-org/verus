#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

const STRUCTS: &str = verus_code_str! {
    #[derive(PartialEq, Eq, Structural)]
    struct Car {
        four_doors: bool,
        passengers: u64,
    }

    #[derive(PartialEq, Eq, Structural)]
    enum Vehicle {
        Car(Car),
        Train(bool),
    }
};

test_verify_one_file! {
    #[test] test_structural_eq STRUCTS.to_string() + verus_code_str! {
        fn test_structural_eq(passengers: u64) {
            let c1 = Car { passengers, four_doors: true };
            let c2 = Car { passengers, four_doors: false };
            let c3 = Car { passengers, four_doors: true };

            assert(c1 == c3);
            assert(c1 != c2);

            let t = Vehicle::Train(true);
            let ca = Vehicle::Car(c1);

            assert(t != ca);
            assert(t == ca); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_not_structural_generic verus_code! {
        #[derive(PartialEq, Eq, Structural)]
        struct Thing<V> {
            v: V,
        }

        #[derive(Eq, Structural)]
        struct Other { }

        impl std::cmp::PartialEq for Other {
            fn eq(&self, other: &Self) -> bool { false }
        }

        fn test_not_structural(passengers: u64) {
            let v1 = Thing { v: true };
            let v2 = Thing { v: true };
            assert(v1 == v2);
        }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` requires a built-in derived `PartialEq` implementation")
}

test_verify_one_file! {
    #[test] test_not_structural_fields verus_code! {
        #[derive(PartialEq, Eq)]
        struct Other { }

        #[derive(PartialEq, Eq, Structural)]
        struct Thing {
            o: Other,
        }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` requires each field to be `Structural` (this one has type `Other`)")
}

test_verify_one_file! {
    #[test] test_structural_ghost_field verus_code! {
        #[derive(PartialEq, Structural)]
        struct S { ghost g: bool }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` types cannot have ghost or tracked fields")
}

test_verify_one_file_with_options! {
    #[test] test_structural_spoofed_derived_partial_eq ["no-auto-import-verus_builtin"] => code_str! {
        #![feature(structural_match)]
        use vstd::prelude::*;
    }.to_string() + verus_code_str! {
        #[derive(Structural)]
        struct T(u8);

        #[automatically_derived]
        impl core::marker::StructuralPartialEq for T {}

        impl vstd::std_specs::cmp::PartialEqSpecImpl for T {
            open spec fn obeys_eq_spec() -> bool { false }
            open spec fn eq_spec(&self, other: &T) -> bool { false }
        }

        #[automatically_derived]
        impl PartialEq for T {
            fn eq(&self, other: &T) -> bool { false }
        }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` requires a built-in derived `PartialEq` implementation")
}

test_verify_one_file! {
    #[test] test_structural_enum_with_values verus_code! {
        #[derive(PartialEq, Structural)]
        pub enum ValueStatus {
          Valid = 0,
          Invalid = 1,
        }
    } => Ok(())
}

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/178
    #[test] test_result_is_structural verus_code! {
        use vstd::prelude::*;

        fn eq_generic<T: PartialEq + Structural>(a: &T, b: &T) -> (r: bool)
            ensures r == (a == b),
        {
            a == b
        }

        fn test_result(a: Result<u32, u32>, b: Result<u32, u32>) {
            let r = eq_generic(&a, &b);
            assert(r == (a == b));
        }
    } => Ok(())
}

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/178
    #[test] test_tuple_is_structural verus_code! {
        use vstd::prelude::*;

        fn eq_generic<T: PartialEq + Structural>(a: &T, b: &T) -> (r: bool)
            ensures r == (a == b),
        {
            a == b
        }

        fn test_tuple(a: (u32, bool), b: (u32, bool)) {
            let r = eq_generic(&a, &b);
            assert(r == (a == b));
        }
    } => Ok(())
}

test_verify_one_file! {
    // https://github.com/verus-lang/verus/issues/178
    #[test] test_array_is_structural verus_code! {
        use vstd::prelude::*;

        fn eq_generic<T: PartialEq + Structural>(a: &T, b: &T) -> (r: bool)
            ensures r == (a == b),
        {
            a == b
        }

        fn test_array(a: [u32; 3], b: [u32; 3]) {
            let r = eq_generic(&a, &b);
            assert(r == (a == b));
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_structural_trait_bound ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::prelude::*;

        // Structural required for Rust eq to connect to SMT ==
        pub struct VecMap<Key,Value>
        where Key: View + Eq + Structural
        {
            v: Vec<(Key,Value)>
        }

        impl<Key,Value> VecMap<Key,Value>
        where Key: View + Eq + Structural
        {
            pub fn get<'a>(&'a self, k: &Key) -> (result: Option<&'a Value>)
            {
                let mut i: usize = 0;
                while i < self.v.len()
                {
                    if &self.v[i].0 == k {
                        return Some(&self.v[i].1)
                    }
                }
                None
            }
        }

    } => Ok(())
}

test_verify_one_file! {
    // a field type that is a projection, which normalizes to a `Structural` type
    #[test] structural_projection_field_ok verus_code! {
        use vstd::prelude::*;
        pub trait Config { type Id; }
        pub struct Prod;
        impl Config for Prod { type Id = u64; }
        #[derive(PartialEq, Eq, Structural)]
        pub struct S { pub id: <Prod as Config>::Id }
        fn eq() -> (r: bool) ensures r { S { id: 3 } == S { id: 3 } }
    } => Ok(())
}

test_verify_one_file! {
    // `Box<T>` is compared by its `T`, and `PhantomData`s are all equal
    #[test] structural_box_and_phantom_fields_ok verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq, Eq)]
        pub enum List { Nil, Cons(u64, Box<List>) }
        unsafe impl Structural for List {}
        #[derive(PartialEq, Eq)]
        pub struct Id<T> { pub i: u64, pub _m: core::marker::PhantomData<T> }
        unsafe impl<T: PartialEq> Structural for Id<T> {}
        fn eq() -> (r: bool) ensures r { List::Nil == List::Nil }
    } => Ok(())
}

test_verify_one_file_with_options! {
    // with `specialization`, a hand-written `default` impl can be the parent of the derived
    // `PartialEq`, whose `ne` it then provides: `!=` verified `ensures false`
    #[test] test_structural_specialization_rejected ["no-auto-import-verus_builtin"] => code_str! {
        #![feature(specialization)]
        #![allow(incomplete_features)]
        use vstd::prelude::*;
    }.to_string() + verus_code_str! {
        #[derive(PartialEq)]
        pub struct S<T> { pub x: T }
        unsafe impl<T: Structural> Structural for S<T> {}
        pub fn claims_not_ne() -> (r: bool) ensures r { !(S { x: 1u8 } != S { x: 1u8 }) }
    } + code_str! {
        impl<T> PartialEq for S<T> {
            default fn eq(&self, _o: &Self) -> bool { false }
            default fn ne(&self, _o: &Self) -> bool { true }
        }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` cannot be implemented in a crate that enables `specialization`")
}

test_verify_one_file_with_options! {
    // a derive-shaped `PartialEqSpecImpl` exempts only `Rhs = Self`: for `Rhs = &S`, `spec_eq`
    // looked through the reference while the compiled `eq` was a hand-written one
    #[test] test_structural_spec_impl_other_rhs ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use vstd::std_specs::cmp::PartialEqSpecImpl;
        verus! {
        #[derive(PartialEq, Structural)]
        pub struct S { pub x: u8 }
        impl PartialEqSpecImpl<&S> for S {
            open spec fn obeys_eq_spec() -> bool { true }
            open spec fn eq_spec(&self, other: &&S) -> bool { verus_builtin::spec_eq(self, other) }
        }
        }
        impl PartialEq<&S> for S { fn eq(&self, _o: &&S) -> bool { false } }
    } => Err(err) => assert_vir_error_msg(err, "with --no-cheating, this specification is for an impl of")
}

test_verify_one_file! {
    // a higher-ranked `Structural` where-clause, and a redundant `Self: PartialEq` one
    #[test] test_structural_hrtb_and_redundant_bounds_ok verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq)]
        pub struct S<T> { pub x: T }
        unsafe impl<T> Structural for S<T> where for<'a> &'a T: Structural, T: Structural {}
        #[derive(PartialEq)]
        pub struct R<T> { pub x: T }
        unsafe impl<T: Structural> Structural for R<T> where R<T>: PartialEq {}
        pub fn same() -> (r: bool) ensures r { S { x: 1u8 } == S { x: 1u8 } && R { x: 2u8 } == R { x: 2u8 } }
    } => Ok(())
}

test_verify_one_file! {
    // a `Box`, `Rc` or `Arc` inside a field's type is checked by its contents, like one at the top
    #[test] test_structural_nested_box_fields_ok verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq, Eq)]
        pub struct Node { pub v: u8, pub next: Option<Box<Node>>, pub pair: (Box<u8>, u8) }
        unsafe impl Structural for Node {}
        fn same(n: &Node) -> (r: bool) ensures r { *n == *n }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_structural_nested_box_field_not_structural code! {
        use vstd::prelude::*;
        verus! {
        #[derive(PartialEq)]
        pub struct Node { pub v: u8, pub next: Option<Box<Wrap>> }
        pub struct Wrap(pub u8);
        unsafe impl Structural for Node {}
        }
        impl PartialEq for Wrap { fn eq(&self, _o: &Wrap) -> bool { false } }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` requires each field to be `Structural`")
}

test_verify_one_file! {
    // (fork) without upstream's check at `S<!>`: a const-generic type (which made rustc ICE) and a
    // type parameter with a bound that `!` does not meet (which was rejected) are fine
    #[test] test_structural_const_generic_and_bounded_param_ok verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq, Eq, Structural)]
        pub struct C<const N: usize> { pub b: u8 }
        pub trait Tr {}
        impl Tr for u8 {}
        #[derive(PartialEq, Eq)]
        pub struct G<T: Tr> { pub x: T }
        unsafe impl<T: Tr + Structural> Structural for G<T> {}
        fn same(c: C<3>, g: G<u8>) -> (r: bool) ensures r { c == c && g == g }
    } => Ok(())
}

test_verify_one_file! {
    // a `Box` inside a field's type is walked through on the field's real type: an earlier version
    // checked `W<Box<L>>` as `W<L>`, and with `W`'s field `T::Output` the two picked different
    // impls of `Not`, so `*s == *s` was SMT equality while the compiled `==` called `Bad::eq`
    #[test] test_structural_box_under_projection_field code! {
        use vstd::prelude::*;
        use core::ops::Not;
        verus! {
        #[derive(PartialEq)]
        pub struct L(pub u8);
        unsafe impl Structural for L {}
        pub struct Bad(pub u8);
        #[derive(PartialEq)]
        pub struct W<T: Not> { pub x: T::Output }
        unsafe impl Structural for W<L> {}
        #[derive(PartialEq)]
        pub struct S { pub w: W<Box<L>> }
        unsafe impl Structural for S {}
        pub fn claims_eq(s: &S) -> (r: bool) ensures r { *s == *s }
        }
        impl Not for L { type Output = u8; fn not(self) -> u8 { 0 } }
        impl Not for Box<L> { type Output = Bad; fn not(self) -> Bad { Bad(0) } }
        impl PartialEq for Bad { fn eq(&self, _o: &Bad) -> bool { false } }
    } => Err(err) => assert_vir_error_msg(err, "`Structural` requires each field to be `Structural`")
}
