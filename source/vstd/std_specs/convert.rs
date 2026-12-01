#![allow(unused_imports)]
use super::super::prelude::*;

use core::convert::{From, Into, TryFrom, TryInto};

verus! {

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromSpec via FromSpecImpl)]
pub trait ExFrom<T>: Sized {
    type ExternalTraitSpecificationFor: core::convert::From<T>;

    spec fn obeys_from_spec() -> bool;

    spec fn from_spec(v: T) -> Self;

    fn from(v: T) -> (ret: Self)
        ensures
            Self::obeys_from_spec() ==> ret == Self::from_spec(v),
    ;
}

impl<T> FromSpecImpl<T> for T {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(v: T) -> Self {
        v
    }
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(IntoSpec via IntoSpecImpl)]
pub trait ExInto<T>: Sized {
    type ExternalTraitSpecificationFor: core::convert::Into<T>;

    spec fn obeys_into_spec() -> bool;

    spec fn into_spec(self) -> T;

    fn into(self) -> (ret: T)
        ensures
            Self::obeys_into_spec() ==> ret == Self::into_spec(self),
    ;
}

impl<T, U: From<T>> IntoSpecImpl<U> for T {
    open spec fn obeys_into_spec() -> bool {
        <U as FromSpec<Self>>::obeys_from_spec()
    }

    open spec fn into_spec(self) -> U {
        <U as FromSpec<Self>>::from_spec(self)
    }
}

// The reflexive `impl<T> From<T> for T` returns its argument (used by every `?` on a `Result`
// whose error type is unchanged): it allocates, frees and drops nothing.
#[verifier::alloc_check_skip_drops]
pub assume_specification<T>[ <T as From<T>>::from ](t: T) -> (ret: T)
    ensures
        ret == t,
    allocates
        0int,
    deallocates
        0,
;

// The blanket impls forward to the other trait's method: they allocate and deallocate exactly as
// it does (`call_allocations`, `call_deallocates`)
pub assume_specification<T, U: From<T>>[ <T as Into<U>>::into ](a: T) -> (ret: U)
    ensures
        call_ensures(U::from, (a,), ret),
    allocates
        call_allocations(U::from, (a,)),
    deallocates
        deallocates_when(call_deallocations(U::from, (a,)), call_deallocates(U::from, (a,))),
;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTryFromIntError(core::num::TryFromIntError);

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TryFromSpec via TryFromSpecImpl)]
pub trait ExTryFrom<T>: Sized {
    type ExternalTraitSpecificationFor: TryFrom<T>;

    type Error;

    spec fn obeys_try_from_spec() -> bool;

    spec fn try_from_spec(v: T) -> Result<Self, Self::Error>;

    fn try_from(v: T) -> (ret: Result<Self, Self::Error>)
        ensures
            Self::obeys_try_from_spec() ==> ret == Self::try_from_spec(v),
    ;
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TryIntoSpec via TryIntoSpecImpl)]
pub trait ExTryInto<T>: Sized {
    type ExternalTraitSpecificationFor: TryInto<T>;

    type Error;

    spec fn obeys_try_into_spec() -> bool;

    spec fn try_into_spec(self) -> Result<T, Self::Error>;

    fn try_into(self) -> (ret: Result<T, Self::Error>)
        ensures
            Self::obeys_try_into_spec() ==> ret == Self::try_into_spec(self),
    ;
}

impl<T, U: TryFrom<T>> TryIntoSpecImpl<U> for T {
    open spec fn obeys_try_into_spec() -> bool {
        <U as TryFromSpec<Self>>::obeys_try_from_spec()
    }

    open spec fn try_into_spec(self) -> Result<U, U::Error> {
        <U as TryFromSpec<Self>>::try_from_spec(self)
    }
}

pub assume_specification<T, U: TryFrom<T>>[ <T as TryInto<U>>::try_into ](a: T) -> (ret: Result<
    U,
    U::Error,
>)
    ensures
        call_ensures(U::try_from, (a,), ret),
    allocates
        call_allocations(U::try_from, (a,)),
    deallocates
        deallocates_when(
            call_deallocations(U::try_from, (a,)),
            call_deallocates(U::try_from, (a,)),
        ),
;

pub assume_specification<T, U: Into<T>>[ <T as TryFrom<U>>::try_from ](a: U) -> (ret: Result<
    T,
    core::convert::Infallible,
>)
    ensures
        ret.is_ok(),
        call_ensures(U::into, (a,), ret.unwrap()),
    allocates
        call_allocations(U::into, (a,)),
    deallocates
        deallocates_when(call_deallocations(U::into, (a,)), call_deallocates(U::into, (a,))),
;

} // verus!
macro_rules! impl_from_spec {
    ($from: ty => [$($to: ty)*]) => {
        verus!{
        $(
        pub assume_specification[ <$to as core::convert::From<$from>>::from ](a: $from) -> (ret: $to)  allocates 0 deallocates 0;

        impl FromSpecImpl<$from> for $to {
            open spec fn obeys_from_spec() -> bool {
                true
            }

            open spec fn from_spec(v: $from) -> $to {
                v as $to
            }
        }
        )*
        }
    };
}

impl_from_spec! {u8 => [u16 u32 u64 usize u128 i16 i32 i64 i128 isize]}
impl_from_spec! {u16 => [u32 u64 usize u128 i32 i64 i128]}
impl_from_spec! {u32 => [u64 u128 i64 i128]}
impl_from_spec! {u64 => [u128 i128]}
impl_from_spec! {i8 => [i16 i32 i64 isize i128]}
impl_from_spec! {i16 => [i32 i64 isize i128]}
impl_from_spec! {i32 => [i64 i128]}
impl_from_spec! {i64 => [i128]}

// The lossless conversions to f32 and f64 (core/src/convert/num.rs, `impl_from!`): `from` is
// `small as Self`, so it is specified as that `as` cast, whatever the cast is specified to be
// (`float_cast_spec`, which vstd::float_exec relates to the ieee cast). There is no
// `FromSpecImpl`: a float-to-float cast does not determine a NaN's bits (RFC 3514).
#[cfg(verus_keep_ghost)]
use super::super::float::float_cast_spec;

macro_rules! impl_float_from_spec {
    ($from: ty => [$($to: ty)*]) => {
        verus!{
        $(
        pub assume_specification[ <$to as core::convert::From<$from>>::from ](a: $from) -> (ret: $to)
            ensures
                float_cast_spec::<$from, $to>(a, ret),
            allocates
                0int,
            deallocates
                0,
        ;
        )*
        }
    };
}

impl_float_from_spec! {i8 => [f32 f64]}
impl_float_from_spec! {i16 => [f32 f64]}
impl_float_from_spec! {i32 => [f64]}
impl_float_from_spec! {u8 => [f32 f64]}
impl_float_from_spec! {u16 => [f32 f64]}
impl_float_from_spec! {u32 => [f64]}
impl_float_from_spec! {f32 => [f64]}

verus! {

// "The resulting value is positive `0.0` for `false` and `1.0` for `true` values."
pub assume_specification[ <f32 as From<bool>>::from ](b: bool) -> (ret: f32)
    ensures
        ret == if b {
            1.0f32
        } else {
            0.0f32
        },
    allocates
        0int,
    deallocates
        0,
;

pub assume_specification[ <f64 as From<bool>>::from ](b: bool) -> (ret: f64)
    ensures
        ret == if b {
            1.0f64
        } else {
            0.0f64
        },
    allocates
        0int,
    deallocates
        0,
;

} // verus!
// fork (fip+float): f16's lossless conversions, `f16: From<i8>`, `From<u8>`, `From<bool>` and
// `f64: From<f16>` (core/src/convert/num.rs:223, 235, 255, 296-298), the same as those of f32 and
// f64 above. Each impl carries `#[unstable_feature_bound(f16)]`, which only means that the crate
// using it enables `feature(f16)` (rust_verify ignores the clause when it matches the bounds of an
// `assume_specification`). Not specified: `f32: From<f16>`, which takes a feature of its own
// (`f32_from_f16`, num.rs:248-254), and the conversions to and from f128. (Left out when verifying
// core itself: for such a bound rustc does not count the `feature(..)` of a `staged_api` crate,
// rustc_middle/src/ty/context.rs:121-126, so the proxies would not type-check there.)
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
pub mod f16_from {
    use super::*;

    impl_float_from_spec! {i8 => [f16]}
    impl_float_from_spec! {u8 => [f16]}
    impl_float_from_spec! {f16 => [f64]}

    verus! {

// "The resulting value is positive `0.0` for `false` and `1.0` for `true` values."
// (core/src/convert/num.rs:274; `from` is `small as u8 as Self`, num.rs:289)
pub assume_specification[ <f16 as From<bool>>::from ](b: bool) -> (ret: f16)
    ensures
        ret == if b {
            1.0f16
        } else {
            0.0f16
        },
    allocates
        0int,
    deallocates
        0,
;

} // verus!
}

macro_rules! impl_int_try_from_spec {
    ($from:ty => [$($to:ty)*]) => {
        verus!{
        $(
        pub assume_specification[ <$to as TryFrom<$from>>::try_from ](a: $from) -> (ret: Result<$to, <$to as TryFrom<$from>>::Error>)  allocates 0 deallocates 0;

        impl TryFromSpecImpl<$from> for $to {
            open spec fn obeys_try_from_spec() -> bool {
                true
            }

            open spec fn try_from_spec(v: $from) -> Result<Self, Self::Error> {
                if Self::MIN <= v <= Self::MAX {
                    Ok(v as $to)
                } else {
                    Err(arbitrary())
                }
            }
        }
        )*
        }
    };
}

impl_int_try_from_spec! { u8 => [i8] }
impl_int_try_from_spec! { u16 => [u8 i8 i16 isize] }
impl_int_try_from_spec! { u32 => [u8 u16 i8 i16 i32 usize isize] }
impl_int_try_from_spec! { u64 => [u8 u16 u32 i8 i16 i32 i64 usize isize] }
impl_int_try_from_spec! { u128 => [u8 u16 u32 u64 i8 i16 i32 i64 i128 usize isize] }
impl_int_try_from_spec! { usize => [u8 u16 u32 u64 u128 i8 i16 i32 i64 isize] }
impl_int_try_from_spec! { i8 => [u8 u16 u32 u64 u128 usize] }
impl_int_try_from_spec! { i16 => [u8 u16 u32 u64 u128 i8 usize] }
impl_int_try_from_spec! { i32 => [u8 u16 u32 u64 u128 i8 i16 usize isize] }
impl_int_try_from_spec! { i64 => [u8 u16 u32 u64 u128 i8 i16 i32 usize isize] }
impl_int_try_from_spec! { i128 => [u8 u16 u32 u64 u128 i8 i16 i32 i64 usize isize] }
impl_int_try_from_spec! { isize => [u8 u16 u32 u64 u128 i8 i16 i32 i64 i128 usize] }
