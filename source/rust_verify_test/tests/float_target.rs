#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// fork: a crate that has a float type is checked against the target (rust_verify/src/float_target.rs):
// x87 floats (x86 without SSE2, not soft-float) are an error, and six families of targets whose
// floating point has not been checked get a warning. `-V float-target-test=<facts>` checks the
// crate against a made-up target too (the real target, here the host, is still checked).

const I586: &str = "float-target-test=arch:x86,cpu:pentium,feature:x87,name:i586-unknown-linux-gnu";

// The real target: on the x86_64 host, `-C target-feature=-sse2` (rustc only warns) leaves the
// x87 FPU to compute f64
test_verify_one_file_with_options! {
    #[cfg(target_arch = "x86_64")]
    #[test] x87_host_without_sse2 ["-C target-feature=-sse2"] => verus_code! {
        fn id(x: f64) -> (r: f64)
            ensures r == x,
        {
            x
        }
    } => Err(err) => assert_vir_error_msg(err, "floats are computed with the x87 FPU")
}

// Once per crate, at the first float type
test_verify_one_file_with_options! {
    #[test] x87_i586_once_per_crate [I586] => verus_code! {
        fn id32(x: f32) -> f32 {
            x
        }
        fn id64(x: f64) -> f64 {
            x
        }
        proof fn p(x: f64) {
        }
    } => Err(err) => assert_vir_error_msg(err, "on the target `i586-unknown-linux-gnu` floats are computed with the x87 FPU")
}

test_verify_one_file_with_options! {
    #[test] x87_field_of_datatype [I586] => verus_code! {
        struct S {
            x: f32,
        }
    } => Err(err) => assert_vir_error_msg(err, "uses floating point (`f32`)")
}

test_verify_one_file_with_options! {
    #[test] x87_spec_only [I586] => verus_code! {
        spec fn f(x: f64) -> f64 {
            x
        }
    } => Err(err) => assert_vir_error_msg(err, "uses floating point (`f64`)")
}

test_verify_one_file_with_options! {
    #[test] x87_with_vstd ["no-auto-import-verus_builtin", I586] => code! {
        use vstd::prelude::*;
        verus! {
        fn id(x: f32) -> (r: f32)
            ensures r == x,
        {
            x
        }
        }
    } => Err(err) => assert_vir_error_msg(err, "floats are computed with the x87 FPU")
}

test_verify_one_file_with_options! {
    #[test] x87_no_float_no_error [I586] => verus_code! {
        fn id(x: u32) -> u32 {
            x
        }
    } => Ok(())
}

// An impl outside `verus!` is not a use of floats by the crate's Verus code (Verus imports it
// into the crate's VIR automatically, as an impl it does not verify)
test_verify_one_file_with_options! {
    #[test] x87_impl_outside_verus [I586] => code! {
        verus! {
        pub trait T {
            fn f(&self) -> u8;
        }
        }
        impl T for f32 {
            fn f(&self) -> u8 {
                0
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] x86_sse2_is_ieee ["float-target-test=arch:x86,rustc-abi:x86-sse2,feature:x87,feature:sse,feature:sse2"] => verus_code! {
        fn id(x: f64) -> f64 {
            x
        }
    } => Ok(())
}

// i686-unknown-uefi, x86_64-unknown-none: soft-float (compiler-builtins)
test_verify_one_file_with_options! {
    #[test] x86_soft_float_is_ieee ["float-target-test=arch:x86,rustc-abi:softfloat,feature:soft-float"] => verus_code! {
        fn id(x: f64) -> f64 {
            x
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] x86_64_soft_float_is_ieee ["float-target-test=arch:x86_64,rustc-abi:softfloat,feature:soft-float"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(())
}

fn assert_one_unchecked_warning(err: TestErr, family: &str) {
    assert_eq!(err.errors.len(), 0);
    let warnings: Vec<_> =
        err.warnings.iter().filter(|w| w.message.contains("it has not been checked")).collect();
    assert_eq!(warnings.len(), 1);
    assert!(warnings[0].message.contains(family));
}

test_verify_one_file_with_options! {
    #[test] unchecked_powerpc_spe ["float-target-test=arch:powerpc,abi:spe,rustc-abi:powerpc-spe,feature:spe,cpu:e500"] => verus_code! {
        fn id32(x: f32) -> f32 {
            x
        }
        fn id64(x: f64) -> f64 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "PowerPC SPE")
}

test_verify_one_file_with_options! {
    #[test] powerpc_fpu_is_ieee ["float-target-test=arch:powerpc,feature:hard-float"] => verus_code! {
        fn id(x: f64) -> f64 {
            x
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] unchecked_m68k ["float-target-test=arch:m68k,cpu:M68010"] => verus_code! {
        fn id(x: f64) -> f64 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "m68k")
}

test_verify_one_file_with_options! {
    #[test] unchecked_xtensa_esp32 ["float-target-test=arch:xtensa,cpu:esp32,feature:fp"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "Xtensa")
}

// esp32s2 has no FPU: floats in software (compiler-builtins)
test_verify_one_file_with_options! {
    #[test] xtensa_esp32s2_is_ieee ["float-target-test=arch:xtensa,cpu:esp32s2"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] unchecked_csky_fpu ["float-target-test=arch:csky,abi:abiv2hf,cpu:ck860fv"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "C-SKY")
}

test_verify_one_file_with_options! {
    #[test] csky_soft_float_is_ieee ["float-target-test=arch:csky,abi:abiv2"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] unchecked_hexagon ["float-target-test=arch:hexagon,cpu:hexagonv60"] => verus_code! {
        fn id(x: f64) -> f64 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "Hexagon")
}

test_verify_one_file_with_options! {
    #[test] unchecked_amdgpu ["float-target-test=arch:amdgpu"] => verus_code! {
        fn id(x: f32) -> f32 {
            x
        }
    } => Ok(err) => assert_one_unchecked_warning(err, "AMD GPU")
}

// A warning only where floats are used
test_verify_one_file_with_options! {
    #[test] unchecked_no_float_no_warning ["float-target-test=arch:hexagon"] => verus_code! {
        fn id(x: u64) -> u64 {
            x
        }
    } => Ok(())
}

// fork (fip+float): `f16` is an error where rustc does not set both `cfg(target_has_reliable_f16)`
// and `cfg(target_has_reliable_f16_math)` (`reliable:f16` in the facts of a made-up target)

test_verify_one_file_with_options! {
    #[test] f16_unreliable ["no-auto-import-verus_builtin", "float-target-test=arch:x86_64,feature:x87,feature:sse,feature:sse2,name:x86_64-pc-windows-gnu"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        fn id(x: f16) -> (r: f16)
            ensures r == x,
        {
            x
        }
        }
    } => Err(err) => assert_vir_error_msg(err, "on the target `x86_64-pc-windows-gnu` rustc does not consider `f16` reliable")
}

test_verify_one_file_with_options! {
    #[test] f16_reliable ["no-auto-import-verus_builtin", "float-target-test=arch:x86_64,feature:x87,feature:sse,feature:sse2,reliable:f16"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        fn id(x: f16) -> (r: f16)
            ensures r == x,
        {
            x
        }
        }
    } => Ok(())
}

// The real target (the host): of the hosts Verus is built for, rustc 1.100 leaves `f16` unreliable
// only on x86-64 Windows with the GNU toolchain
test_verify_one_file_with_options! {
    #[cfg(not(all(target_arch = "x86_64", target_os = "windows", target_env = "gnu")))]
    #[test] f16_host ["no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        fn id(x: f16) -> (r: f16)
            ensures r == x,
        {
            x
        }
        }
    } => Ok(())
}

// Only `f16` is affected
test_verify_one_file_with_options! {
    #[test] f16_unreliable_f32_f64 ["float-target-test=arch:x86_64,feature:x87,feature:sse,feature:sse2"] => verus_code! {
        fn id32(x: f32) -> f32 {
            x
        }
        fn id64(x: f64) -> f64 {
            x
        }
    } => Ok(())
}

// Both errors
test_verify_one_file_with_options! {
    #[test] f16_unreliable_and_x87 ["no-auto-import-verus_builtin", I586] => code! {
        #![cfg_attr(verus_keep_ghost, feature(f16))]
        use vstd::prelude::*;
        verus! {
        fn id(x: f16) -> f16 {
            x
        }
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2);
        assert!(err.errors.iter().any(|e| e.message.contains("floats are computed with the x87 FPU")));
        assert!(err.errors.iter().any(|e| e.message.contains("does not consider `f16` reliable")));
    }
}
