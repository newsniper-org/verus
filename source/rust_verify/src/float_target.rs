//! Does the target compute the floating point that Verus's float specifications assume?
//!
//! The specifications of the float types (in vstd and in the builtin definitions) are those of
//! IEEE 754 arithmetic, each operation rounded on its own. Rust promises that on most targets, but
//! not on all of them. If the VIR of the crate has a float type (`f16`, `f32` or `f64`), this
//! module checks, once per crate, the target that rustc compiles for: it reads the target, the
//! target features that are enabled and the cfg set from rustc's session.
//!
//! - An error: x86 or x86-64 without SSE2 and without soft-float, where floats are computed with
//!   the x87 FPU (the i586 targets). Rust's platform support says: "Floating-point support on i586
//!   targets is non-compliant: the x87 registers and instructions used for these targets do not
//!   provide IEEE-754-compliant behavior, in particular when it comes to rounding and NaN payload
//!   bits."
//! - An error: `f16` where rustc does not set both `cfg(target_has_reliable_f16)` and
//!   `cfg(target_has_reliable_f16_math)` (rustc leaves them unset where LLVM or the ABI has known
//!   `f16` bugs, such as x86-64 Windows with the GNU toolchain). Verus's `f16` specifications
//!   assume that each `f16` operation is rounded to binary16 on its own.
//! - A warning: six families of targets (all tier 3) whose floating point has not been checked:
//!   PowerPC SPE, m68k, Xtensa with its single-precision FPU, C-SKY with an FPU, Hexagon and
//!   AMD GPUs.
//!
//! Two other ways in which targets differ are only documented: the legacy NaN encoding of MIPS
//! (the specifications say nothing about the bits of a NaN that an operation makes) and the
//! return of floats through x87 registers in the C ABI of i686 (Rust ABI functions are not
//! affected).
//!
//! The crates that hold the standard library's specifications (vstd, `--is-core`, ..) are not
//! checked, so that they can be built for any target. What the target computes matters only for
//! executable float operations, and code that runs them has float types in its own VIR, so it
//! is checked where it is verified.
//!
//! `-V float-target-test=<facts>` (for testing Verus) also checks the crate against a made-up
//! target; the real target is still checked.

use std::collections::HashSet;
use vir::ast::{Krate, TypX, VirErr};
use vir::messages::{MessageLevel, Span, ToAny};

/// What rustc says about the target, as far as floating point goes
pub(crate) struct FloatTargetFacts {
    /// the target, for messages
    name: String,
    /// `cfg(target_arch)`
    arch: String,
    /// `cfg(target_abi)` (may be empty)
    abi: String,
    /// rustc's ABI choice for floats, if the target makes one (`softfloat`, `x86-sse2`,
    /// `powerpc-spe`, ..)
    rustc_abi: Option<String>,
    /// the target CPU (`-C target-cpu`, else the target's)
    cpu: String,
    /// the target features that are enabled, with the unstable and the internal ones (such as
    /// `soft-float`): rustc's `Session::internal_target_features`
    features: HashSet<String>,
    /// both `cfg(target_has_reliable_f16)` and `cfg(target_has_reliable_f16_math)` are set
    reliable_f16: bool,
}

/// What the target computes for the float types that Verus specifies
enum TargetFloat {
    /// IEEE 754 arithmetic, as far as this check knows
    Ieee,
    /// the x87 FPU (x86 without SSE2, not soft-float)
    X87,
    /// one of the families whose floating point has not been checked: its name, and what to check
    Unchecked(&'static str, &'static str),
}

impl FloatTargetFacts {
    fn of_session(sess: &rustc_session::Session) -> Self {
        use rustc_span::sym;
        let cfg_value = |key: rustc_span::Symbol| -> Option<String> {
            sess.config
                .iter()
                .find_map(|(k, v)| if *k == key { *v } else { None })
                .map(|v| v.to_string())
        };
        let cfg_set = |key: rustc_span::Symbol| sess.config.contains(&(key, None));
        FloatTargetFacts {
            name: sess.opts.target_triple.tuple().to_string(),
            arch: cfg_value(sym::target_arch).unwrap_or_default(),
            abi: cfg_value(sym::target_abi).unwrap_or_default(),
            rustc_abi: sess.target.rustc_abi.as_ref().map(|a| a.desc().to_string()),
            cpu: match &sess.opts.cg.target_cpu {
                Some(cpu) => cpu.clone(),
                None => sess.target.cpu.to_string(),
            },
            features: sess.internal_target_features.iter().map(|f| f.to_string()).collect(),
            reliable_f16: cfg_set(sym::target_has_reliable_f16)
                && cfg_set(sym::target_has_reliable_f16_math),
        }
    }

    /// The facts of a made-up target (`-V float-target-test`), separated by commas: `arch:..`
    /// (needed), `abi:..`, `rustc-abi:..`, `cpu:..`, `feature:..` (any number of them),
    /// `reliable:f16` (both reliable-`f16` cfgs are set), `name:..`
    pub(crate) fn parse_test(s: &str) -> Result<Self, String> {
        let mut facts = FloatTargetFacts {
            name: "test target".to_string(),
            arch: String::new(),
            abi: String::new(),
            rustc_abi: None,
            cpu: String::new(),
            features: HashSet::new(),
            reliable_f16: false,
        };
        for item in s.split(',').map(|i| i.trim()).filter(|i| !i.is_empty()) {
            let Some((key, value)) = item.split_once(':') else {
                return Err(format!("expected `key:value`, found `{}`", item));
            };
            let value = value.trim().to_string();
            match key.trim() {
                "name" => facts.name = value,
                "arch" => facts.arch = value,
                "abi" => facts.abi = value,
                "rustc-abi" => facts.rustc_abi = Some(value),
                "cpu" => facts.cpu = value,
                "feature" => {
                    facts.features.insert(value);
                }
                "reliable" if value == "f16" => facts.reliable_f16 = true,
                _ => return Err(format!("unknown fact `{}`", item)),
            }
        }
        if facts.arch.is_empty() {
            return Err("the facts need `arch:..`".to_string());
        }
        Ok(facts)
    }

    fn has(&self, feature: &str) -> bool {
        self.features.contains(feature)
    }

    fn classify(&self) -> TargetFloat {
        let soft_float = self.has("soft-float") || self.rustc_abi.as_deref() == Some("softfloat");
        match self.arch.as_str() {
            "x86" | "x86_64" if !self.has("sse2") && !soft_float => TargetFloat::X87,
            "powerpc"
                if self.has("spe")
                    || self.abi == "spe"
                    || self.rustc_abi.as_deref() == Some("powerpc-spe") =>
            {
                TargetFloat::Unchecked(
                    "PowerPC SPE (e500)",
                    "how its floating point treats subnormals and NaNs",
                )
            }
            "m68k" => TargetFloat::Unchecked(
                "m68k",
                "how LLVM computes floats without an FPU, and the extended precision of the 68881/68882 FPU",
            ),
            "xtensa" if self.has("fp") || self.cpu == "esp32" || self.cpu == "esp32s3" => {
                TargetFloat::Unchecked(
                    "Xtensa with the single-precision FPU",
                    "its f32 instructions (f64 is computed in software)",
                )
            }
            "csky"
                if self.abi == "abiv2hf"
                    || self.features.iter().any(|f| f.starts_with("float")) =>
            {
                TargetFloat::Unchecked("C-SKY with an FPU", "its floating-point instructions")
            }
            "hexagon" => TargetFloat::Unchecked(
                "Hexagon",
                "its floating-point instructions, and its square root (written in assembly, with no stated accuracy)",
            ),
            "amdgpu" => TargetFloat::Unchecked(
                "AMD GPU",
                "its denormal mode (subnormals may be flushed to zero)",
            ),
            _ => TargetFloat::Ieee,
        }
    }
}

/// The crate's VIR without the trait impls that Verus imported automatically (and their
/// associated types): impls outside `verus!`, and impls in other crates of traits or for types
/// that are new in this crate. They are not uses of their types by this crate's Verus code.
fn without_auto_imported_impls(krate: &Krate) -> Krate {
    let auto: HashSet<&vir::ast::Path> =
        krate.trait_impls.iter().filter(|i| i.x.auto_imported).map(|i| &i.x.impl_path).collect();
    let mut k = (**krate).clone();
    k.trait_impls.retain(|i| !i.x.auto_imported);
    k.assoc_type_impls.retain(|a| !auto.contains(&a.x.impl_path));
    std::sync::Arc::new(k)
}

/// The first place in the crate's VIR with a float type of one of the widths, and its width
fn first_float_use(krate: &Krate, widths: &[u32]) -> Option<(u32, Span)> {
    let mut first: Option<(u32, Span)> = None;
    let _: Result<(), ()> = vir::ast_visitor::krate_typ_visitor_check(
        krate,
        &mut |typ: &vir::ast::Typ, span: &Span| {
            if let TypX::Float(width) = &**typ {
                let width = *width;
                if widths.contains(&width) {
                    first = Some((width, span.clone()));
                    return Err(());
                }
            }
            Ok(())
        },
    );
    first
}

/// If the crate has a float type, reports what the target does not compute as Verus's
/// specifications say: an error for x87 and for an unreliable `f16`, a warning for the families
/// that have not been checked.
/// With `-V float-target-test`, does so for the made-up target too.
pub(crate) fn check_crate(
    sess: &rustc_session::Session,
    args: &crate::config::ArgsX,
    krate: &Krate,
    diagnostics: &impl air::messages::Diagnostics,
) -> Result<(), Vec<VirErr>> {
    use crate::config::Vstd;
    if matches!(args.vstd, Vstd::IsVstd | Vstd::IsCore | Vstd::ImportedViaCore) {
        return Ok(());
    }
    let krate = &without_auto_imported_impls(krate);
    // (f128 is left out: Verus does not specify its operations as IEEE 754 operations)
    let Some((width, span)) = first_float_use(krate, &[16, 32, 64]) else {
        return Ok(());
    };
    let f16_use = first_float_use(krate, &[16]);
    let mut targets = vec![FloatTargetFacts::of_session(sess)];
    if let Some(test) = &args.float_target_test {
        match FloatTargetFacts::parse_test(test) {
            Ok(facts) => targets.push(facts),
            Err(e) => {
                return Err(vec![vir::messages::error_bare(format!(
                    "-V float-target-test: {}",
                    e
                ))]);
            }
        }
    }
    let mut errors: Vec<VirErr> = Vec::new();
    for facts in targets.iter() {
        match facts.classify() {
            TargetFloat::Ieee => {}
            TargetFloat::X87 => {
                let msg = format!(
                    "this crate uses floating point (`f{}`), but on the target `{}` floats are computed with the x87 FPU (x86 without the target feature `sse2`), not with the IEEE 754 arithmetic that Verus's float specifications assume",
                    width, facts.name
                );
                errors.push(
                    vir::messages::error(&span, msg)
                        .help("Rust's platform support says that floating point on such targets is not IEEE 754 compliant, in particular in rounding and in the payload bits of NaNs (rust-lang/rust#114479)")
                        .help("enable SSE2 (`-C target-feature=+sse2`, or `-C target-cpu=pentium4` or a later CPU), or verify for a target with SSE2 (such as i686-unknown-linux-gnu) or with soft-float"),
                );
            }
            TargetFloat::Unchecked(family, what) => {
                let msg = format!(
                    "this crate uses floating point (`f{}`); on the target `{}` ({}), it has not been checked that floats are computed as Verus's specifications assume (IEEE 754 arithmetic, each operation rounded on its own)",
                    width, facts.name, family
                );
                let warning = vir::messages::warning(&span, msg)
                    .help(format!("the specifications of the float operations may not hold for the compiled code: check {}", what));
                diagnostics.report_as(&warning.to_any(), MessageLevel::Warning);
            }
        }
        if let Some((_, f16_span)) = &f16_use {
            if !facts.reliable_f16 {
                let msg = format!(
                    "this crate uses `f16`, but on the target `{}` rustc does not consider `f16` reliable (`cfg(target_has_reliable_f16)` and `cfg(target_has_reliable_f16_math)` are not both set); Verus's `f16` specifications assume that each `f16` operation is rounded to binary16 on its own",
                    facts.name
                );
                errors.push(
                    vir::messages::error(f16_span, msg)
                        .help("rustc leaves these cfgs unset where LLVM or the ABI has known `f16` bugs; verify `f16` code for a target where they are set"),
                );
            }
        }
    }
    if errors.is_empty() { Ok(()) } else { Err(errors) }
}
