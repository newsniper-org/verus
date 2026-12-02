use crate::config::Vstd;
use crate::externs::VerusExterns;
use crate::verifier::{Verifier, VerifierCallbacksEraseMacro};
use rustc_hir::attrs::AttributeKind;
use rustc_hir::{Attribute, AttributeMap};
use rustc_hir::{HirId, ItemKind, OwnerId, OwnerNode};
use rustc_middle::ty::TyCtxt;
use rustc_session::config::{OutFileName, OutputType};
use rustc_span::{Span, sym};
use std::time::{Duration, Instant};

struct DefaultCallbacks;
impl rustc_driver::Callbacks for DefaultCallbacks {}

pub fn run_rustc_compiler_directly(rustc_args: &Vec<String>) -> () {
    rustc_driver::run_compiler(&rustc_args, &mut DefaultCallbacks)
}

fn run_compiler<'a, 'b>(
    mut rustc_args: Vec<String>,
    syntax_macro: bool,
    erase_ghost: bool,
    verifier: &'b mut (dyn rustc_driver::Callbacks + Send),
) -> Result<(), ()> {
    crate::config::enable_default_features_and_verus_attr(
        &mut rustc_args,
        syntax_macro,
        erase_ghost,
    );
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        rustc_driver::run_compiler(&rustc_args, verifier)
    }));
    result.map_err(|_| ())
}

pub fn is_verifying_entire_crate(verifier: &Verifier) -> bool {
    verifier.args.verify_function.is_none()
        && verifier.args.verify_module.is_empty()
        && verifier.args.verify_only_module.is_empty()
        && !verifier.args.verify_root
}

// Call Rust's mir_borrowck to check lifetimes of #[spec] and #[proof] code and variables

pub(crate) struct TCCallbacks {
    pub(crate) code: String,
}

impl rustc_driver::Callbacks for TCCallbacks {
    // note: we only need to call into config here,
    // to change the file_loader
    fn config<'tcx>(&mut self, cfg: &mut rustc_interface::interface::Config) {
        cfg.file_loader =
            Some(Box::new(crate::trait_check::TCFileLoader { rust_code: self.code.clone() }));
    }

    fn after_expansion<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        queries: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        // REVIEW: is this call needed for trait-conflict checking?
        rustc_hir_analysis::check_crate(queries);
        rustc_driver::Compilation::Stop
    }
}

/*
We have to run rustc twice on the original source code,
once erasing ghost code and once keeping ghost code.

exec code --> type-check, mode-check --> lifetime (borrow) check exec code --> compile

all code --> type-check, mode-check --+
                                      |
                                      +--> lifetime (borrow) check proof code

This causes some tension in the order of operations:
it would be cleanest to run one rustc invocation entirely,
and then the other entirely, but this would be slow.
For example, if we ran the ghost-erase rustc and then the ghost-keep rustc,
then the user would receive no feedback about verification until parsing and macro expansion
for both rustc invocations had completed.
On the other hand, if we ran the ghost-keep rustc and then the ghost-erase rustc,
the user would receive no feedback about ownership/lifetime/borrow checking errors
in exec functions until verification had completed.
So for better latency, the implementation interleaves the two rustc invocations
(marked GHOST for keeping ghost and EXEC for erasing ghost):

GHOST: Parsing, AST construction, macro expansion (including the Verus syntax macro, keeping ghost code)
GHOST: Rust AST -> HIR
GHOST: Rust's type checking
GHOST: Verus HIR/THIR -> VIR conversion
GHOST: Verus mode checking
GHOST: Verus lifetime/borrow checking for both proof and exec code (by generating synthetic code and running rustc), but delaying any lifetime/borrow checking error messages until EXEC has a chance to run
GHOST: If there were no lifetime/borrow checking errors, run Verus SMT solving
EXEC: Parsing, AST construction, macro expansion (including the Verus syntax macro, erasing ghost code)
EXEC: Rust AST -> HIR
EXEC: Rust's type checking
EXEC: Rust HIR/THIR -> MIR conversion
EXEC: Rust's lifetime/borrow checking for non-ghost (exec) code
GHOST: If there were no EXEC errors, but there were GHOST lifetime/borrow checking errors, print the GHOST lifetime/borrow checking errors
EXEC: Rust compilation to machine code (if --compile is set)

To avoid having to run the EXEC lifetime/borrow checking before verification,
which would add latency before verification,
we use the synthetic code ownership/lifetime/borrow checking in lifetime.rs to perform
a quick early test for ownership/lifetime/borrow checking on all code (even pure exec code).
If this detects any ownership/lifetime/borrow errors, the implementation skips verification
and gives the EXEC rustc a chance to run,
on the theory that the EXEC rustc will generate better error messages
for any exec ownership/lifetime/borrow errors.
The GHOST lifetime/borrow errors are printed only if the EXEC rustc finds no errors.

In the long run, we'd like to move to a model where rustc only runs once on the original source code.
This would avoid the complex interleaving above and avoid needing to use lifetime.rs
for all functions (it would only be needed for functions with tracked data in proof code).
*/
struct CompilerCallbacksEraseMacro {
    pub do_compile: bool,
    pub override_stability: bool,
    /// `-V fip-lint`
    pub fip_lint: bool,
    /// the SVH of the compiled crate
    pub crate_hash: Option<u128>,
    /// -V alloc-check (`fip_mir`'s checks run only then)
    pub alloc_check: bool,
    /// see `Verifier::alloc_checked_deps`
    pub alloc_checked_deps: Vec<(String, u128)>,
    /// see `Verifier::alloc_checked_strict_fns`
    pub alloc_checked_strict_fns: Vec<String>,
    /// see `Verifier::alloc_no_drop_fns`
    pub alloc_no_drop_fns: Vec<String>,
    /// see `Verifier::alloc_local_encapsulates_fns`
    pub alloc_local_encapsulates_fns: Vec<String>,
    /// see `Verifier::alloc_local_dealloc_bounded_fns`
    pub alloc_local_dealloc_bounded_fns:
        Vec<(crate::fip_mir::CountedBodyKey, Vec<crate::fip_mir::DropSiteKey>)>,
    /// see `Verifier::alloc_local_drop_rule_fns`
    pub alloc_local_drop_rule_fns: Vec<String>,
    /// see `Verifier::alloc_local_fip_fns`
    pub alloc_local_fip_fns: Vec<(crate::fip_mir::CountedBodyKey, bool, String)>,
    /// see `Verifier::alloc_verified_inputs`
    pub alloc_verified_inputs: Option<crate::verifier::VerifiedInputs>,
    /// see `Verifier::exec_types`
    pub exec_types: Option<crate::exec_types::ExecTypes>,
    /// what this compilation's file loader read, when compared with the verification's
    pub alloc_file_reads: Option<crate::file_loader::FileReads>,
    /// where this pass writes its dep-info (combined with the first pass's: see `combine_dep_info`)
    pub second_pass_dep_info: Option<std::path::PathBuf>,
}

impl rustc_driver::Callbacks for CompilerCallbacksEraseMacro {
    // Adding `override_stability` and `stable_attr` functions is a hacky solution specifically for verifying core,
    // to fix an issue with stability attributes.
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        if self.alloc_verified_inputs.is_some() && config.file_loader.is_none() {
            let reads = crate::file_loader::FileReads::default();
            config.file_loader =
                Some(Box::new(crate::file_loader::RecordingFileLoader { reads: reads.clone() }));
            self.alloc_file_reads = Some(reads);
        }
        if self.override_stability {
            config.override_queries = Some(|_session, providers| {
                providers.queries.hir_attr_map = |tcx, owner_id| {
                    let mut map = (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.hir_attr_map)(
                        tcx, owner_id,
                    );
                    if needs_stable_attr(tcx, owner_id) && !has_stable_attr(&map, owner_id) {
                        map = add_stable_attr(tcx, owner_id, map);
                    }
                    map
                };
            });
        }
    }

    fn after_expansion<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        if tcx.sess.opts.output_types.contains_key(&OutputType::DepInfo) {
            if let OutFileName::Real(path) = tcx.output_filenames(()).path(OutputType::DepInfo) {
                self.second_pass_dep_info = Some(path);
            }
        }
        rustc_driver::Compilation::Continue
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        // (only a crate that others can link with has an SVH: rustc computes it only then; and
        // with -V alloc-check, which makes it the HIR-based one, known at this point)
        if tcx.sess.opts.unstable_opts.metadata_crate_hash == false
            && tcx.needs_metadata()
            && tcx.needs_hir_hash()
        {
            self.crate_hash = Some(tcx.crate_hash(rustc_hir::def_id::LOCAL_CRATE).as_u128());
        }
        // -V alloc-check: the compiled program must be built from what was verified: the same
        // source files of the crate (one that is changed in between, or that only the compilation
        // reads, as through a macro that tells the two apart, would make them differ; the
        // verification may read more, as an `include!` in code that is erased) and the same cfgs
        if let Some(verified) = &self.alloc_verified_inputs {
            let compiled = crate::verifier::VerifiedInputs::of(tcx, self.alloc_file_reads.as_ref());
            let differences = verified.differences(&compiled, tcx);
            if !differences.is_empty() {
                tcx.dcx().err(format!(
                    "-V alloc-check: the compiled program would be built from other input than the one Verus verified: {}",
                    differences.join("; ")
                ));
                return rustc_driver::Compilation::Stop;
            }
        }
        // The compiled program's exec code must have the types that Verus verified (see
        // `exec_types`)
        if let Some(verified) = &self.exec_types {
            let differences = verified.differences(tcx);
            if !differences.is_empty() {
                for (span, message) in differences {
                    tcx.dcx().span_err(span, message);
                }
                return rustc_driver::Compilation::Stop;
            }
        }
        // -V alloc-check, `#[verifier::fip]`: the drops of the compiled program (see `fip_mir`)
        if self.alloc_check {
            crate::fip_mir::check_fip_crate(
                tcx,
                &self.alloc_checked_deps,
                &self.alloc_checked_strict_fns,
                &self.alloc_no_drop_fns,
                &self.alloc_local_encapsulates_fns,
                &self.alloc_local_dealloc_bounded_fns,
                &self.alloc_local_drop_rule_fns,
                &self.alloc_local_fip_fns,
            );
        }
        if self.fip_lint {
            crate::fip_mir::lint_tail_calls(tcx);
        }
        if tcx.dcx().has_errors().is_some() {
            return rustc_driver::Compilation::Stop;
        }
        if self.do_compile {
            rustc_driver::Compilation::Continue
        } else {
            rustc_driver::Compilation::Stop
        }
    }
}

/// Captures the verification and compilation time
pub struct Stats {
    /// time spent in rustc for parsing, initialization, macro expansion, etc.
    /// (from run_compiler until we enter the `after_expansion` callback)
    pub time_rustc: Duration,
    /// time it took to verify the crate (this includes VIR generation, SMT solving, etc.)
    pub time_verify: Duration,
    /// time for lifetime/borrow checking
    pub time_trait_conflicts: Duration,
    /// compilation time
    pub time_compile: Duration,
}

/// What the second rustc pass (the one that erases ghost code and compiles) leaves for `run`
#[derive(Default)]
pub(crate) struct SecondPassOutput {
    /// the SVH of the compiled crate (-V alloc-check: see `Verifier::finish_alloc_checked_export`)
    pub crate_hash: Option<u128>,
    /// where the pass wrote its dep-info, to be combined with the first pass's
    pub dep_info: Option<std::path::PathBuf>,
}

pub(crate) fn run_with_erase_macro_compile(
    mut rustc_args: Vec<String>,
    do_compile: bool,
    vstd: Vstd,
    fip_lint: bool,
    alloc_check: bool,
    alloc_checked_deps: Vec<(String, u128)>,
    alloc_checked_strict_fns: Vec<String>,
    alloc_no_drop_fns: Vec<String>,
    alloc_local_encapsulates_fns: Vec<String>,
    alloc_local_dealloc_bounded_fns: Vec<(
        crate::fip_mir::CountedBodyKey,
        Vec<crate::fip_mir::DropSiteKey>,
    )>,
    alloc_local_drop_rule_fns: Vec<String>,
    alloc_local_fip_fns: Vec<(crate::fip_mir::CountedBodyKey, bool, String)>,
    alloc_verified_inputs: Option<crate::verifier::VerifiedInputs>,
    exec_types: Option<crate::exec_types::ExecTypes>,
) -> Result<SecondPassOutput, ()> {
    let mut callbacks = CompilerCallbacksEraseMacro {
        do_compile,
        fip_lint,
        override_stability: matches!(vstd, Vstd::IsCore | Vstd::ImportedViaCore),
        crate_hash: None,
        alloc_check,
        alloc_checked_deps,
        alloc_checked_strict_fns,
        alloc_no_drop_fns,
        alloc_local_encapsulates_fns,
        alloc_local_dealloc_bounded_fns,
        alloc_local_drop_rule_fns,
        alloc_local_fip_fns,
        alloc_verified_inputs,
        exec_types,
        alloc_file_reads: None,
        second_pass_dep_info: None,
    };
    rustc_args.extend(["--cfg", "verus_only", "--cfg", "verus_keep_ghost"].map(|s| s.to_string()));
    if matches!(vstd, Vstd::IsCore | Vstd::ImportedViaCore) {
        rustc_args.extend(["--cfg", "verus_verify_core"].map(|s| s.to_string()));
    } else if vstd == Vstd::NoVstd {
        rustc_args.extend(["--cfg", "verus_no_vstd"].map(|s| s.to_string()));
    }
    let allow = &[
        "unused_imports",
        "unused_variables",
        "unused_assignments",
        "unreachable_patterns",
        "unused_parens",
        "unused_braces",
        "dead_code",
        "unreachable_code",
        "unused_mut",
        "unused_labels",
        "unused_attributes",
        "non_shorthand_field_patterns", // The verus macro rewrites the shorthand syntax `MyStruct { field_name }`
                                        // to `MyStruct { field_name: field_name }`, which triggers this lint warning
    ];
    for a in allow {
        rustc_args.extend(["-A", a].map(|s| s.to_string()));
    }
    run_compiler(rustc_args, true, true, &mut callbacks)?;
    Ok(SecondPassOutput {
        crate_hash: callbacks.crate_hash,
        dep_info: callbacks.second_pass_dep_info,
    })
}

pub struct VerusRoot {
    pub path: std::path::PathBuf,
    in_vargo: bool,
}

pub fn find_verusroot() -> Option<VerusRoot> {
    std::env::var("VARGO_TARGET_DIR")
        .ok()
        .and_then(|target_dir| {
            let path = std::path::PathBuf::from(&target_dir);
            Some(VerusRoot { path, in_vargo: true })
        })
        .or_else(|| {
            std::env::var("VERUS_ROOT").ok().and_then(|verusroot| {
                let mut path = std::path::PathBuf::from(&verusroot);
                if !path.is_absolute() {
                    path = std::env::current_dir().expect("working directory invalid").join(path);
                }
                Some(VerusRoot { path, in_vargo: false })
            })
        })
        .or_else(|| {
            let current_exe = std::env::current_exe().ok().and_then(|c| {
                if c.symlink_metadata().ok()?.is_symlink() {
                    std::fs::read_link(c).ok()
                } else {
                    Some(c)
                }
            });
            current_exe.and_then(|current| {
                current.parent().and_then(|p| {
                    let mut path = std::path::PathBuf::from(&p);
                    if let Err(missing) =
                        cargo_verus_toolchains::installed::check_required_artifacts(&path)
                    {
                        eprintln!("warning: Verus installation is incomplete; missing components:");
                        for path in missing {
                            eprintln!("  {}", path.display());
                        }
                        None
                    } else {
                        if !path.is_absolute() {
                            path = std::env::current_dir()
                                .expect("working directory invalid")
                                .join(path);
                        }
                        Some(VerusRoot { path, in_vargo: false })
                    }
                })
            })
        })
}

pub fn run(
    verifier: Verifier,
    mut rustc_args: Vec<String>,
    verus_root: Option<VerusRoot>,
    build_test_mode: bool,
) -> (Verifier, Stats, Result<(), ()>) {
    if !rustc_args.iter().any(|a| a.starts_with("--edition")) {
        // -V alloc-check: the drops of the compiled program, which the counted drops are checked
        // against, depend on the edition (Rust 2024 drops temporaries earlier)
        if verifier.args.alloc_check && !build_test_mode && verifier.via_cargo_args.is_none() {
            eprintln!(
                "warning: -V alloc-check: no `--edition` was given, so the crate is verified and compiled as Rust 2021; the drops that Verus counts depend on the edition (pass the crate's, e.g. `--edition 2024`)"
            );
        }
        rustc_args.push(format!("--edition"));
        rustc_args.push(format!("2021"));
    }
    // TODO simplify
    let verus_externs = if !build_test_mode {
        if let Some(VerusRoot { path: verusroot, in_vargo }) = verus_root {
            let externs = VerusExterns {
                verus_root: verusroot.clone(),
                has_vstd: verifier.args.vstd == Vstd::Imported,
                has_builtin: !matches!(verifier.args.vstd, Vstd::IsCore | Vstd::ImportedViaCore),
            };
            rustc_args.extend(externs.to_args());
            if in_vargo && !std::env::var("VERUS_Z3_PATH").is_ok() {
                panic!("we are in vargo, but VERUS_Z3_PATH is not set; this is a bug");
            }
            if !in_vargo { Some(externs) } else { None }
        } else {
            None
        }
    } else {
        None
    };

    let time0 = Instant::now();
    let mut rustc_args_verify = rustc_args.clone();
    rustc_args_verify.extend(["--cfg", "verus_only"].map(|s| s.to_string()));
    rustc_args_verify.extend(["--cfg", "verus_keep_ghost"].map(|s| s.to_string()));
    rustc_args_verify.extend(["--cfg", "verus_keep_ghost_body"].map(|s| s.to_string()));
    if matches!(verifier.args.vstd, Vstd::IsCore | Vstd::ImportedViaCore) {
        rustc_args_verify.extend(["--cfg", "verus_verify_core"].map(|s| s.to_string()));
    }
    // Build VIR and run verification
    let mut verifier_callbacks = VerifierCallbacksEraseMacro {
        first_pass_dep_info: None,
        verifier,
        rust_start_time: Instant::now(),
        rust_end_time: None,
        tc_start_time: None,
        tc_end_time: None,
        verus_externs,
        spans: None,
        unresolved_import_deps: std::collections::HashSet::new(),
    };
    let first_pass_result =
        run_compiler(rustc_args_verify.clone(), true, false, &mut verifier_callbacks);
    let VerifierCallbacksEraseMacro {
        verifier,
        rust_start_time,
        rust_end_time,
        tc_start_time,
        tc_end_time,
        first_pass_dep_info,
        ..
    } = verifier_callbacks;
    let time1 = Instant::now();
    let time_trait_conflicts = match (tc_start_time, tc_end_time) {
        (Some(t1), Some(t2)) => t2 - t1,
        _ => Duration::new(0, 0),
    };

    let time_rustc = match rust_end_time {
        Some(t1) => t1 - rust_start_time,
        _ => Duration::new(0, 0),
    };

    let first_pass_failed = first_pass_result.is_err() || verifier.encountered_vir_error;
    let mut verifier = verifier;
    let do_compile = verifier.compile || verifier.via_cargo_args.is_some();
    let second_pass_result = if first_pass_failed {
        Err(())
    } else if verifier.has_second_compile_pass() {
        let mut rustc_args = rustc_args;
        if verifier.args.alloc_check {
            // -V alloc-check records the SVH of the compiled crate in the exported .vir
            // (see `finish_alloc_checked_export`); since Rust 1.100 the default SVH is only
            // known once metadata is encoded, while the HIR-based one (the default before)
            // is known during analysis and is the one written into the crate's metadata
            rustc_args.push("-Zmetadata-crate-hash=no".to_string());
        }
        run_with_erase_macro_compile(
            rustc_args,
            do_compile,
            verifier.args.vstd,
            verifier.args.fip_lint,
            verifier.args.alloc_check,
            verifier.alloc_checked_deps.clone(),
            verifier.alloc_checked_strict_fns.clone(),
            verifier.alloc_no_drop_fns.clone(),
            verifier.alloc_local_encapsulates_fns.clone(),
            verifier.alloc_local_dealloc_bounded_fns.clone(),
            verifier.alloc_local_drop_rule_fns.clone(),
            verifier.alloc_local_fip_fns.clone(),
            verifier.alloc_verified_inputs.clone(),
            verifier.exec_types.clone(),
        )
    } else {
        // (no second pass: `!compile && (no_erasure_check || no_lifetime)`)
        // -V alloc-check: the drops of `#[verifier::fip]` functions and closures are only
        // checked on the compiled program's MIR, by the run that is skipped here
        // (this crate's fip bodies, as the compiled program's check would see them: not the
        // allocator runtime's, nor other crates')
        let has_fip = !verifier.alloc_local_fip_fns.is_empty();
        if has_fip {
            eprintln!(
                "error: `#[verifier::fip]` functions and closures are checked on the compiled program, which --no-lifetime and --no-erasure-check skip"
            );
            Err(())
        } else if verifier.args.alloc_check && !verifier.alloc_local_dealloc_bounded_fns.is_empty()
        {
            // (the counted drops are checked against those of the compiled program)
            eprintln!(
                "error: the implicit drops of functions with a `deallocates` bound are checked on the compiled program, which --no-lifetime and --no-erasure-check skip"
            );
            Err(())
        } else {
            Ok(SecondPassOutput::default())
        }
    };

    let time2 = if first_pass_failed { time1 } else { Instant::now() };

    // Rustc writes dep-info after after_expansion, so combine files after the passes return.
    // (also when a pass failed: the first pass's dep-info, renamed, is put back)
    let second_pass_dep_info =
        second_pass_result.as_ref().ok().and_then(|output| output.dep_info.as_ref());
    let dep_info_result = combine_dep_info(
        first_pass_dep_info.as_deref(),
        second_pass_dep_info.map(|path| path.as_path()),
    );

    let stats = Stats {
        time_rustc,
        time_verify: (time1 - time0) - time_trait_conflicts,
        time_trait_conflicts,
        time_compile: time2 - time1,
    };

    if let Err(err) = dep_info_result {
        eprintln!("error: {err}");
        return (verifier, stats, Err(()));
    }

    // Run borrow checker and compiler with #[exec] (not #[proof])
    let Ok(second_pass_output) = second_pass_result else {
        return (verifier, stats, Err(()));
    };

    // -V alloc-check: the .vir is marked as checked only once the crate it describes was built
    // (and only after everything else succeeded, including the dep-info check above)
    if let Some(crate_hash) = second_pass_output.crate_hash {
        if do_compile {
            if let Err(err) = verifier.finish_alloc_checked_export(crate_hash) {
                eprintln!("error: {}", err.note);
                return (verifier, stats, Err(()));
            }
        }
    }

    (verifier, stats, Ok(()))
}

fn combine_dep_info(
    first_pass_dep_info: Option<&std::path::Path>,
    second_pass_dep_info: Option<&std::path::Path>,
) -> Result<(), String> {
    use crate::verifier::rename_first_pass_dep_info;

    match (first_pass_dep_info, second_pass_dep_info) {
        (Some(original_first), Some(second)) => {
            let renamed_first = rename_first_pass_dep_info(original_first);
            let info_1 = rustc_dep_info::Contents::read_file(&renamed_first).map_err(|err| {
                format!(
                    "failed to read first-pass dep-info from `{}`: {err}",
                    renamed_first.display()
                )
            })?;
            let info_2 = rustc_dep_info::Contents::read_file(&second).map_err(|err| {
                format!("failed to read second-pass dep-info from `{}`: {err}", second.display())
            })?;
            // Shared dependencies must not change between verification and compilation.
            let mut checksums_changed = false;
            let mut env_vars_changed = false;
            let merged = info_1.merge(
                info_2,
                |source, meta_1, meta_2| {
                    if meta_1 != meta_2 {
                        checksums_changed = true;
                        eprintln!("dep-info checksum changed between `rustc` passes: {source}");
                    }
                    meta_1
                },
                |key, val_1, val_2| {
                    if val_1 != val_2 {
                        env_vars_changed = true;
                        eprintln!("dep-info env var changed between `rustc` passes: {key}");
                    }
                    val_1
                },
            );
            if checksums_changed || env_vars_changed {
                return Err(format!(
                    "dep-info changes were detected between `rustc` passes, for details compare {} and {}",
                    renamed_first.display(),
                    second.display()
                ));
            }
            merged.write_file(&second).map_err(|err| {
                format!("failed to write combined dep-info to `{}`: {err}", second.display())
            })?;
            std::fs::remove_file(&renamed_first).unwrap_or_else(|err| {
                eprintln!("warning: failed to remove `{}`: {err}", renamed_first.display())
            });
        }
        (Some(original_first), None) => {
            let renamed_first = rename_first_pass_dep_info(original_first);
            std::fs::rename(renamed_first, original_first).map_err(|err| {
                format!("failed to restore dep-info `{}`: {err}", original_first.display())
            })?;
        }
        (None, Some(second)) => {
            return Err(format!(
                "second-pass dep-info `{}` has no corresponding first-pass dep-info",
                second.display()
            ));
        }
        (None, None) => {}
    }
    Ok(())
}

fn stable_attr(span: Span) -> Attribute {
    use rustc_hir::*;
    Attribute::Parsed(AttributeKind::Stability {
        stability: Stability {
            level: StabilityLevel::Unstable {
                reason: rustc_hir::attrs::UnstableReason::Default,
                issue: None,
                implied_by: None,
                old_name: None,
            },
            feature: sym::rustc_private,
        },
        span,
    })
}

fn has_stable_attr(attrmap: &AttributeMap, owner_id: OwnerId) -> bool {
    let hir_id = HirId::from(owner_id);
    match attrmap.map.get(&hir_id.local_id) {
        None => false,
        Some(attrs) => {
            attrs.iter().any(|a| matches!(a, Attribute::Parsed(AttributeKind::Stability { .. })))
        }
    }
}

fn add_stable_attr<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_id: OwnerId,
    attrmap: &'tcx AttributeMap,
) -> &'tcx AttributeMap<'tcx> {
    let hir_id = HirId::from(owner_id);

    let mut m = AttributeMap {
        map: attrmap.map.clone(),
        define_opaque: attrmap.define_opaque.clone(),
        opt_hash: attrmap.opt_hash.clone(),
    };

    let mut attrs = match m.map.get(&hir_id.local_id) {
        None => vec![],
        Some(attrs) => attrs.to_vec(),
    };

    let span = tcx.hir_span(hir_id);
    attrs.push(stable_attr(span));

    m.map.insert(hir_id.local_id, Box::leak(attrs.into_boxed_slice()));
    Box::leak(Box::new(m))
}

fn needs_stable_attr<'tcx>(tcx: TyCtxt<'tcx>, owner_id: OwnerId) -> bool {
    let owner = tcx.hir_owner_node(owner_id);
    match owner {
        OwnerNode::Item(_item) => true,
        OwnerNode::ForeignItem(_item) => false,
        OwnerNode::TraitItem(_item) => true,
        OwnerNode::ImplItem(_item) => {
            let hir_id = HirId::from(owner_id);
            let parent = tcx.hir_get_parent_item(hir_id);
            match tcx.hir_owner_node(parent) {
                OwnerNode::Item(item) => match &item.kind {
                    ItemKind::Impl(impll) => !impll.of_trait.is_some(),
                    _ => panic!("add_stable_attr"),
                },
                _ => panic!("add_stable_attr"),
            }
        }
        OwnerNode::Crate(_item) => false,
        OwnerNode::Synthetic => false,
    }
}
