use crate::ast::{
    Axiom, BinaryOp, BindX, Constant, Decl, DeclX, Expr, ExprX, Ident, MultiOp, Quant, Query,
    Stmt, StmtX, TypX, UnaryOp,
};
use crate::ast_util::{ident_var, mk_and, mk_nat, mk_neg, mk_not};
use crate::context::{
    AbductiveCandidate, AssertionInfo, AxiomInfo, Context, ContextState, ReasonUnknown, SmtSolver,
    TriageOutcome, TriageRow, ValidityResult,
};
use crate::def::{GLOBAL_PREFIX_LABEL, PREFIX_LABEL};
use crate::messages::{ArcDynMessage, Diagnostics};
pub use crate::model::{Model, ModelDef};
use std::collections::HashMap;
use std::sync::Arc;

/// Label each assertion in `expr`, recording it in `infos`. `guards` are the guards of the
/// isolated proofs (`Context::set_partitions`): an assertion on the right of `g ==> ..`, for a
/// guard `g`, is in the partition of the innermost such guard (`AssertionInfo::partition`),
/// and any other assertion in no isolated partition (`None`).
fn label_asserts<'ctx>(
    context: &mut Context,
    infos: &mut Vec<AssertionInfo>,
    axiom_infos: &mut Vec<AxiomInfo>,
    guards: &HashMap<Ident, usize>,
    partition: Option<usize>,
    expr: &Expr,
) -> Expr {
    match &**expr {
        ExprX::Binary(op @ BinaryOp::Implies, lhs, rhs)
        | ExprX::Binary(op @ BinaryOp::Eq, lhs, rhs) => {
            // asserts are on rhs of =>
            // (slight hack to also allow rhs of == for quantified function definitions)
            let partition = match (op, &**lhs) {
                (BinaryOp::Implies, ExprX::Var(x)) => guards.get(x).copied().or(partition),
                _ => partition,
            };
            Arc::new(ExprX::Binary(
                op.clone(),
                lhs.clone(),
                label_asserts(context, infos, axiom_infos, guards, partition, rhs),
            ))
        }
        ExprX::Multi(op @ MultiOp::And, exprs) | ExprX::Multi(op @ MultiOp::Or, exprs) => {
            let mut exprs_vec: Vec<Expr> = Vec::new();
            for expr in exprs.iter() {
                exprs_vec.push(label_asserts(context, infos, axiom_infos, guards, partition, expr));
            }
            Arc::new(ExprX::Multi(*op, Arc::new(exprs_vec)))
        }
        ExprX::Bind(bind, body) => match &**bind {
            BindX::Quant(Quant::Forall, _, _, _) => Arc::new(ExprX::Bind(
                bind.clone(),
                label_asserts(context, infos, axiom_infos, guards, partition, body),
            )),
            _ => expr.clone(),
        },
        ExprX::LabeledAssertion(assert_id, error, filter, expr) => {
            let label = Arc::new(PREFIX_LABEL.to_string() + &infos.len().to_string());
            let decl = Arc::new(DeclX::Const(label.clone(), Arc::new(TypX::Bool)));
            let assertion_info = AssertionInfo {
                assert_id: assert_id.clone(),
                error: error.clone(),
                label: label.clone(),
                filter: filter.clone(),
                decl,
                disabled: false,
                partition,
                excluded: false,
            };
            infos.push(assertion_info);
            let lhs = Arc::new(ExprX::Var(label));
            Arc::new(ExprX::Binary(
                BinaryOp::Implies,
                lhs,
                label_asserts(context, infos, axiom_infos, guards, partition, expr),
            ))
        }
        ExprX::LabeledAxiom(labels, filter, expr) => {
            let count = context.axiom_infos_count;
            context.axiom_infos_count += 1;
            let label = Arc::new(GLOBAL_PREFIX_LABEL.to_string() + &count.to_string());
            let decl = Arc::new(DeclX::Const(label.clone(), Arc::new(TypX::Bool)));
            let axiom_info = AxiomInfo {
                labels: labels.clone(),
                label: label.clone(),
                filter: filter.clone(),
                decl,
            };
            axiom_infos.push(axiom_info);
            let lhs = Arc::new(ExprX::Var(label));
            Arc::new(ExprX::Binary(
                BinaryOp::Implies,
                lhs,
                label_asserts(context, infos, axiom_infos, guards, partition, expr),
            ))
        }
        _ => expr.clone(),
    }
}

/// In SMT-LIB, functions applied to zero arguments are considered constants.
/// REVIEW: maybe AIR should follow this design for consistency.
/// Parses the single-line abductive payload that `lu-smt` emits on
/// the line right after a literal `abductive` verdict.  Schema is
/// pinned by Y4 `smt-cross-validation-tracker.md` §9 and matches
/// the engine's `adsmt-abduce::rank::RankedCandidate` +
/// `Candidate { hypotheses, explanations, sources }` 1:1.  All
/// fields are required (`null` is only allowed inside the
/// `explanations` array's per-hypothesis slot).
fn parse_abductive_candidates_line(line: &str) -> Result<Vec<AbductiveCandidate>, String> {
    let root: serde_json::Value =
        serde_json::from_str(line).map_err(|e| format!("not valid JSON: {}", e))?;
    let array = root
        .get("abductive_candidates")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| "top-level object missing `abductive_candidates` array".to_string())?;
    array
        .iter()
        .map(|entry| -> Result<AbductiveCandidate, String> {
            let rank = entry
                .get("rank")
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| "candidate missing `rank` (non-negative integer)".to_string())?
                as u32;
            let score = entry
                .get("score")
                .and_then(serde_json::Value::as_f64)
                .ok_or_else(|| "candidate missing `score` (number)".to_string())?;
            let hypotheses = entry
                .get("hypotheses")
                .and_then(serde_json::Value::as_array)
                .ok_or_else(|| "candidate missing `hypotheses` array".to_string())?
                .iter()
                .map(|h| {
                    h.as_str()
                        .map(str::to_string)
                        .ok_or_else(|| "hypothesis entry is not a string".to_string())
                })
                .collect::<Result<Vec<_>, _>>()?;
            let explanations = entry
                .get("explanations")
                .and_then(serde_json::Value::as_array)
                .ok_or_else(|| "candidate missing `explanations` array".to_string())?
                .iter()
                .map(|e| -> Result<Option<String>, String> {
                    if e.is_null() {
                        Ok(None)
                    } else {
                        e.as_str()
                            .map(|s| Some(s.to_string()))
                            .ok_or_else(|| {
                                "explanation entry is neither a string nor null".to_string()
                            })
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            let sources = entry
                .get("sources")
                .and_then(serde_json::Value::as_array)
                .ok_or_else(|| "candidate missing `sources` array".to_string())?
                .iter()
                .map(|s| {
                    s.as_str()
                        .map(str::to_string)
                        .ok_or_else(|| "source entry is not a string".to_string())
                })
                .collect::<Result<Vec<_>, _>>()?;
            if hypotheses.len() != explanations.len() || hypotheses.len() != sources.len() {
                return Err(format!(
                    "candidate lock-step lists out of sync: hypotheses={} explanations={} sources={}",
                    hypotheses.len(),
                    explanations.len(),
                    sources.len(),
                ));
            }
            Ok(AbductiveCandidate {
                rank,
                score,
                hypotheses,
                explanations,
                sources,
            })
        })
        .collect()
}

fn elim_zero_args_expr(expr: &Expr) -> Expr {
    crate::visitor::map_expr_visitor(expr, &mut |expr| match &**expr {
        ExprX::Apply(x, es) if es.len() == 0 => Arc::new(ExprX::Var(x.clone())),
        _ => expr.clone(),
    })
}

pub(crate) fn smt_add_decl<'ctx>(context: &mut Context, decl: &Decl) {
    match &**decl {
        DeclX::Sort(_) | DeclX::Datatypes(_) | DeclX::Const(_, _) | DeclX::Fun(_, _, _) => {
            context.smt_log.log_decl(decl);
        }
        DeclX::Var(_, _) => {}
        DeclX::Axiom(Axiom { named, expr }) => {
            let expr = elim_zero_args_expr(expr);
            let mut infos: Vec<AssertionInfo> = Vec::new();
            let mut axiom_infos: Vec<AxiomInfo> = Vec::new();
            let labeled_expr =
                label_asserts(context, &mut infos, &mut axiom_infos, &HashMap::new(), None, &expr);
            if let Some(obs) = &context.air_observer {
                obs.borrow_mut().on_axiom_decl(&labeled_expr);
            }
            for info in axiom_infos {
                crate::typecheck::add_decl(context, &info.decl, true).unwrap();
                context
                    .axiom_infos
                    .insert(info.label.clone(), Arc::new(info.clone()))
                    .expect("internal error: duplicate assert_info");
                smt_add_decl(context, &info.decl);
            }
            context.smt_log.log_assert(named, &labeled_expr);
        }
    }
}

impl SmtSolver {
    /// The `(get-info :reason-unknown)` responses that mean "the solver hit its
    /// resource/time budget".  These vary across Z3 versions.
    pub fn reason_unknown_canceled_strs(&self) -> &'static [&'static str] {
        match self {
            SmtSolver::Z3 | SmtSolver::OxiZ => &[
                "(:reason-unknown \"canceled\")",
                "(:reason-unknown \"max. resource limit exceeded\")",
            ],
            SmtSolver::Cvc5 => &["(:reason-unknown resourceout)"],
            SmtSolver::Adsmt => &["(:reason-unknown \"canceled\")"],
        }
    }

    pub fn reason_unknown_incomplete_str(&self) -> &str {
        match self {
            SmtSolver::Z3 | SmtSolver::OxiZ => "(:reason-unknown \"(incomplete",
            SmtSolver::Cvc5 => "(:reason-unknown incomplete)",
            SmtSolver::Adsmt => "(:reason-unknown \"(incomplete",
        }
    }
}

pub type ReportLongRunning<'a> =
    (std::time::Duration, Box<dyn FnMut(std::time::Duration, bool) -> () + 'a>);

const GET_VERSION_RESPONSE_PREFIX: &str = "(:version";

/// Extracts the version number from a `(get-info :version)` response.
/// Z3 built with a git hash appends a suffix: `(:version "4.16.0 - build hashcode ...")`
pub(crate) fn parse_version_response(line: &str) -> Option<&str> {
    let value = line.strip_prefix(GET_VERSION_RESPONSE_PREFIX)?;
    let value = value.trim_end().strip_suffix(')').unwrap_or(value);
    value.trim_matches(&[' ', '"'][..]).split_whitespace().next()
}

/// `ValidityResult::UnexpectedOutput` for a line of the solver's reply that Verus does not
/// expect. An error the solver reports, `(error "..")`, can run over many lines (Z3 lists the
/// legal parameters after an unknown one); its first line says what the error is.
fn unexpected_output(line: &str) -> ValidityResult {
    if line.starts_with("(error") {
        ValidityResult::UnexpectedOutput(format!("the SMT solver reported an error: {}", line))
    } else {
        ValidityResult::UnexpectedOutput(format!("unexpected output from the SMT solver: {}", line))
    }
}

/// The first line of an error that the solver reported in its reply, if it reported one
fn solver_error(smt_output: &[String]) -> Option<ValidityResult> {
    smt_output.iter().find(|line| line.starts_with("(error")).map(|line| unexpected_output(line))
}

/// Ask the solver why it answered `unknown`.
fn smt_get_reason_unknown(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
) -> Result<ReasonUnknown, ValidityResult> {
    context.smt_log.log_get_info("reason-unknown");
    let smt_data = context.smt_log.take_pipe_data();
    let smt_output = context.get_smt_process().send_commands(smt_data);

    // `(:reason-unknown "(incomplete quantifiers)")` -> `(incomplete quantifiers)`
    fn reason_text(line: &str) -> String {
        let text = line.strip_prefix("(:reason-unknown").unwrap_or(line);
        let text = text.strip_suffix(')').unwrap_or(text);
        text.trim().trim_matches('"').to_string()
    }

    let mut reason = None;
    for line in smt_output {
        if context.solver.reason_unknown_canceled_strs().iter().any(|s| line == *s) {
            assert!(reason == None);
            reason = Some(ReasonUnknown::Canceled);
        } else if line == "(:reason-unknown \"unknown\")" {
            // it appears this sometimes happens when rlimit is exceeded
            assert!(reason == None);
            reason = Some(ReasonUnknown::Unknown);
        } else if line.starts_with(context.solver.reason_unknown_incomplete_str()) {
            assert!(reason == None);
            reason = Some(ReasonUnknown::Incomplete(reason_text(&line)));
        } else if line
            == "(:reason-unknown \"smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)\")"
        {
            // longer message shows up when there's no push/pop around the query
            assert!(reason == None);
            reason = Some(ReasonUnknown::Incomplete("(incomplete quantifiers)".to_string()));
        } else if line.starts_with("(:reason-unknown") {
            // A reason that Verus does not know, such as one from a solver version that it does
            // not support, from an `--smt-option` (`smt.max_conflicts`: "max-conflicts-reached"),
            // or Z3's longer message for an arithmetic it gave up on when there's no push/pop
            // ("smt tactic failed to show goal to be sat/unsat (incomplete (theory arithmetic))").
            // The query is not proved; say why.
            return Err(ValidityResult::UnexpectedOutput(format!(
                "the SMT solver answered `unknown`, for a reason that Verus does not recognize: {}",
                reason_text(&line)
            )));
        } else if context.ignore_unexpected_smt {
            diagnostics.report(&context.message_interface.bare(
                crate::messages::MessageLevel::Warning,
                format!("warning: unexpected SMT output: {}", line).as_str(),
            ));
        } else {
            return Err(unexpected_output(&line));
        }
    }
    match reason {
        Some(reason) => Ok(reason),
        None => Err(ValidityResult::UnexpectedOutput(
            "the SMT solver answered `unknown`, and gave no reason".to_string(),
        )),
    }
}

pub(crate) fn smt_check_assertion<'ctx>(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
    mut infos: Vec<AssertionInfo>,
    air_model: Model,
    only_check_earlier: bool,
    report_long_running: Option<&mut ReportLongRunning>,
) -> ValidityResult {
    let disabled_expr = if only_check_earlier {
        // disable all labels that come after the first known error
        let mut disabled: Vec<Expr> = Vec::new();
        let mut found_disabled = false;
        let mut found_enabled = false;
        for info in infos.iter_mut() {
            if info.excluded {
                // in another partition: already disabled in this partition's scope, and not a
                // reported error
                continue;
            }
            if found_disabled && !info.disabled {
                info.disabled = true;
                disabled.push(mk_not(&ident_var(&info.label)));
            }
            if info.disabled {
                found_disabled = true;
            } else {
                found_enabled = true;
            }
        }
        if only_check_earlier && !found_enabled {
            // no earlier assertions to check
            return ValidityResult::Valid(crate::context::UsageInfo::None);
        }
        Some(mk_and(&disabled))
    } else {
        None
    };

    context.smt_log.log_get_info("version");
    let smt_init_start_time = std::time::Instant::now();
    let smt_data = context.smt_log.take_pipe_data();
    let early_smt_output = context.get_smt_process().send_commands(smt_data);
    context.time_smt_init += smt_init_start_time.elapsed();
    for line in early_smt_output {
        if let Some(version) = parse_version_response(&line) {
            if let Some(expected_version) = &context.expected_solver_version {
                if version != expected_version.as_str() {
                    let solver = context.solver.name();
                    diagnostics.report(&context.message_interface.unexpected_solver_version(
                        solver,
                        &expected_version,
                        version,
                    ));
                    panic!(
                        "The verifier expects {} version \"{}\", found version \"{}\"",
                        solver, expected_version, version
                    );
                }
            }
        } else if context.ignore_unexpected_smt {
            diagnostics.report(&context.message_interface.bare(
                crate::messages::MessageLevel::Warning,
                format!("warning: unexpected SMT output: {}", line).as_str(),
            ));
        } else {
            return unexpected_output(&line);
        }
    }

    if let Some(disabled_expr) = disabled_expr {
        context.smt_log.log_assert(&None, &disabled_expr);
    }

    if context.solver.is_z3_compatible() || matches!(context.solver, SmtSolver::Adsmt) {
        // Adsmt's lu-smt option dispatcher recognises
        // `(set-option :rlimit N)` and routes it into
        // `check_sat_with_deadline`, so the same emit path serves
        // both Z3 / OxiZ and Adsmt; only Cvc5 takes its limit at
        // process spawn instead.
        context.smt_log.log_set_option("rlimit", &context.rlimit.to_string());
        context.set_solver_option_u32("rlimit", context.rlimit, false);
    }

    context.smt_log.log_word("check-sat");

    // Run SMT solver
    let smt_run_start_time = std::time::Instant::now();
    let smt_data = context.smt_log.take_pipe_data();
    let commands_handle = context.get_smt_process().send_commands_async(smt_data);
    let smt_output = if let Some((report_threshold, report_fn)) = report_long_running {
        match commands_handle.wait_timeout(*report_threshold) {
            Ok(smt_output) => smt_output,
            Err(handle) => {
                report_fn(smt_run_start_time.elapsed(), false);
                let smt_output = handle.wait();
                report_fn(smt_run_start_time.elapsed(), true);
                smt_output
            }
        }
    } else {
        commands_handle.wait()
    };
    context.time_smt_run += smt_run_start_time.elapsed();

    enum SmtOutput {
        Unsat,
        Sat,
        Unknown,
        /// adsmt-only 4th verdict.  `lu-smt` prints the literal
        /// `abductive` followed by a single-line JSON object on the
        /// very next line — schema is pinned by Y4
        /// `smt-cross-validation-tracker.md` §9 and matches
        /// `adsmt-abduce::rank::RankedCandidate` +
        /// `Candidate { hypotheses, explanations, sources }` 1:1.
        Abductive(Vec<AbductiveCandidate>),
    }

    // Process SMT results
    let mut unsat: Option<SmtOutput> = None;
    let mut expect_abductive_json = false;
    for line in smt_output {
        if expect_abductive_json {
            match parse_abductive_candidates_line(&line) {
                Ok(candidates) => {
                    unsat = Some(SmtOutput::Abductive(candidates));
                }
                Err(why) => {
                    return ValidityResult::UnexpectedOutput(format!(
                        "malformed adsmt abductive JSON ({}): {}",
                        why, line
                    ));
                }
            }
            expect_abductive_json = false;
        } else if line == "unsat" {
            assert!(unsat.is_none());
            unsat = Some(SmtOutput::Unsat);
        } else if line == "sat" {
            assert!(unsat.is_none());
            unsat = Some(SmtOutput::Sat);
        } else if line == "unknown" || line == "cvc5 interrupted by timeout." {
            assert!(unsat.is_none());
            unsat = Some(SmtOutput::Unknown);
        } else if line == "abductive" && matches!(context.solver, SmtSolver::Adsmt) {
            assert!(unsat.is_none());
            // The next line of stdout is the lu-smt single-line JSON
            // payload describing the ranked candidates.  Switch the
            // loop into "expect JSON" mode so we route it to the
            // parser rather than the unexpected-output path.
            expect_abductive_json = true;
        } else if context.ignore_unexpected_smt {
            diagnostics.report(&context.message_interface.bare(
                crate::messages::MessageLevel::Warning,
                format!("warning: unexpected SMT output: {}", line).as_str(),
            ));
        } else {
            return unexpected_output(&line);
        }
    }
    if expect_abductive_json {
        return ValidityResult::UnexpectedOutput(
            "adsmt emitted `abductive` verdict but no JSON payload followed".to_string(),
        );
    }

    if context.solver.is_z3_compatible() || matches!(context.solver, SmtSolver::Adsmt) {
        // Clear the deadline on adsmt the same way we clear it on
        // Z3/OxiZ — lu-smt treats `:rlimit 0` as "unlimited".
        context.smt_log.log_set_option("rlimit", "0");
        context.set_solver_option_u32("rlimit", 0, false);
    }

    let Some(unsat) = unsat else {
        return ValidityResult::UnexpectedOutput(
            "the SMT solver gave no answer (sat/unsat/unknown) to `(check-sat)`".to_string(),
        );
    };

    enum ResultDetermination<T> {
        Determined(ValidityResult),
        Undetermined(T),
    }

    let unsat_result = match unsat {
        SmtOutput::Unsat => ResultDetermination::Undetermined(true),
        SmtOutput::Sat => ResultDetermination::Undetermined(false),
        SmtOutput::Abductive(candidates) => {
            // adsmt's 4th verdict.  The candidates are propagated
            // verbatim through `ValidityResult::Abductive` so the
            // Verus reporter (P-vb.7) can emit them under the
            // `-V report-abductive-on-unknown` flag.  Mark the
            // context state mirroring the other terminal-but-
            // not-decided paths (Canceled).
            context.state = ContextState::Canceled;
            ResultDetermination::Determined(ValidityResult::Abductive { candidates })
        }
        SmtOutput::Unknown => {
            let reason = match smt_get_reason_unknown(context, diagnostics) {
                Ok(reason) => reason,
                Err(e) => return e,
            };
            match reason {
                ReasonUnknown::Canceled | ReasonUnknown::Unknown => {
                    context.state = ContextState::Canceled;
                    // Notify observer of timeout/cancellation
                    if let Some(obs) = &context.query_result_observer {
                        obs.borrow_mut().on_check_valid_result(
                            &mut crate::query_result_observer::CheckValidResult::Timeout {
                                assert_id: &None,
                            },
                        );
                    }
                    ResultDetermination::Determined(ValidityResult::Canceled)
                }
                ReasonUnknown::Incomplete(_) => ResultDetermination::Undetermined(false),
            }
        }
    };

    match unsat_result {
        ResultDetermination::Determined(r) => r,
        ResultDetermination::Undetermined(true) => {
            context.state = ContextState::FoundResult;

            let usage_info = if context.usage_info_enabled {
                context.smt_log.log_word("get-unsat-core");

                let smt_data = context.smt_log.take_pipe_data();
                let smt_output = context.get_smt_process().send_commands(smt_data);

                let mut smt_output = smt_output.into_iter();
                let unsat_core_str =
                    smt_output.next().expect("expected one line in the unsat core output");
                assert!(smt_output.next().is_none());

                let fun_names: Vec<Ident> = unsat_core_str
                    .strip_prefix('(')
                    .expect("invalid unsat core")
                    .strip_suffix(')')
                    .expect("invalid unsat core")
                    .split_terminator(' ')
                    .map(|x| Arc::new(x.to_owned()))
                    .collect();
                crate::context::UsageInfo::UsedAxioms(fun_names)
            } else {
                crate::context::UsageInfo::None
            };

            if let (Some(obs), false) = (&context.query_result_observer, context.in_partition) {
                let assert_ids: Vec<Option<crate::ast::AssertId>> =
                    infos.iter().map(|info| info.assert_id.clone()).collect();
                obs.borrow_mut().on_check_valid_result(
                    &mut crate::query_result_observer::CheckValidResult::Valid {
                        assert_ids: &assert_ids,
                        usage_info: &usage_info,
                    },
                );
            }

            ValidityResult::Valid(usage_info)
        }
        ResultDetermination::Undetermined(false) => {
            if context.single_check_query {
                // one obligation: nothing to localize, report it at the query level
                context.state = ContextState::FoundInvalid(infos, None);
                ValidityResult::Invalid(None, None, None)
            } else {
                smt_get_model(context, infos, air_model)
            }
        }
    }
}

pub(crate) fn smt_get_rlimit_count(context: &mut Context) -> Result<u64, ValidityResult> {
    assert!(context.solver.is_z3_compatible()); // CVC5 and adsmt output format for statistics is different

    context.smt_log.log_get_info("all-statistics");
    let smt_data = context.smt_log.take_pipe_data();
    let smt_output = context.get_smt_process().send_commands(smt_data);
    // An error that the solver reports for a command sent before (such as an `--smt-option` it
    // does not accept, in the prelude) comes first. Check for it before parsing: only the first
    // S-expression of the reply is parsed, and an error on one line would be read as statistics.
    if let Some(error) = solver_error(&smt_output) {
        return Err(error);
    }
    let statistics = match crate::parser::parse_sexpression(&smt_output) {
        Ok(statistics) => statistics,
        Err(err) => {
            return Err(ValidityResult::UnexpectedOutput(format!(
                "unexpected statistics from the SMT solver: {}",
                err
            )));
        }
    };
    let Some(statistics) = statistics.as_list() else {
        return Err(ValidityResult::UnexpectedOutput(format!(
            "expected a list of statistics from the SMT solver"
        )));
    };
    let stats_map = statistics
        .chunks(2)
        .map(|chunk| {
            let [key, value] = chunk else {
                return Err(ValidityResult::UnexpectedOutput(format!(
                    "expected key-value pair in statistics"
                )));
            };
            let Some((key, value)) = key
                .as_atom()
                .map(|key| &key.as_str()[1..])
                .and_then(|key| value.as_atom().map(|value| (key, value.as_str())))
            else {
                return Err(ValidityResult::UnexpectedOutput(format!(
                    "expected key-value pair in statistics"
                )));
            };
            Ok((key, value))
        })
        .collect::<Result<HashMap<&str, &str>, ValidityResult>>()?;
    // `rlimit-count` may be absent (e.g. a prelude-free bit_vector query with nothing yet to count);
    // treat it as zero. This is resource accounting only, never the verification result.
    let rlimit_count = match stats_map.get("rlimit-count") {
        None => 0,
        Some(value) => {
            let Some(count) = parse_rlimit_count(value) else {
                return Err(ValidityResult::UnexpectedOutput(format!(
                    "expected rlimit-count in smt statistics"
                )));
            };
            count
        }
    };
    Ok(rlimit_count)
}

/// The value of `rlimit-count` in Z3's statistics. The count is cumulative over the solver
/// process, and once it no longer fits in 32 bits Z3 prints it as a decimal, `4296729942.00`
/// (one query that uses up an rlimit near `u32::MAX`, e.g. `--rlimit 2000`, gets there).
pub(crate) fn parse_rlimit_count(value: &str) -> Option<u64> {
    value.parse::<u64>().ok().or_else(|| {
        let count = value.parse::<f64>().ok()?;
        (count.is_finite() && count >= 0.0).then(|| count as u64)
    })
}

/// Check whether the assertion with label `infos[i].label` is violated on its own:
/// under `(push)`, disable every other still-enabled label and re-run `check-sat`.
/// `sat` means the violation is attributable to this assertion; `unsat` means the
/// label was merely assigned `true` by the solver without its assertion failing.
/// Anything else (unknown, timeout, unexpected output) is treated conservatively as
/// confirmed, so that an error is never suppressed by a solver hiccup.
fn confirm_label(context: &mut Context, infos: &Vec<AssertionInfo>, i: usize) -> bool {
    context.smt_log.log_push();
    for (j, info) in infos.iter().enumerate() {
        if j != i && !info.disabled {
            context.smt_log.log_assert(&None, &mk_not(&ident_var(&info.label)));
        }
    }
    if matches!(context.solver, SmtSolver::Z3) {
        context.smt_log.log_set_option("rlimit", &context.rlimit.to_string());
    }
    context.smt_log.log_word("check-sat");
    if matches!(context.solver, SmtSolver::Z3) {
        context.smt_log.log_set_option("rlimit", "0");
    }
    context.smt_log.log_pop();
    let smt_data = context.smt_log.take_pipe_data();
    let smt_output = context.get_smt_process().send_commands(smt_data);
    let mut result = true;
    for line in smt_output {
        if line == "unsat" {
            result = false;
        } else if line == "sat" {
            result = true;
        }
    }
    result
}

/// After `confirm_label` has run `check-sat` in its own scopes, the solver has no model of the
/// failing query. Re-establish one for the observer: in a scope where every other enabled
/// label is disabled (a model violating exactly the reported assertion), or, if the labels
/// only fail jointly, for the query as a whole. Returns whether a scope was left open, to be
/// popped after the observer has run.
fn restore_model_for_observer(context: &mut Context, infos: &Vec<AssertionInfo>, i: usize) -> bool {
    fn check_sat(context: &mut Context) -> bool {
        if matches!(context.solver, SmtSolver::Z3) {
            context.smt_log.log_set_option("rlimit", &context.rlimit.to_string());
        }
        context.smt_log.log_word("check-sat");
        if matches!(context.solver, SmtSolver::Z3) {
            context.smt_log.log_set_option("rlimit", "0");
        }
        let smt_data = context.smt_log.take_pipe_data();
        context.get_smt_process().send_commands(smt_data).iter().any(|line| line == "sat")
    }
    context.smt_log.log_push();
    for (j, info) in infos.iter().enumerate() {
        if j != i && !info.disabled {
            context.smt_log.log_assert(&None, &mk_not(&ident_var(&info.label)));
        }
    }
    if check_sat(context) {
        return true;
    }
    context.smt_log.log_pop();
    check_sat(context);
    false
}

fn smt_get_model(
    context: &mut Context,
    mut infos: Vec<AssertionInfo>,
    air_model: Model,
) -> ValidityResult {
    let mut discovered_error: Option<AssertionInfo> = None;
    let mut discovered_assert_id: Option<Option<Arc<Vec<u64>>>> = None;
    let mut discovered_additional_info: Vec<ArcDynMessage> = Vec::new();

    context.smt_log.log_word("get-model");

    let smt_data = context.smt_log.take_pipe_data();
    let smt_output = context.get_smt_process().send_commands(smt_data);

    if smt_output.iter().any(|line| line.contains("model is not available")) {
        // when we don't use incremental solving, sometime the model is not available when the z3 result is unknown
        context.state = ContextState::FoundInvalid(infos, None);
        return ValidityResult::Invalid(None, None, None);
    };

    if let Some(error) = solver_error(&smt_output) {
        return error;
    }
    let model = match crate::parser::Parser::new(context.message_interface.clone())
        .lines_to_model(&smt_output)
    {
        Ok(model) => model,
        Err(err) => {
            return ValidityResult::UnexpectedOutput(format!(
                "unexpected model from the SMT solver: {}",
                err
            ));
        }
    };
    let mut model_defs: HashMap<Ident, ModelDef> = HashMap::new();
    for def in model.iter() {
        model_defs.insert(def.name.clone(), def.clone());
    }
    // Each assertion A_i is encoded as (label_i => A_i), so a violated assertion has
    // label_i = true in the model. The converse does not hold: a label that is
    // irrelevant to the violation is unconstrained, and the solver is free to assign
    // it true as well. Z3's (partial) models leave such labels out, but cvc5 assigns a
    // value to every constant, so several labels can be true at once. When that
    // happens, confirm a candidate before reporting it: with every other enabled label
    // disabled, the query must still be satisfiable.
    //
    // The chosen label is disabled only after the `QueryResultObserver::Invalid` callback
    // below, which evaluates expressions in the model (disabling invalidates it).
    let candidates: Vec<usize> = infos
        .iter()
        .enumerate()
        .filter(|(_, info)| {
            !info.disabled
                && !info.excluded
                && model_defs.get(&info.label).map(|def| *def.body == "true").unwrap_or(false)
        })
        .map(|(i, _)| i)
        .collect();
    let needs_confirmation = candidates.len() > 1;
    let mut spurious: usize = 0;
    let mut discovered_info_index: Option<usize> = None;
    for &i in candidates.iter() {
        if needs_confirmation && !confirm_label(context, &infos, i) {
            spurious += 1;
            continue;
        }
        discovered_info_index = Some(i);
        break;
    }
    if context.debug && spurious > 0 {
        println!("ignored {} spuriously true assertion label(s) in model", spurious);
    }
    // If no candidate is confirmed (each isolated re-check can come back `unsat` when the
    // labels only fail jointly), the query itself was still satisfiable or unknown, so an
    // error must be reported: blame the first candidate, as without confirmation. This
    // affects which assertion is blamed, not whether one is.
    if discovered_info_index.is_none() {
        discovered_info_index = candidates.first().copied();
    }
    if let Some(i) = discovered_info_index {
        discovered_error = Some(infos[i].clone());
        discovered_assert_id = Some(infos[i].assert_id.clone());
    }
    let Some(discovered_error) = discovered_error else {
        // no assertion label is true in the model: report the failure without a location,
        // as when no model is available
        context.state = ContextState::FoundInvalid(infos, None);
        return ValidityResult::Invalid(None, None, None);
    };
    let mut axiom_infos: Vec<Arc<AxiomInfo>> =
        context.axiom_infos.map().values().cloned().collect();
    axiom_infos.sort_by_key(|info| info.label.clone());
    // stabilize order
    for info in axiom_infos {
        if let Some(def) = model_defs.get(&info.label) {
            if *def.body == "true"
                && (info.filter.is_none() || info.filter == discovered_error.filter)
            {
                discovered_additional_info.append(&mut info.labels.clone());
                break;
            }
        }
    }

    if context.debug {
        println!("Z3 model: {:?}", model);
    }

    // Attach the additional info to the error
    // For example, the error might be something like "precondition not satisfied"
    // (an error which comes from the air assert statement)
    // and the additional info might tell you _which_ precondition failed
    // (a label that comes from one of the axioms associated
    // to the function precondition)

    let error = discovered_error.error;
    let e = context.message_interface.append_labels(&error, &discovered_additional_info);

    // Notify the observer while the solver model is still valid.
    // `eval_bool_expr` calls `context.evaluate_bool()`, which sends `get-value` to the solver.
    // This only works before the label is disabled (which invalidates the model).
    // Clone the shared handle so `context` stays free for the eval_bool_expr closure.
    let obs = context.query_result_observer.clone();
    let scoped = match (&obs, discovered_info_index) {
        (Some(_), Some(i)) if needs_confirmation => restore_model_for_observer(context, &infos, i),
        _ => false,
    };
    if let Some(obs) = &obs {
        let assert_id = discovered_assert_id.clone().unwrap();
        obs.borrow_mut().on_check_valid_result(
            &mut crate::query_result_observer::CheckValidResult::Invalid {
                model_defs: &model_defs,
                eval_bool_expr: &mut |expr| context.evaluate_bool(expr),
                assert_id: &assert_id,
                error: &e,
            },
        );
    }

    if scoped {
        context.smt_log.log_pop();
    }
    // Disable the label for subsequent check-sat calls (this invalidates the model).
    if let Some(idx) = discovered_info_index {
        infos[idx].disabled = true;
        let disable_label = mk_not(&ident_var(&infos[idx].label));
        context.smt_log.log_assert(&None, &disable_label);
    }

    context.state = ContextState::FoundInvalid(infos, Some(air_model.clone()));
    ValidityResult::Invalid(Some(air_model), Some(e), discovered_assert_id.unwrap())
}

pub(crate) fn smt_check_query<'ctx>(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
    query: &Query,
    air_model: Model,
    report_long_running: Option<&mut ReportLongRunning>,
) -> ValidityResult {
    if !context.single_check_query {
        context.smt_log.log_push();
        context.push_name_scope();
    }

    let rlimit_count_1 = if context.solver.is_z3_compatible() {
        let rlimit_count = match smt_get_rlimit_count(context) {
            Ok(rlimit_count) => rlimit_count,
            Err(e) => return e,
        };
        Some(rlimit_count)
    } else {
        None
    };

    // add query-local declarations
    for decl in query.local.iter() {
        if let Err(err) = crate::typecheck::add_decl(context, decl, false) {
            return ValidityResult::TypeError(err);
        }
        smt_add_decl(context, decl);
    }

    // after lowering, there should be just one assertion
    let assertion = match &*query.assertion {
        StmtX::Assert(_, _, _, expr) => expr,
        _ => panic!("internal error: query not lowered"),
    };
    let assertion = elim_zero_args_expr(assertion);

    // add labels to assertions for error reporting
    let mut infos: Vec<AssertionInfo> = Vec::new();
    let mut axiom_infos: Vec<AxiomInfo> = Vec::new();
    let guards: HashMap<Ident, usize> = if context.partitions_allowed {
        context.partitions.iter().enumerate().map(|(i, p)| (p.guard.clone(), i)).collect()
    } else {
        HashMap::new()
    };
    let labeled_assertion =
        label_asserts(context, &mut infos, &mut axiom_infos, &guards, None, &assertion);
    for info in &infos {
        context.smt_log.comment(&context.message_interface.get_note(&info.error));
        if let Err(err) = crate::typecheck::add_decl(context, &info.decl, false) {
            return ValidityResult::TypeError(err);
        }
        smt_add_decl(context, &info.decl);
    }

    // check assertion
    let not_expr = Arc::new(ExprX::Unary(UnaryOp::Not, labeled_assertion));

    // A2a: when abduction is requested, wrap the negated-goal assertion and
    // its `(check-sat)` in a nested `(push)`/`(pop)` so that — on a failed
    // query — we can `(pop)` the `¬goal` back off and run `(abduce <goal>)`
    // against `F` ALONE.  The abduce's consistency test (`SAT(F ∧ H)`) would
    // be vacuously false if `¬goal` were still on the stack.
    let do_abduce =
        context.request_abductive_on_unknown && matches!(context.solver, SmtSolver::Adsmt);
    if do_abduce {
        context.smt_log.log_push();
    }
    // Tag the negated goal with `:goal-negation` on the adsmt path so adsmt's
    // unsoundness/vacuity linter can isolate the goal from the assumption set
    // `H` (the flattened `(assert (not G))` is otherwise indistinguishable from
    // a hypothesis). Inert annotation; emitted only for adsmt, so the z3/cvc5
    // differential path is byte-identical.
    if matches!(context.solver, SmtSolver::Adsmt) {
        context.smt_log.log_assert_goal(&not_expr);
    } else {
        context.smt_log.log_assert(&None, &not_expr);
    }

    let rlimit_count_2 = if context.solver.is_z3_compatible() {
        let rlimit_count = match smt_get_rlimit_count(context) {
            Ok(rlimit_count) => rlimit_count,
            Err(e) => return e,
        };
        Some(rlimit_count)
    } else {
        None
    };

    // (with no parts allowed, the whole query is checked, even where only a part was asked for)
    let mut result = if context.partitions_allowed
        && (infos.iter().any(|info| info.partition.is_some()) || !context.partition_rest_checked)
    {
        smt_check_partitions(context, diagnostics, infos, air_model, report_long_running)
    } else {
        smt_check_assertion(context, diagnostics, infos, air_model, false, report_long_running)
    };

    if do_abduce {
        // Balance the nested push regardless of the verdict, dropping `¬goal`
        // (and any model-disabling label asserts) back to `F`.
        context.smt_log.log_pop();
        if matches!(result, ValidityResult::Invalid(..) | ValidityResult::Canceled) {
            let candidates = run_abduction(context, &assertion, &query.local);
            if !candidates.is_empty() {
                // Mirror the native `Abductive` verdict's bookkeeping.
                context.state = ContextState::Canceled;
                result = ValidityResult::Abductive { candidates };
            }
        }
    }

    if context.solver.is_z3_compatible() {
        let (ctx_rlimit_init, ctx_rlimit_run) = context.rlimit_count.unwrap();
        let rlimit_count_3 = match smt_get_rlimit_count(context) {
            Ok(rlimit_count) => rlimit_count,
            Err(e) => return e,
        };
        let rlimit_init = rlimit_count_2.unwrap() - rlimit_count_1.unwrap();
        let rlimit_run = rlimit_count_3 - rlimit_count_2.unwrap();
        context.rlimit_count = Some((ctx_rlimit_init + rlimit_init, ctx_rlimit_run + rlimit_run));
    }

    result
}

/// Does `query`, before it is lowered, contain labeled assertions or axioms? Checking a query
/// in parts relies on every label coming from `block_to_assert` (`smt_check_partitions`).
pub(crate) fn query_has_labels(query: &Query) -> bool {
    fn expr_has_labels(e: &Expr) -> bool {
        let mut found = false;
        crate::visitor::map_expr_visitor(e, &mut |e: &Expr| {
            if matches!(&**e, ExprX::LabeledAssertion(..) | ExprX::LabeledAxiom(..)) {
                found = true;
            }
            e.clone()
        });
        found
    }
    fn stmt_has_labels(s: &Stmt) -> bool {
        match &**s {
            StmtX::Assume(e) | StmtX::Assert(_, _, _, e) | StmtX::Assign(_, e) => {
                expr_has_labels(e)
            }
            StmtX::Havoc(_) | StmtX::Snapshot(_) | StmtX::Break(_) => false,
            StmtX::DeadEnd(s) | StmtX::Breakable(_, s) => stmt_has_labels(s),
            StmtX::Block(ss) | StmtX::Switch(ss) => ss.iter().any(stmt_has_labels),
        }
    }
    stmt_has_labels(&query.assertion)
        || query.local.iter().any(|d| match &**d {
            DeclX::Axiom(axiom) => expr_has_labels(&axiom.expr),
            _ => false,
        })
}

/// Check a query in parts (`Context::set_partitions`): the assertions of each isolated proof
/// (`AssertionInfo::partition`) are one part, and all other assertions another. Each part is
/// checked with the assertions of the other parts disabled, in a scope of its own, and the
/// query is valid only if every part is.
///
/// **This function is trusted.** Why checking the parts is enough:
/// - The query `F` was built by `block_to_assert` from statements in which no assertion was
///   labeled yet (`Context::check_valid` allows parts only then). Each assertion `Q` appears in
///   `F` as `label => Q`, and disabling it means asserting `not label`, which turns it into
///   `true`; with all labels of a set S enabled, `F` is the weakest precondition of the program
///   with the assertions outside S replaced by `assert true` (the encoding of Switch and
///   Breakable is correct for every program, which Verus relies on anyway).
/// - An assertion only checks; what later code may use is assumed separately. So the weakest
///   precondition is conjunctive in the assertions: with the labels split into parts S1..Sn,
///   wp(all) is equivalent to wp(S1) and .. and wp(Sn).
/// - Hence `F` is valid if and only if each part is valid. Every label is in exactly one part
///   (its innermost configured guard, or none), so no assertion goes unchecked, whichever part
///   a label is put in. A part whose answer is not `unsat` (invalid, rlimit exceeded, unknown)
///   is not valid.
/// - A part that is not checked here (`Partition::checked`, `Context::partition_rest_checked`)
///   is checked by the caller in another context, with the same query; the caller accepts the
///   query only if that check is valid too (rust_verify's verifier.rs, `isolate(backend = ..)`).
fn smt_check_partitions(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
    infos: Vec<AssertionInfo>,
    air_model: Model,
    mut report_long_running: Option<&mut ReportLongRunning>,
) -> ValidityResult {
    // the parts, in order: each isolated proof with assertions, then all other assertions
    let mut parts: Vec<Option<usize>> = Vec::new();
    for info in infos.iter() {
        if info.partition.is_some() && !parts.contains(&info.partition) {
            parts.push(info.partition);
        }
    }
    parts.sort();
    if infos.iter().any(|info| info.partition.is_none()) {
        parts.push(None);
    }
    debug_assert!(infos.iter().all(|info| parts.contains(&info.partition)));

    // the parts that are checked here; the others are the caller's
    let parts: Vec<Option<usize>> = parts
        .into_iter()
        .filter(|part| match part {
            Some(p) => context.partitions[*p].checked,
            None => context.partition_rest_checked,
        })
        .collect();

    let mut used_axioms: Option<Vec<Ident>> = None;
    for (k, part) in parts.iter().enumerate() {
        let mut part_infos = infos.clone();
        context.smt_log.log_push();
        for info in part_infos.iter_mut() {
            if info.partition != *part {
                info.excluded = true;
                context.smt_log.log_assert(&None, &mk_not(&ident_var(&info.label)));
            }
        }
        let part_rlimit = part.and_then(|p| context.partitions[p].rlimit);
        let saved_rlimit = context.rlimit;
        if let Some(rlimit) = part_rlimit {
            context.rlimit = rlimit;
        }
        context.in_partition = true;
        let result = smt_check_assertion(
            context,
            diagnostics,
            part_infos.clone(),
            air_model.clone(),
            false,
            report_long_running.as_mut().map(|r| &mut **r),
        );
        context.in_partition = false;
        match result {
            ValidityResult::Valid(usage) => {
                context.rlimit = saved_rlimit;
                context.smt_log.log_pop();
                if let crate::context::UsageInfo::UsedAxioms(axioms) = usage {
                    let all = used_axioms.get_or_insert_with(Vec::new);
                    for axiom in axioms {
                        if !all.contains(&axiom) {
                            all.push(axiom);
                        }
                    }
                }
            }
            result => {
                // Leave this part's scope open (and its rlimit), so that `check_valid_again`
                // can look for more errors in it; `finish_query` closes it.
                context.partition_open = Some(saved_rlimit);
                context.partitions_unchecked = k + 1 < parts.len();
                if matches!(result, ValidityResult::Canceled) {
                    // the isolated goal: asserted last in the isolated proof, so its label is
                    // the part's last (labels are in the order of the program, unless a loop's
                    // `break` puts the code after it first)
                    context.canceled_partition = part.and_then(|_| {
                        part_infos.iter().rev().find(|i| !i.excluded).map(|i| i.error.clone())
                    });
                }
                return result;
            }
        }
    }

    // every part is valid
    context.state = ContextState::FoundResult;
    let usage_info = match used_axioms {
        Some(axioms) => crate::context::UsageInfo::UsedAxioms(axioms),
        None => crate::context::UsageInfo::None,
    };
    if let Some(obs) = &context.query_result_observer {
        // (only the assertions checked here)
        let assert_ids: Vec<Option<crate::ast::AssertId>> = infos
            .iter()
            .filter(|info| parts.contains(&info.partition))
            .map(|info| info.assert_id.clone())
            .collect();
        obs.borrow_mut().on_check_valid_result(
            &mut crate::query_result_observer::CheckValidResult::Valid {
                assert_ids: &assert_ids,
                usage_info: &usage_info,
            },
        );
    }
    ValidityResult::Valid(usage_info)
}

/// `Context::triage_query`: `query` has been lowered (one assertion). In a scope that is popped
/// afterwards, label the assertions as `smt_check_query` does, then check each label in its own
/// scope with every other label disabled, as `confirm_label` does.
pub(crate) fn smt_triage_query(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
    query: &Query,
) -> Result<Vec<TriageRow>, ValidityResult> {
    context.smt_log.log_push();
    context.push_name_scope();
    let rows = smt_triage_query_in_scope(context, diagnostics, query);
    context.pop_name_scope();
    context.smt_log.log_pop();
    rows
}

fn smt_triage_query_in_scope(
    context: &mut Context,
    diagnostics: &impl Diagnostics,
    query: &Query,
) -> Result<Vec<TriageRow>, ValidityResult> {
    for decl in query.local.iter() {
        if let Err(err) = crate::typecheck::add_decl(context, decl, false) {
            return Err(ValidityResult::TypeError(err));
        }
        smt_add_decl(context, decl);
    }
    let assertion = match &*query.assertion {
        StmtX::Assert(_, _, _, expr) => expr,
        _ => panic!("internal error: query not lowered"),
    };
    let assertion = elim_zero_args_expr(assertion);
    let mut infos: Vec<AssertionInfo> = Vec::new();
    let mut axiom_infos: Vec<AxiomInfo> = Vec::new();
    let labeled_assertion =
        label_asserts(context, &mut infos, &mut axiom_infos, &HashMap::new(), None, &assertion);
    for info in &infos {
        context.smt_log.comment(&context.message_interface.get_note(&info.error));
        if let Err(err) = crate::typecheck::add_decl(context, &info.decl, false) {
            return Err(ValidityResult::TypeError(err));
        }
        smt_add_decl(context, &info.decl);
    }
    let not_expr = Arc::new(ExprX::Unary(UnaryOp::Not, labeled_assertion));
    context.smt_log.log_assert(&None, &not_expr);

    let is_z3 = matches!(context.solver, SmtSolver::Z3);
    let mut rows: Vec<TriageRow> = Vec::new();
    for (i, info) in infos.iter().enumerate() {
        context.smt_log.log_push();
        for (j, other) in infos.iter().enumerate() {
            if j != i {
                context.smt_log.log_assert(&None, &mk_not(&ident_var(&other.label)));
            }
        }
        let rlimit_count_before = if is_z3 { Some(smt_get_rlimit_count(context)?) } else { None };
        if is_z3 {
            context.smt_log.log_set_option("rlimit", &context.rlimit.to_string());
        }
        context.smt_log.log_word("check-sat");
        let smt_data = context.smt_log.take_pipe_data();
        let smt_output = context.get_smt_process().send_commands(smt_data);
        let mut answer: Option<&str> = None;
        for line in smt_output.iter() {
            if line == "unsat" || line == "sat" {
                assert!(answer.is_none());
                answer = Some(line);
            } else if line == "unknown" || line == "cvc5 interrupted by timeout." {
                assert!(answer.is_none());
                answer = Some("unknown");
            } else if context.ignore_unexpected_smt {
                diagnostics.report(&context.message_interface.bare(
                    crate::messages::MessageLevel::Warning,
                    format!("warning: unexpected SMT output: {}", line).as_str(),
                ));
            } else {
                return Err(unexpected_output(line));
            }
        }
        let Some(answer) = answer else {
            return Err(ValidityResult::UnexpectedOutput(
                "the SMT solver gave no answer (sat/unsat/unknown) to `(check-sat)`".to_string(),
            ));
        };
        let outcome = match answer {
            "unsat" => TriageOutcome::Proved,
            "sat" => TriageOutcome::Sat,
            _ => TriageOutcome::Unknown(smt_get_reason_unknown(context, diagnostics)?),
        };
        if is_z3 {
            context.smt_log.log_set_option("rlimit", "0");
        }
        let rlimit_count = match rlimit_count_before {
            Some(before) => Some(smt_get_rlimit_count(context)?.saturating_sub(before)),
            None => None,
        };
        context.smt_log.log_pop();
        rows.push(TriageRow {
            assert_id: info.assert_id.clone(),
            error: info.error.clone(),
            outcome,
            rlimit_count,
        });
    }
    Ok(rows)
}

/// A2a — the "verify-or-explain" abduction.  Called (Adsmt only) after a
/// query failed to verify and its `¬goal` has been popped back off the
/// stack, so the solver context is `F` alone.  Declares a focused abducible
/// vocabulary — sign/positivity predicates over the integer constants in
/// scope for this query — turns on the theory-aware search, and asks adsmt
/// for the minimal ranked hypothesis set `H` (drawn from those abducibles)
/// such that `F ∧ H ⊨ goal`.  Returns the parsed candidates (empty if adsmt
/// found none, or on any malformed payload — the caller then keeps the
/// original not-verified verdict).
/// Recursively peel verus's error-localization wrappers
/// (`LabeledAssertion` → `(location …)`, `LabeledAxiom` → `(axiom_location …)`)
/// off an expression, leaving the bare SMT-LIB term.  adsmt's `(abduce …)`
/// surface rejects the verus-only `location` operator.
fn strip_labels(expr: &Expr) -> Expr {
    crate::visitor::map_expr_visitor(expr, &mut |e| match &**e {
        ExprX::LabeledAssertion(_, _, _, inner) => inner.clone(),
        ExprX::LabeledAxiom(_, _, inner) => inner.clone(),
        _ => e.clone(),
    })
}

/// A2a — the focused abducible basis for a query.  Drawn from the query's
/// own local constants (the function parameters / locals the goal is built
/// from), so the search stays goal-relevant and the subset BFS stays
/// tractable (it is O(check-sat × subsets)).  For each integer constant `v`:
/// the four sign/bound facts `v ≷ 0`.  For each ordered pair of distinct
/// integer constants `(a, b)`: `a > b` and `a ≥ b` (the `<`/`≤` orderings
/// fall out of the reversed pair).  For each boolean constant `b`: `b` and
/// `¬b`.  Internal verus symbols (the `%%…%%` labels) are skipped.
/// The distinct nonzero integer literal magnitudes appearing in `goal`
/// (as decimal strings), so the abducible basis can include bounds against
/// the very constants the obligation talks about.
fn goal_int_magnitudes(goal: &Expr) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    crate::visitor::map_expr_visitor(goal, &mut |e| {
        if let ExprX::Const(Constant::Nat(n)) = &**e {
            let s = (**n).clone();
            if s != "0" && !out.contains(&s) {
                out.push(s);
            }
        }
        e.clone()
    });
    out
}

/// A2b — integer-valued spec-function applications appearing in an integer
/// comparison position in `goal` (e.g. `(vstd!seq.Seq.len.? … s)` in
/// `s.len() > 0`).  These are the "in-scope" quantities the obligation talks
/// about beyond its plain integer variables; bounding them is what abduces
/// `s.len() > 0` and the like.  Heuristic for "spec application, not the
/// arithmetic encoding": the head is a path-qualified name (contains `!`),
/// which `Add`/`Sub`/`Mul` are not.  Deduped (`ExprX` has no `Eq`, so by its
/// `Debug` key).
fn goal_spec_int_terms(goal: &Expr) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    crate::visitor::map_expr_visitor(goal, &mut |e| {
        if let ExprX::Binary(op, a, b) = &**e {
            if matches!(
                op,
                BinaryOp::Ge | BinaryOp::Gt | BinaryOp::Le | BinaryOp::Lt | BinaryOp::Eq
            ) {
                for t in [a, b] {
                    if let ExprX::Apply(head, _) = &**t {
                        if head.contains('!') {
                            let k = format!("{:?}", t);
                            if !keys.contains(&k) {
                                keys.push(k);
                                out.push(t.clone());
                            }
                        }
                    }
                }
            }
        }
        e.clone()
    });
    out
}

/// A2b stage 2 — boolean-valued spec-function applications appearing in a
/// boolean position in `goal`: the goal root itself, or operands of the
/// logical connectives (`and`/`or`/`xor`/`⇒`/`¬`).  These are exactly the
/// "missing predicate" the obligation talks about — e.g. for
/// `ensures f(x)` the goal IS `(…!f.? (I x))`, so `f(x)` (and `¬f(x)`) join
/// the basis, abducing the `requires f(x)` (equivalently, the call to the
/// lemma whose ensures is `f(x)`).  Same path-qualified-head (`!`) heuristic
/// as the integer case; deduped by `Debug` key, capped by the caller.
fn goal_spec_bool_terms(goal: &Expr) -> Vec<Expr> {
    fn consider(t: &Expr, out: &mut Vec<Expr>, keys: &mut Vec<String>) {
        if let ExprX::Apply(h, _) = &**t {
            if h.contains('!') {
                let k = format!("{:?}", t);
                if !keys.contains(&k) {
                    keys.push(k);
                    out.push(t.clone());
                }
            }
        }
    }
    let mut out: Vec<Expr> = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    consider(goal, &mut out, &mut keys);
    crate::visitor::map_expr_visitor(goal, &mut |e| {
        match &**e {
            ExprX::Multi(op, es) if matches!(op, MultiOp::And | MultiOp::Or | MultiOp::Xor) => {
                for t in es.iter() {
                    consider(t, &mut out, &mut keys);
                }
            }
            ExprX::Binary(BinaryOp::Implies, a, b) => {
                consider(a, &mut out, &mut keys);
                consider(b, &mut out, &mut keys);
            }
            ExprX::Unary(UnaryOp::Not, a) => consider(a, &mut out, &mut keys),
            _ => {}
        }
        e.clone()
    });
    out
}

fn abducible_vocabulary(local: &crate::ast::Decls, goal: &Expr) -> Vec<Expr> {
    let is_user = |id: &Ident| !id.starts_with("%%");
    // Integer-valued ATOMS: declared `Int` locals (as `Var` terms) + the
    // integer-position spec-function applications mined from the goal.
    let mut int_terms: Vec<Expr> = local
        .iter()
        .filter_map(|d| match &**d {
            DeclX::Const(id, typ) if matches!(&**typ, TypX::Int) && is_user(id) => Some(ident_var(id)),
            _ => None,
        })
        .collect();
    for t in goal_spec_int_terms(goal) {
        int_terms.push(t);
    }
    // Keep the O(check-sat × subsets) search tractable.
    int_terms.truncate(8);

    let mut v: Vec<Expr> = Vec::new();
    let zero = mk_nat("0");
    let neq = |a: Expr, b: Expr| Arc::new(ExprX::Unary(UnaryOp::Not, Arc::new(ExprX::Binary(BinaryOp::Eq, a, b))));
    // Per term: the four sign facts t ≷ 0, plus t = 0 / t ≠ 0.
    for t in &int_terms {
        for op in [BinaryOp::Ge, BinaryOp::Gt, BinaryOp::Le, BinaryOp::Lt] {
            v.push(Arc::new(ExprX::Binary(op, t.clone(), zero.clone())));
        }
        v.push(Arc::new(ExprX::Binary(BinaryOp::Eq, t.clone(), zero.clone())));
        v.push(neq(t.clone(), zero.clone()));
    }
    // Pairwise (by index): ordered a > b / a ≥ b (</≤ from the reversed
    // pair); symmetric a = b / a ≠ b once per unordered pair.
    for i in 0..int_terms.len() {
        for j in 0..int_terms.len() {
            if i != j {
                v.push(Arc::new(ExprX::Binary(BinaryOp::Gt, int_terms[i].clone(), int_terms[j].clone())));
                v.push(Arc::new(ExprX::Binary(BinaryOp::Ge, int_terms[i].clone(), int_terms[j].clone())));
            }
        }
        for j in (i + 1)..int_terms.len() {
            v.push(Arc::new(ExprX::Binary(BinaryOp::Eq, int_terms[i].clone(), int_terms[j].clone())));
            v.push(neq(int_terms[i].clone(), int_terms[j].clone()));
        }
    }
    for d in local.iter() {
        if let DeclX::Const(id, typ) = &**d {
            if matches!(&**typ, TypX::Bool) && is_user(id) {
                let b = ident_var(id);
                v.push(b.clone());
                v.push(Arc::new(ExprX::Unary(UnaryOp::Not, b)));
            }
        }
    }
    // Boolean spec-predicate applications from the goal (A2b stage 2): each
    // such `p` and its negation `¬p` — the missing `requires p` / lemma call.
    for b in goal_spec_bool_terms(goal).into_iter().take(6) {
        v.push(Arc::new(ExprX::Unary(UnaryOp::Not, b.clone())));
        v.push(b);
    }
    // Constant-literal bounds: for each integer-valued term and each nonzero
    // literal magnitude `c` the goal mentions, both directions at ±c —
    // `t ≤ c`, `t ≥ c`, `t ≤ -c`, `t ≥ -c` — so a missing bound like
    // `x < 100` (from `ensures … x < 100 …`) is in reach without the search
    // having to guess the constant.
    let mags = goal_int_magnitudes(goal);
    for t in &int_terms {
        for m in &mags {
            let c = mk_nat(m);
            let neg_c = mk_neg(&mk_nat(m));
            v.push(Arc::new(ExprX::Binary(BinaryOp::Le, t.clone(), c.clone())));
            v.push(Arc::new(ExprX::Binary(BinaryOp::Ge, t.clone(), c)));
            v.push(Arc::new(ExprX::Binary(BinaryOp::Le, t.clone(), neg_c.clone())));
            v.push(Arc::new(ExprX::Binary(BinaryOp::Ge, t.clone(), neg_c)));
        }
    }
    v
}

fn run_abduction(
    context: &mut Context,
    goal: &Expr,
    local: &crate::ast::Decls,
) -> Vec<AbductiveCandidate> {
    // Theory-aware minimal-subset search (rc.36+), so the entailment /
    // consistency checks delegate through the same complete path the main
    // solve uses (verus's axiomatized `Add`/`Poly`/… encoding needs it).
    // Strip verus's `LabeledAssertion`/`LabeledAxiom` wrappers (which the
    // printer renders as `(location …)` / `(axiom_location …)`) — adsmt's
    // `(abduce …)` parser only knows plain SMT-LIB operators, so the goal
    // must be the bare term `G`, exactly as the de-risk fed it.  Compute it
    // first so the vocabulary can mine its literal constants for bounds.
    let bare_goal = strip_labels(goal);
    context.smt_log.log_set_option("abduct-theory", "true");
    for e in abducible_vocabulary(local, &bare_goal).iter() {
        context.smt_log.log_declare_abducible(e);
    }
    // A2b stage 2 (heavy cut): the verifier-supplied in-scope lemma `ens%…`
    // abducibles ("call lemma L" suggestions).  Cloned out first to avoid
    // borrowing `context` while also writing to its `smt_log`.
    let extras = context.extra_abducibles.clone();
    for e in extras.iter() {
        context.smt_log.log_declare_abducible(e);
    }
    context.smt_log.log_abduce(&bare_goal);
    // Reset the option so it doesn't leak into the next function's queries
    // (set-option is not push/pop-scoped).
    context.smt_log.log_set_option("abduct-theory", "false");

    let smt_data = context.smt_log.take_pipe_data();
    let smt_output = context.get_smt_process().send_commands(smt_data);

    // adsmt prints the literal `abductive` then a single-line JSON payload.
    let mut expect_json = false;
    let mut candidates: Vec<AbductiveCandidate> = Vec::new();
    for line in smt_output {
        if expect_json {
            if let Ok(parsed) = parse_abductive_candidates_line(&line) {
                candidates = parsed;
            }
            expect_json = false;
        } else if line == "abductive" {
            expect_json = true;
        }
        // Any other line (set-option acks, blanks) is ignored.
    }
    candidates
}

#[cfg(test)]
mod abducible_vocabulary_tests {
    use super::abducible_vocabulary;
    use crate::ast::{BinaryOp, Constant, Decl, DeclX, Expr, ExprX, MultiOp, TypX, UnaryOp};
    use std::sync::Arc;

    /// A goal with no integer literals — the default for the var-only
    /// vocabulary tests, so literal-bound generation contributes nothing.
    fn no_lit_goal() -> Expr {
        Arc::new(ExprX::Var(Arc::new("g".to_string())))
    }
    fn nat(n: &str) -> Expr {
        Arc::new(ExprX::Const(Constant::Nat(Arc::new(n.to_string()))))
    }

    fn int(name: &str) -> Decl {
        Arc::new(DeclX::Const(Arc::new(name.to_string()), Arc::new(TypX::Int)))
    }
    fn boolean(name: &str) -> Decl {
        Arc::new(DeclX::Const(Arc::new(name.to_string()), Arc::new(TypX::Bool)))
    }

    /// A minimal hermetic renderer for the small fragment the vocabulary
    /// emits (Var, Nat const, the four int relations, boolean negation) —
    /// avoids dragging a full `Printer` (and its message interface) into the
    /// test just to compare predicate shapes.
    fn render(e: &Expr) -> String {
        match &**e {
            ExprX::Var(x) => (**x).clone(),
            ExprX::Const(Constant::Nat(n)) => (**n).clone(),
            ExprX::Unary(UnaryOp::Not, a) => format!("(not {})", render(a)),
            ExprX::Multi(MultiOp::Sub, es) if es.len() == 1 => format!("(- {})", render(&es[0])),
            ExprX::Apply(head, args) => {
                let mut s = format!("({}", &**head);
                for a in args.iter() {
                    s.push(' ');
                    s.push_str(&render(a));
                }
                s.push(')');
                s
            }
            ExprX::Binary(op, a, b) => {
                let s = match op {
                    BinaryOp::Ge => ">=",
                    BinaryOp::Gt => ">",
                    BinaryOp::Le => "<=",
                    BinaryOp::Lt => "<",
                    BinaryOp::Eq => "=",
                    _ => "?",
                };
                format!("({} {} {})", s, render(a), render(b))
            }
            _ => "?".to_string(),
        }
    }
    fn rendered_with_goal(decls: Vec<Decl>, goal: &Expr) -> Vec<String> {
        abducible_vocabulary(&Arc::new(decls), goal).iter().map(|e| render(e)).collect()
    }
    fn rendered(decls: Vec<Decl>) -> Vec<String> {
        rendered_with_goal(decls, &no_lit_goal())
    }

    #[test]
    fn single_int_gives_signs_and_zero_eq() {
        let v = rendered(vec![int("x!")]);
        // 4 signs + (= 0) + (≠ 0)
        assert_eq!(v.len(), 6);
        for p in ["(>= x! 0)", "(> x! 0)", "(<= x! 0)", "(< x! 0)", "(= x! 0)", "(not (= x! 0))"] {
            assert!(v.contains(&p.to_string()), "missing {} in {:?}", p, v);
        }
    }

    #[test]
    fn two_ints_add_pair_relations_and_eq() {
        let v = rendered(vec![int("x!"), int("y!")]);
        // per var (4 signs + =0 + ≠0) = 6 * 2 = 12;
        // pair {x,y}: (= , ≠) once (2) + ordered (>,>=) both ways (4) = 6 → 18
        assert_eq!(v.len(), 18);
        for p in
            ["(> x! y!)", "(>= x! y!)", "(> y! x!)", "(>= y! x!)", "(= x! y!)", "(not (= x! y!))"]
        {
            assert!(v.contains(&p.to_string()), "missing {} in {:?}", p, v);
        }
        // the symmetric (dis)equality is emitted once, not per direction
        assert!(!v.contains(&"(= y! x!)".to_string()), "duplicate symmetric eq in {:?}", v);
    }

    #[test]
    fn bool_const_gives_literal_and_negation() {
        let v = rendered(vec![boolean("b!")]);
        assert_eq!(v, vec!["b!".to_string(), "(not b!)".to_string()]);
    }

    #[test]
    fn goal_literals_add_bounds_at_plus_minus_c() {
        // goal `(< x! 100)` → per int var, bounds at ±100 in both directions.
        let goal = Arc::new(ExprX::Binary(BinaryOp::Lt, ident("x!"), nat("100")));
        let v = rendered_with_goal(vec![int("x!")], &goal);
        // 6 var-only (4 signs + =0 + ≠0) + 4 literal bounds = 10
        assert_eq!(v.len(), 10);
        for p in ["(<= x! 100)", "(>= x! 100)", "(<= x! (- 100))", "(>= x! (- 100))"] {
            assert!(v.contains(&p.to_string()), "missing {} in {:?}", p, v);
        }
    }

    #[test]
    fn goal_literals_dedup_and_skip_zero() {
        // `0` is already covered by the sign/eq family; repeated literals dedup.
        let goal = Arc::new(ExprX::Multi(
            MultiOp::And,
            Arc::new(vec![
                Arc::new(ExprX::Binary(BinaryOp::Lt, ident("x!"), nat("5"))),
                Arc::new(ExprX::Binary(BinaryOp::Gt, ident("x!"), nat("5"))),
                Arc::new(ExprX::Binary(BinaryOp::Eq, ident("x!"), nat("0"))),
            ]),
        ));
        let v = rendered_with_goal(vec![int("x!")], &goal);
        // one distinct nonzero magnitude (5) → 4 literal bounds (6 + 4 = 10);
        // the `0` adds none (already covered by the sign/eq family), and the
        // repeated `5` is deduped — otherwise the count would be > 10.
        assert_eq!(v.len(), 10);
        assert!(v.contains(&"(<= x! 5)".to_string()), "missing literal bound in {:?}", v);
    }

    fn ident(name: &str) -> Expr {
        Arc::new(ExprX::Var(Arc::new(name.to_string())))
    }
    fn app(head: &str, args: Vec<Expr>) -> Expr {
        Arc::new(ExprX::Apply(Arc::new(head.to_string()), Arc::new(args)))
    }

    #[test]
    fn goal_spec_app_in_int_position_is_mined() {
        // goal `(> (vstd!seq.Seq.len.? s!) 0)` — the path-qualified spec app
        // in integer-comparison position becomes an int-valued term, so its
        // sign facts (incl. the missing `s.len() > 0`) join the basis even
        // though there is no integer *variable* in scope.
        let len = app("vstd!seq.Seq.len.?", vec![ident("s!")]);
        let goal = Arc::new(ExprX::Binary(BinaryOp::Gt, len.clone(), nat("0")));
        let v = rendered_with_goal(vec![], &goal); // no Int locals
        // one int term (the len app): 4 signs + (= 0) + (≠ 0) = 6
        assert_eq!(v.len(), 6);
        for p in [
            "(> (vstd!seq.Seq.len.? s!) 0)",
            "(>= (vstd!seq.Seq.len.? s!) 0)",
            "(= (vstd!seq.Seq.len.? s!) 0)",
            "(not (= (vstd!seq.Seq.len.? s!) 0))",
        ] {
            assert!(v.contains(&p.to_string()), "missing {} in {:?}", p, v);
        }
    }

    #[test]
    fn goal_bool_spec_app_is_mined_with_negation() {
        // goal IS the boolean spec app `(lem!f.? (I x!))` (ensures f(x)) —
        // mined as a predicate abducible together with its negation.
        let goal = app("lem!f.?", vec![app("I", vec![ident("x!")])]);
        let v = rendered_with_goal(vec![], &goal); // no int/bool locals
        assert_eq!(v.len(), 2);
        assert!(v.contains(&"(lem!f.? (I x!))".to_string()), "missing pred in {:?}", v);
        assert!(v.contains(&"(not (lem!f.? (I x!)))".to_string()), "missing ¬pred in {:?}", v);
    }

    #[test]
    fn arithmetic_encoding_apps_are_not_mined() {
        // `(Add x! y!)` (the axiomatized integer add, no `!` in the head) must
        // NOT be mined as a spec term — only its declared int vars drive the
        // basis (else the abduct degenerates to "assume the conclusion").
        let add = app("Add", vec![ident("x!"), ident("y!")]);
        let goal = Arc::new(ExprX::Binary(BinaryOp::Gt, add, nat("0")));
        let v = rendered_with_goal(vec![int("x!"), int("y!")], &goal);
        // exactly the two-int-var basis (18); no extra term from (Add …)
        assert_eq!(v.len(), 18);
        assert!(v.iter().all(|s| !s.contains("Add")), "Add leaked into {:?}", v);
    }

    #[test]
    fn internal_label_symbols_are_skipped() {
        // `%%location_label%%0` (Bool) and `%%global_…%%` must not leak into
        // the abducible basis — they are verus's error-localization machinery.
        let v = rendered(vec![int("x!"), boolean("%%location_label%%0")]);
        assert_eq!(v.len(), 6); // only x!'s 4 signs + (=0) + (≠0)
        assert!(v.iter().all(|s| !s.contains("%%")), "label leaked into {:?}", v);
    }

    #[test]
    fn mixed_locals_compose() {
        // 2 ints (18) + 1 bool (2) = 20
        let v = rendered(vec![int("x!"), int("y!"), boolean("b!")]);
        assert_eq!(v.len(), 20);
    }
}

#[cfg(test)]
mod abductive_parse_tests {
    use super::parse_abductive_candidates_line;

    /// Y4 `smt-cross-validation-tracker.md` §9 — single multi-field
    /// candidate, exact JSON shape lu-smt emits.
    #[test]
    fn parses_y4_single_candidate_example() {
        let line = r#"{"abductive_candidates":[
            {"rank":1,"score":1.025,
             "hypotheses":["forall c, revoked(c) implies not alive(owner(c).frame)"],
             "explanations":[null],
             "sources":["abducible-frame-revoke-chain"]}
        ]}"#;
        let candidates = parse_abductive_candidates_line(line).expect("parse");
        assert_eq!(candidates.len(), 1);
        let c = &candidates[0];
        assert_eq!(c.rank, 1);
        assert!((c.score - 1.025).abs() < f64::EPSILON);
        assert_eq!(c.hypotheses.len(), 1);
        assert_eq!(c.explanations, vec![None]);
        assert_eq!(c.sources, vec!["abducible-frame-revoke-chain".to_string()]);
    }

    /// Multi-candidate, ascending rank, with a mix of null / Some
    /// explanations.  Mirrors what `rank_candidates` produces for a
    /// real abductive Tier-4 escalation.
    #[test]
    fn parses_multi_candidate_with_explanations() {
        let line = r#"{"abductive_candidates":[
            {"rank":1,"score":2.013,
             "hypotheses":["P(x)","Q(x)"],
             "explanations":["from P", null],
             "sources":["src-a","src-b"]},
            {"rank":2,"score":3.001,
             "hypotheses":["R(y)"],
             "explanations":[null],
             "sources":["src-c"]}
        ]}"#;
        let candidates = parse_abductive_candidates_line(line).expect("parse");
        assert_eq!(candidates.len(), 2);
        assert_eq!(candidates[0].rank, 1);
        assert_eq!(candidates[0].hypotheses.len(), 2);
        assert_eq!(candidates[0].explanations[0].as_deref(), Some("from P"));
        assert_eq!(candidates[0].explanations[1], None);
        assert_eq!(candidates[1].rank, 2);
        assert_eq!(candidates[1].hypotheses, vec!["R(y)".to_string()]);
    }

    /// Malformed JSON must be rejected, not silently dropped.
    #[test]
    fn rejects_malformed_json() {
        let err = parse_abductive_candidates_line("not even json")
            .expect_err("must reject non-JSON");
        assert!(err.contains("not valid JSON"));
    }

    /// Lock-step invariant: `hypotheses`, `explanations`, `sources`
    /// must have equal lengths.  Spec drift would silently pair the
    /// wrong explanation with a hypothesis.
    #[test]
    fn rejects_lock_step_mismatch() {
        let line = r#"{"abductive_candidates":[
            {"rank":1,"score":1.0,
             "hypotheses":["a","b"],
             "explanations":[null],
             "sources":["s1","s2"]}
        ]}"#;
        let err = parse_abductive_candidates_line(line)
            .expect_err("must reject mismatched list lengths");
        assert!(err.contains("lock-step lists out of sync"));
    }

    /// Top-level missing the `abductive_candidates` key is a
    /// protocol violation — the engine always emits the wrapping
    /// object even for empty lists.
    #[test]
    fn rejects_missing_top_level_key() {
        let line = r#"{"verdict":"abductive"}"#;
        let err = parse_abductive_candidates_line(line)
            .expect_err("must reject missing top-level array");
        assert!(err.contains("abductive_candidates"));
    }

    /// Per-candidate missing fields surface descriptive errors so
    /// schema drift fails fast.
    #[test]
    fn rejects_missing_per_candidate_field() {
        let line = r#"{"abductive_candidates":[
            {"rank":1,"score":1.0,
             "hypotheses":["a"],
             "sources":["s1"]}
        ]}"#;
        let err = parse_abductive_candidates_line(line)
            .expect_err("must reject candidate missing `explanations`");
        assert!(err.contains("explanations"));
    }

    /// Empty candidate list is accepted (engine returned abductive
    /// but minimisation eliminated every candidate).  This is the
    /// degenerate but legitimate case.
    #[test]
    fn accepts_empty_candidate_list() {
        let line = r#"{"abductive_candidates":[]}"#;
        let candidates = parse_abductive_candidates_line(line).expect("parse");
        assert!(candidates.is_empty());
    }

    /// Verbatim output captured from `lu-smt 1.0.0-rc.8` for the
    /// quintessential abductive trigger
    /// `(assert (P a)) (assert (forall ((x U)) (=> (P x) (P (next x)))))`:
    /// each round produces a fresh instance `(P (next^k a))`, the
    /// quantifier-instantiation loop never fixpoints, so Tier-4
    /// escalation fires.  Pins the wire-level shape against
    /// silent schema drift on the adsmt side.
    #[test]
    fn parses_lu_smt_rc8_quant_tier4_output() {
        let line = r#"{"abductive_candidates":[{"explanations":["quantifier `∀x:U. or (not (P x)) (P (next x))` needs a witness instantiation the engine could not synthesize (tier 4 escalation)"],"hypotheses":["forall (λx:U. or (not (P x)) (P (next x)))"],"rank":1,"score":1.007,"sources":["quant-tier4"]}]}"#;
        let candidates = parse_abductive_candidates_line(line).expect("parse");
        assert_eq!(candidates.len(), 1);
        let c = &candidates[0];
        assert_eq!(c.rank, 1);
        assert!((c.score - 1.007).abs() < 1e-9);
        assert_eq!(c.hypotheses.len(), 1);
        assert!(c.hypotheses[0].contains("forall"));
        assert!(c.hypotheses[0].contains("(P (next x))"));
        assert_eq!(c.explanations.len(), 1);
        assert!(c.explanations[0].as_deref().unwrap().contains("tier 4 escalation"));
        assert_eq!(c.sources, vec!["quant-tier4".to_string()]);
    }
}
