//! Ported from Z3 (src/smt/smt_solver.cpp, src/smt/smt_kernel.cpp, src/smt/smt_setup.cpp), MIT
//! license, see z3-license.txt.

use prove_decide::{Decision, Limits, Statistic, Verdict};

use crate::core::asserted_formulas::AssertedFormulas;
use crate::core::ast::AstManager;
use crate::core::context::{Context, SmtParams};
use crate::core::quant_tactics::{
    apply_default_tactic, apply_horn_tactic, apply_qffd_tactic, apply_quantified_tactic,
    apply_ufnia_tactic, initial_goal,
};
use crate::core::script_subset::{Tactic, check_first_query, check_script};
use crate::core::smtlib_parser::{ParserMode, parse_solver_script};
use crate::util::error::SmtError;
use crate::util::lbool::LBool;
use crate::util::rlimit::{ResourceLimit, StopReason};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmtCheck {
    pub verdict: Verdict,
    pub num_instances: u32,
}

/// The verdict, and the number of quantifier instances the search made. `limit` is the resource
/// limit of the manager, which the caller may keep a clone of to read its count.
pub fn check_smt(text: &str, limit: ResourceLimit) -> Result<SmtCheck, SmtError> {
    match check_first_query(text) {
        Ok(script) => check_with_tactic(&script.text, limit, true, ParserMode::Default),
        Err(_) => check_with_tactic(text, limit, true, ParserMode::ValidateLogic),
    }
}

fn check_with_tactic(
    text: &str,
    limit: ResourceLimit,
    try_small_goal: bool,
    mode: ParserMode,
) -> Result<SmtCheck, SmtError> {
    let mut manager = AstManager::new(limit.clone());
    // combined_solver gives each assertion to the incremental smt kernel as well, which rewrites
    // it when it is asserted and keeps it, though check-sat then runs the tactic on the assertions.
    // The kernel's model finder counts a step of the resource limit when it is made, and
    // solver::assert_expr counts one for each assertion.
    let mut incremental = AssertedFormulas::new(&manager);
    manager.limit.inc();
    let problem = parse_solver_script(text, &mut manager, mode, |manager, assertion| {
        manager.limit.inc();
        incremental.assert_expr(manager, assertion)
    })?;
    if problem.has_rlimit && mode == ParserMode::ValidateLogic {
        return Err(SmtError::Unsupported(
            "rlimit for a script outside the resource-counted subset".into(),
        ));
    }
    if problem.has_rlimit && problem.unmetered_annotations {
        return Err(SmtError::Unsupported(
            "rlimit for labels or negative quantifier patterns".into(),
        ));
    }
    if !problem.has_check_sat {
        return Ok(SmtCheck {
            verdict: Verdict::Unknown,
            num_instances: 0,
        });
    }
    manager.use_pinned_model_values = matches!(
        problem.tactic,
        Tactic::Auflia | Tactic::Quantified | Tactic::Qflra
    );
    let (goal, zero_cost) = match problem.tactic {
        tactic @ (Tactic::Qffd | Tactic::Horn) => {
            let goal = if tactic == Tactic::Horn {
                apply_horn_tactic(&mut manager, &problem.assertions)?
            } else {
                apply_qffd_tactic(&mut manager, &problem.assertions, problem.fd_scope_boundary)?
            };
            let Some(goal) = goal else {
                return Ok(SmtCheck {
                    verdict: Verdict::Unknown,
                    num_instances: 0,
                });
            };
            (goal, false)
        }
        Tactic::Auflia | Tactic::Quantified => apply_quantified_tactic(
            &mut manager,
            &problem.assertions,
            problem.tactic == Tactic::Auflia,
        )?,
        Tactic::Default => (
            apply_default_tactic(&mut manager, &problem.assertions)?,
            false,
        ),
        Tactic::Qflra => (initial_goal(&mut manager, &problem.assertions)?, false),
        Tactic::Ufnia | Tactic::Specialist => (
            apply_ufnia_tactic(&mut manager, &problem.assertions)?,
            false,
        ),
    };
    if goal.is_decided() {
        return Ok(SmtCheck {
            verdict: if goal.is_inconsistent {
                Verdict::Unsat
            } else {
                Verdict::Sat
            },
            num_instances: 0,
        });
    }
    // smt_tactic makes the context, which makes its asserted formulas first, and asserts the goal.
    // setup_context then makes the theories, before the formulas are reduced.
    let mut asserted = AssertedFormulas::new(&manager);
    let mut context = Context::new(
        manager,
        SmtParams {
            is_mbqi: true,
            relevancy_level: 2,
        },
    )?;
    context.qmanager.qi_queue.zero_cost = zero_cost && try_small_goal;
    for assertion in goal.forms.items.iter().copied() {
        asserted.assert_expr(&mut context.m, assertion)?;
    }
    context.setup_context()?;
    context.internalize_assertions(&mut asserted)?;
    let result = context.search()?;
    if context.qmanager.qi_queue.zero_cost && result == LBool::Undef {
        drop(context);
        return check_with_tactic(text, limit, false, mode);
    }
    Ok(SmtCheck {
        verdict: match result {
            LBool::False => Verdict::Unsat,
            LBool::True => Verdict::Sat,
            LBool::Undef => Verdict::Unknown,
        },
        num_instances: context.qmanager.get_num_instances(),
    })
}

fn set_statistic(
    statistics: &mut Vec<(&'static str, Statistic)>,
    name: &'static str,
    value: Statistic,
) {
    match statistics.iter_mut().find(|entry| entry.0 == name) {
        Some(entry) => entry.1 = value,
        None => statistics.push((name, value)),
    }
}

/// Fails with `SmtError::Parse` on malformed input, where the TypeScript throws `SmtParseError`.
/// Input outside the subset the solver supports is unknown, and so is a search that runs past the
/// time or step limit or that another thread cancels. The statistics are the steps of Z3's
/// resource limit, the quantifier instances, and what stopped a search that gave up, in the order
/// the TypeScript writes them. Every other error, which the TypeScript rethrows, fails as well.
pub fn decide_smt(text: &str, limits: &Limits) -> Result<Decision, SmtError> {
    let mut statistics = Vec::new();
    let Ok(script) = check_script(text) else {
        set_statistic(
            &mut statistics,
            "stop",
            Statistic::Text("unsupported".into()),
        );
        set_statistic(&mut statistics, "steps", Statistic::Count(0));
        return Ok(Decision {
            verdict: Verdict::Unknown,
            statistics,
        });
    };
    if let Some(logic) = script.ignored_logic {
        statistics.push((crate::SMT_IGNORED_LOGIC, Statistic::Text(logic.to_owned())));
    }
    if !script.dropped.is_empty() {
        statistics.push((
            crate::SMT_PARSER_ERRORS,
            Statistic::Count(script.dropped.len() as u64),
        ));
    }
    // The steps are Z3's rlimit units, so the rlimit is a step limit.
    let limit = ResourceLimit::new(
        &script
            .rlimit
            .map_or_else(|| limits.clone(), |steps| limits.with_step_limit(steps)),
    );
    let verdict = match check_with_tactic(&script.text, limit.clone(), true, ParserMode::Tlapm) {
        Ok(check) => {
            set_statistic(
                &mut statistics,
                "instances",
                Statistic::Count(u64::from(check.num_instances)),
            );
            check.verdict
        }
        Err(SmtError::Canceled) => Verdict::Unknown,
        Err(SmtError::Unsupported(_)) => {
            set_statistic(
                &mut statistics,
                "stop",
                Statistic::Text("unsupported".into()),
            );
            Verdict::Unknown
        }
        Err(error) => return Err(error),
    };
    set_statistic(&mut statistics, "steps", Statistic::Count(limit.count()));
    if let Some(reason) = limit.stop_reason() {
        // The finite models explored by MBQI depend on Z3's AST population and table order.
        let stop = if script.quantified_uf_search && reason == StopReason::Time {
            "unsupported"
        } else {
            reason.name()
        };
        set_statistic(&mut statistics, "stop", Statistic::Text(stop.into()));
    }
    Ok(Decision {
        verdict,
        statistics,
    })
}

#[cfg(test)]
mod tests {

    use std::sync::Arc;

    use prove_decide::{Cancel, Decision, Limits, Statistic, Verdict};

    use super::decide_smt;

    fn read(name: &str) -> String {
        let path = format!(
            "{}/../../../../tests/fixtures/smt/{name}",
            env!("CARGO_MANIFEST_DIR")
        );
        std::fs::read_to_string(path).unwrap()
    }

    fn decide(text: &str, step_limit: Option<u64>, cancel: Option<Cancel>) -> Decision {
        decide_smt(text, &Limits::new(f64::INFINITY, step_limit, cancel)).unwrap()
    }

    fn count(count: u64) -> Statistic {
        Statistic::Count(count)
    }

    fn text(text: &str) -> Statistic {
        Statistic::Text(text.into())
    }

    #[test]
    fn unsupported_input_is_unknown_and_says_so_before_the_steps() {
        for script in [
            "(declare-sort U 0)\n(pop 1)\n(check-sat)\n",
            "(set-logic UFNIA)(declare-fun smt__p () Bool)(assert smt__p)\n",
        ] {
            let decision = decide(script, None, None);
            assert_eq!(decision.verdict, Verdict::Unknown);
            assert_eq!(
                decision.statistics,
                [("stop", text("unsupported")), ("steps", count(0))]
            );
        }
    }

    #[test]
    fn a_canceled_decision_stops_where_it_reads_the_cancel() {
        let cancel: Cancel = Arc::new(|| true);
        let decision = decide(&read("Barriers-63.smt"), None, Some(cancel));
        assert_eq!(decision.verdict, Verdict::Unknown);
        assert_eq!(
            decision.statistics,
            [("steps", count(174)), ("stop", text("signal"))]
        );
    }

    #[test]
    fn the_step_limit_stops_the_decision() {
        let decision = decide(&read("Allocator-37.smt"), Some(1000), None);
        assert_eq!(decision.verdict, Verdict::Unknown);
        assert_eq!(
            decision.statistics,
            [("steps", count(1001)), ("stop", text("steps"))]
        );
    }
}
