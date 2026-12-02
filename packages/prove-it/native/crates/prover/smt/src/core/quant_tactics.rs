//! Ported from Z3 (src/tactic/smtlogics/quant_tactics.cpp and qflia_tactic.cpp,
//! src/tactic/core/simplify_tactic.cpp), MIT license.

use std::collections::HashSet;

use crate::core::arith_rewriter::TACTIC_ARITH_OPTIONS;
use crate::core::ast::{
    AstManager, Expr, FAMILY_ARITH, KIND_APP, KIND_QUANTIFIER, OP_ADD, OP_AND, OP_GE, OP_GT,
    OP_IDIV, OP_LE, OP_LT, OP_MOD, OP_MUL, OP_NUM, OP_OR, OP_UNINTERPRETED, OP_XOR, SORT_BOOL,
    SORT_REAL,
};
use crate::core::ctx_simplify::ctx_simplify;
use crate::core::goal::Goal;
use crate::core::poly_rewriter::ArithRewriterOptions;
use crate::core::propagate_values::propagate_values;
use crate::core::qe_lite::apply_qe_lite;
use crate::core::rewriter::{Rewriter, RewriterOptions, TACTIC_REWRITER_OPTIONS};
use crate::core::rewriter_tpl::{DefaultRewriterConfig, RewriterTpl};
use crate::util::error::SmtError;

fn simplify(m: &mut AstManager, goal: &mut Goal, options: RewriterOptions) -> Result<(), SmtError> {
    if goal.is_inconsistent {
        return Ok(());
    }
    let mut rewriter = Rewriter::new(m, options, false);
    let size = goal.forms.len();
    let mut rewritten = -1;
    let mut index = 0;
    while index < size && !goal.is_inconsistent {
        let result = rewriter.rewrite(m, goal.forms.items[index])?;
        if rewritten != -1 {
            m.dec_ref(rewritten)?;
        }
        rewritten = result;
        goal.update(m, index, rewritten)?;
        index += 1;
    }
    if rewritten != -1 {
        m.dec_ref(rewritten)?;
    }
    goal.elim_redundancies(m)?;
    rewriter.release(m)
}

fn elim_uncnstr(m: &mut AstManager, goal: &Goal) -> Result<(), SmtError> {
    let is_rewriting = !super::elim_uncnstr::unconstrained_consts(m, goal)?.is_empty();
    pin_quantifier_bodies(m, goal)?;
    if !is_rewriting {
        return Ok(());
    }
    let mut rewriter = RewriterTpl::new(m, DefaultRewriterConfig);
    for _ in 0..2 {
        for form in goal.forms.items.iter().copied() {
            let result = rewriter.rewrite(m, form)?;
            m.dec_ref(result)?;
        }
        rewriter.reset(m)?;
    }
    rewriter.release(m)
}

fn pin_quantifier_bodies(m: &mut AstManager, goal: &Goal) -> Result<(), SmtError> {
    let mut visited = HashSet::new();
    let mut disabled = HashSet::new();
    let mut todo = goal.forms.items.clone();
    while let Some(expr) = todo.pop() {
        if visited.contains(&expr) {
            continue;
        }
        visited.insert(expr);
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            let body = m.get_quantifier(expr)?.body;
            if !disabled.contains(&body) {
                m.inc_ref(body);
                let mut body_todo = vec![body];
                while let Some(current) = body_todo.pop() {
                    if disabled.contains(&current) {
                        continue;
                    }
                    disabled.insert(current);
                    if m.kinds[current as usize] == KIND_APP {
                        m.push_args(current, &mut body_todo);
                    }
                }
            }
            todo.push(body);
        } else if m.kinds[expr as usize] == KIND_APP {
            m.push_args(expr, &mut todo);
        }
    }
    Ok(())
}

pub(super) fn initial_goal(m: &mut AstManager, assertions: &[Expr]) -> Result<Goal, SmtError> {
    let mut goal = Goal::new();
    for &assertion in assertions {
        goal.assert(m, assertion)?;
    }
    Ok(goal)
}

fn preamble(
    m: &mut AstManager,
    goal: &mut Goal,
    pull_ite: RewriterOptions,
) -> Result<(), SmtError> {
    simplify(m, goal, TACTIC_REWRITER_OPTIONS)?;
    if !goal.is_decided() {
        propagate_values(m, goal)?;
    }
    if !goal.is_decided() {
        ctx_simplify(m, goal)?;
    }
    if !goal.is_decided() {
        simplify(m, goal, pull_ite)?;
    }
    Ok(())
}

/// mk_ufnia_tactic, up to the SMT kernel: mk_quant_preprocessor without solve-eqs, then qe-lite.
pub fn apply_ufnia_tactic(m: &mut AstManager, assertions: &[Expr]) -> Result<Goal, SmtError> {
    let mut goal = initial_goal(m, assertions)?;
    preamble(
        m,
        &mut goal,
        RewriterOptions {
            is_pulling_cheap_ite: true,
            ..TACTIC_REWRITER_OPTIONS
        },
    )?;
    if !goal.is_decided() {
        elim_uncnstr(m, &goal)?;
    }
    if !goal.is_decided() {
        simplify(m, &mut goal, TACTIC_REWRITER_OPTIONS)?;
    }
    if !goal.is_decided() {
        apply_qe_lite(m, &mut goal)?;
    }
    Ok(goal)
}

struct GoalProbes {
    has_patterns: bool,
    num_exprs: usize,
}

fn quantifier_probes(m: &AstManager, goal: &Goal) -> Result<GoalProbes, SmtError> {
    let mut seen = HashSet::new();
    let mut todo = goal.forms.items.clone();
    let mut has_patterns = false;
    let mut num_exprs = 0;
    while let Some(expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        num_exprs += 1;
        match m.kinds[expr as usize] {
            KIND_QUANTIFIER => {
                let quantifier = m.get_quantifier(expr)?;
                has_patterns |= !quantifier.patterns.is_empty();
                todo.push(quantifier.body);
                todo.extend_from_slice(&quantifier.patterns);
            }
            KIND_APP => {
                // expr_counter_proc counts the binary applications in a flattened associative term.
                if matches!(m.get_op(expr), OP_AND | OP_OR | OP_XOR | OP_ADD | OP_MUL) {
                    num_exprs += m.get_num_args(expr) - 2;
                }
                m.push_args(expr, &mut todo);
            }
            _ => {}
        }
    }
    Ok(GoalProbes {
        has_patterns,
        num_exprs,
    })
}

// quant_tactics.cpp runs solve-eqs only on goals without patterns. AUFLIA skips it and
// runs SMT with qi.cost=0 on goals of at most 128 expressions before trying plain SMT.
pub(super) fn apply_quantified_tactic(
    m: &mut AstManager,
    assertions: &[Expr],
    auflia: bool,
) -> Result<(Goal, bool), SmtError> {
    let mut goal = initial_goal(m, assertions)?;
    preamble(
        m,
        &mut goal,
        RewriterOptions {
            is_pulling_cheap_ite: true,
            is_local_ctx: true,
            ..TACTIC_REWRITER_OPTIONS
        },
    )?;
    if !goal.is_decided() && !auflia && !quantifier_probes(m, &goal)?.has_patterns {
        super::solve_eqs::solve_eqs(m, &mut goal)?;
    }
    if !goal.is_decided() {
        super::elim_uncnstr::elim_uncnstr(m, &mut goal)?;
    }
    if !goal.is_decided() {
        simplify(m, &mut goal, TACTIC_REWRITER_OPTIONS)?;
    }
    let zero_cost = auflia && !goal.is_decided() && quantifier_probes(m, &goal)?.num_exprs <= 128;
    Ok((goal, zero_cost))
}

enum DefaultBranch {
    Preamble,
    GroundBool,
    Specialist,
}

// default_tactic.cpp probes the simplified goal. On the encoder's sorts, a user sort
// excludes all specialists. Otherwise QF_AUFLIA, QF_NIA and LIRA cover all the arithmetic
// branches that can match. The pure Boolean case is complete in the kernel too.
fn default_branch(m: &AstManager, goal: &Goal) -> Result<DefaultBranch, SmtError> {
    let mut todo = goal.forms.items.clone();
    let mut seen = HashSet::new();
    let mut ground_bools = true;
    let mut qfauflia = true;
    let mut qfnia = true;
    let mut nonlinear = false;
    let mut lira = true;
    while let Some(expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        let sort = m.sorts[expr as usize];
        if sort > SORT_REAL {
            return Ok(DefaultBranch::Preamble);
        }
        if sort == SORT_REAL {
            return Ok(DefaultBranch::Specialist);
        }
        ground_bools &= sort == SORT_BOOL;
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            ground_bools = false;
            qfauflia = false;
            qfnia = false;
            let quantifier = m.get_quantifier(expr)?;
            lira &= quantifier.patterns.is_empty();
            todo.push(quantifier.body);
            todo.extend_from_slice(&quantifier.patterns);
            continue;
        }
        if m.kinds[expr as usize] != KIND_APP {
            continue;
        }
        m.push_args(expr, &mut todo);
        let op = m.get_op(expr);
        if op == OP_UNINTERPRETED && m.get_num_args(expr) != 0 {
            lira = false;
            qfnia = false;
        }
        if m.get_family(expr) != FAMILY_ARITH {
            continue;
        }
        match op {
            OP_LE | OP_GE | OP_LT | OP_GT | OP_ADD | OP_NUM => {}
            OP_MUL => {
                let coefficient_first =
                    m.get_num_args(expr) == 2 && m.is_numeral(m.get_arg(expr, 0));
                qfauflia &= coefficient_first;
                nonlinear |= !coefficient_first;
                lira &= coefficient_first
                    || (m.get_num_args(expr) == 2 && m.is_numeral(m.get_arg(expr, 1)));
            }
            OP_IDIV | OP_MOD => {
                let divisor = m.get_arg(expr, 1);
                qfauflia = false;
                nonlinear |= !m.is_numeral(divisor);
                qfnia &= m.is_ground(expr);
                lira &= m.is_ground(expr) && m.get_numeral(divisor).is_some_and(|n| !n.is_zero());
            }
            _ => qfauflia = false,
        }
    }
    Ok(if ground_bools {
        DefaultBranch::GroundBool
    } else if qfauflia || (qfnia && nonlinear) || lira {
        DefaultBranch::Specialist
    } else {
        DefaultBranch::Preamble
    })
}

/// Z3 4.8.9's default_tactic.cpp and qflia_tactic.cpp, up to the SMT kernel.
pub fn apply_default_tactic(m: &mut AstManager, assertions: &[Expr]) -> Result<Goal, SmtError> {
    let mut goal = initial_goal(m, assertions)?;
    simplify(m, &mut goal, TACTIC_REWRITER_OPTIONS)?;
    if goal.is_decided() {
        return Ok(goal);
    }
    match default_branch(m, &goal)? {
        DefaultBranch::Preamble => {}
        DefaultBranch::GroundBool => return Ok(goal),
        DefaultBranch::Specialist => {
            return Err(SmtError::Unsupported(
                "the default tactic selected a specialist solver".into(),
            ));
        }
    }
    preamble(
        m,
        &mut goal,
        RewriterOptions {
            is_pulling_cheap_ite: true,
            is_local_ctx: true,
            arith: ArithRewriterOptions {
                is_hoisting_ite: true,
                ..TACTIC_ARITH_OPTIONS
            },
            ..TACTIC_REWRITER_OPTIONS
        },
    )?;
    if !goal.is_decided() {
        super::solve_eqs::solve_eqs(m, &mut goal)?;
    }
    if !goal.is_decided() {
        super::elim_uncnstr::elim_uncnstr(m, &mut goal)?;
    }
    if !goal.is_decided() {
        simplify(
            m,
            &mut goal,
            RewriterOptions {
                arith: ArithRewriterOptions {
                    is_arith_lhs: true,
                    ..TACTIC_ARITH_OPTIONS
                },
                ..TACTIC_REWRITER_OPTIONS
            },
        )?;
    }
    Ok(goal)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::smtlib_parser::parse_smtlib;
    use crate::util::rlimit::ResourceLimit;
    use prove_decide::Limits;

    #[test]
    fn auflia_probes_the_preprocessed_goal() {
        let cup = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../tests/fixtures/smt/logics/uf-cup.smt"
        ));
        let clean = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../tests/fixtures/smt/clean_proof-39.smt"
        ));
        for (text, original_logic, size) in [(cup, "UF", 28), (clean, "UFNIA", 142)] {
            let text = text.replace(
                &format!("(set-logic {original_logic})"),
                "(set-logic AUFLIA)",
            );
            let mut m =
                AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)));
            let problem = parse_smtlib(&text, &mut m, |_, _| Ok(())).unwrap();
            let (goal, zero_cost) =
                apply_quantified_tactic(&mut m, &problem.assertions, true).unwrap();
            let probes = quantifier_probes(&m, &goal).unwrap();
            assert!(probes.has_patterns);
            assert_eq!(probes.num_exprs, size);
            assert_eq!(zero_cost, size <= 128);
        }
    }
}
