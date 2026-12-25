//! Ported from Z3 4.8.9 (src/tactic/core/solve_eqs_tactic.cpp), MIT license.
//! The default preamble uses the integer theory and ite solvers, with unlimited occurrences.

mod context;
mod hoist;

use prove_decide::{IntMap, IntSet};

use self::hoist::HoistRewriter;
use crate::core::ast::{
    AstManager, Expr, KIND_QUANTIFIER, OP_ADD, OP_EQ, OP_ITE, OP_MOD, OP_MUL, OP_NOT, OP_SUB,
    SORT_INT, SmtSymbol,
};
use crate::core::expr_ref;
use crate::core::goal::Goal;
use crate::core::ref_vector::RefVector;
use crate::core::rewriter::{Rewriter, TACTIC_REWRITER_OPTIONS};
use crate::core::rewriter_tpl::RewriterTpl;
use crate::util::error::SmtError;
use crate::util::ordered_map::OrderedMap;

fn push_children(m: &AstManager, expr: Expr, todo: &mut Vec<Expr>) -> Result<(), SmtError> {
    if m.kinds[expr as usize] == KIND_QUANTIFIER {
        let q = m.get_quantifier(expr)?;
        todo.extend(q.annotations().iter().rev());
        todo.push(q.body);
    } else if m.is_app(expr) {
        todo.extend(m.get_arg_slice(expr).iter().rev());
    }
    Ok(())
}

// Z3's occurs visits quantifier patterns as well as the body.
fn occurs(m: &AstManager, var: Expr, term: Expr) -> Result<bool, SmtError> {
    let mut visited = IntSet::default();
    let mut todo = vec![term];
    while let Some(expr) = todo.pop() {
        if expr == var {
            return Ok(true);
        }
        if visited.insert(expr) {
            push_children(m, expr, &mut todo)?;
        }
    }
    Ok(false)
}

type Solution = (Expr, Expr);
type Candidates = IntMap<Expr, Expr>;

fn available(m: &AstManager, candidates: &Candidates, var: Expr) -> bool {
    m.is_uninterpreted_const(var) && !candidates.contains_key(&var)
}

fn solve_sum(
    m: &mut AstManager,
    candidates: &Candidates,
    sum: Expr,
    mut rhs: Expr,
) -> Result<Option<Solution>, SmtError> {
    if m.get_op(sum) != OP_ADD {
        return Ok(None);
    }
    let terms = m.get_args(sum);
    for (i, term) in terms.iter().copied().enumerate() {
        let var = m.get_times_minus_one_arg(term).unwrap_or(term);
        if !available(m, candidates, var) || occurs(m, var, rhs)? {
            continue;
        }
        let mut others = Vec::new();
        for (j, &other) in terms.iter().enumerate() {
            if i != j {
                others.push(other);
            }
        }
        let mut repeated = false;
        for &other in &others {
            repeated |= occurs(m, var, other)?;
        }
        if repeated {
            continue;
        }
        if var != term {
            let minus_one = m.get_arg(term, 0);
            rhs = m.mk_app(OP_MUL, &[minus_one, rhs], SORT_INT)?;
            for other in &mut others {
                *other = m.mk_app(OP_MUL, &[minus_one, *other], SORT_INT)?;
            }
        }
        let def = match others.as_slice() {
            [] => rhs,
            [other] => m.mk_app(OP_SUB, &[rhs, *other], SORT_INT)?,
            _ => {
                let rest = m.mk_app(OP_ADD, &others, SORT_INT)?;
                m.mk_app(OP_SUB, &[rhs, rest], SORT_INT)?
            }
        };
        return Ok(Some((var, def)));
    }
    Ok(None)
}

fn modular_equality(m: &AstManager, lhs: Expr, rhs: Expr) -> Option<(Expr, Expr, Expr)> {
    if m.get_op(lhs) != OP_MOD {
        return None;
    }
    let modulus = m.get_arg(lhs, 1);
    if !m.get_numeral(modulus)?.is_positive() {
        return None;
    }
    let rhs = if m.get_op(rhs) == OP_MOD && m.get_arg(rhs, 1) == modulus {
        m.get_arg(rhs, 0)
    } else if m.get_numeral(rhs)?.is_zero() {
        rhs
    } else {
        return None;
    };
    Some((m.get_arg(lhs, 0), rhs, modulus))
}

fn solve_equality(
    m: &mut AstManager,
    candidates: &Candidates,
    mut lhs: Expr,
    mut rhs: Expr,
) -> Result<Option<Solution>, SmtError> {
    let mut unwrapped_modulus = None;
    let mut has_nested_modulus = false;
    let (var, mut def) = loop {
        if available(m, candidates, lhs) && !occurs(m, lhs, rhs)? {
            break (lhs, rhs);
        }
        if available(m, candidates, rhs) && !occurs(m, rhs, lhs)? {
            break (rhs, lhs);
        }
        if let Some(solution) = solve_sum(m, candidates, lhs, rhs)? {
            break solution;
        }
        if let Some(solution) = solve_sum(m, candidates, rhs, lhs)? {
            break solution;
        }
        let Some((next_lhs, next_rhs, modulus)) =
            modular_equality(m, lhs, rhs).or_else(|| modular_equality(m, rhs, lhs))
        else {
            return Ok(None);
        };
        has_nested_modulus = unwrapped_modulus.is_some();
        unwrapped_modulus = Some(modulus);
        lhs = next_lhs;
        rhs = next_rhs;
    };
    if has_nested_modulus {
        // Z3 4.8.9 drops the inner remainder's bounds when building this substitution.
        return Err(SmtError::UnsoundTactic(
            "solve-eqs substitution through nested modulo equalities",
        ));
    }
    if let Some(modulus) = unwrapped_modulus {
        let fresh = m.mk_fresh_const(Some(&SmtSymbol::Name("mod".into())), SORT_INT)?;
        let multiple = m.mk_app(OP_MUL, &[fresh, modulus], SORT_INT)?;
        def = m.mk_app(OP_ADD, &[def, multiple], SORT_INT)?;
    }
    Ok(Some((var, def)))
}

fn solve(
    m: &mut AstManager,
    candidates: &Candidates,
    form: Expr,
) -> Result<Option<Solution>, SmtError> {
    match m.get_op(form) {
        OP_EQ => solve_equality(m, candidates, m.get_arg(form, 0), m.get_arg(form, 1)),
        OP_ITE => {
            let cond = m.get_arg(form, 0);
            let then_eq = m.get_arg(form, 1);
            let else_eq = m.get_arg(form, 2);
            if m.get_op(then_eq) == OP_EQ && m.get_op(else_eq) == OP_EQ {
                for (i, j) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
                    let var = m.get_arg(then_eq, i);
                    let then_value = m.get_arg(then_eq, 1 - i);
                    let else_value = m.get_arg(else_eq, 1 - j);
                    if var == m.get_arg(else_eq, j)
                        && available(m, candidates, var)
                        && !occurs(m, var, cond)?
                        && !occurs(m, var, then_value)?
                        && !occurs(m, var, else_value)?
                    {
                        let def = m.mk_app(
                            OP_ITE,
                            &[cond, then_value, else_value],
                            m.sorts[var as usize],
                        )?;
                        return Ok(Some((var, def)));
                    }
                }
            }
            Ok(None)
        }
        OP_NOT if available(m, candidates, m.get_arg(form, 0)) => {
            Ok(Some((m.get_arg(form, 0), m.false_expr)))
        }
        _ if available(m, candidates, form) => Ok(Some((form, m.true_expr))),
        _ => Ok(None),
    }
}

// In Z3's sort_vars, a back edge drops the definition of the variable it reaches.
fn sort_vars(
    m: &AstManager,
    vars: &[Expr],
    candidates: &mut Candidates,
) -> Result<Vec<Expr>, SmtError> {
    let mut ordered = Vec::new();
    let mut done = IntSet::default();
    let mut visiting = IntSet::default();
    let mut todo = Vec::new();
    let mut children = Vec::new();
    for &var in vars {
        m.limit.checkpoint()?;
        todo.push((var, false));
        while let Some((expr, exiting)) = todo.pop() {
            if exiting {
                visiting.remove(&expr);
                if candidates.contains_key(&expr) {
                    ordered.push(expr);
                }
                done.insert(expr);
            } else if !done.contains(&expr) {
                if let Some(&def) = candidates.get(&expr) {
                    if visiting.insert(expr) {
                        todo.push((expr, true));
                        todo.push((def, false));
                    } else {
                        candidates.remove(&expr);
                    }
                } else {
                    todo.push((expr, true));
                    push_children(m, expr, &mut children)?;
                    todo.extend(children.drain(..).map(|child| (child, false)));
                }
            }
        }
    }
    Ok(ordered)
}

fn distribute_and_or(m: &mut AstManager, goal: &mut Goal) -> Result<(), SmtError> {
    let mut rewriter = Rewriter::new(m, TACTIC_REWRITER_OPTIONS, false);
    let mut hoist = RewriterTpl::new(m, HoistRewriter);
    let mut simplified = -1;
    let mut distributed = -1;
    for i in 0..goal.forms.len() {
        if goal.is_inconsistent {
            break;
        }
        m.limit.checkpoint()?;
        let form = rewriter.rewrite(m, goal.forms.items[i])?;
        simplified = expr_ref::assign_owned(m, simplified, form)?;
        let form = hoist.rewrite(m, simplified)?;
        distributed = expr_ref::assign_owned(m, distributed, form)?;
        goal.update(m, i, distributed)?;
    }
    expr_ref::release(m, distributed)?;
    expr_ref::release(m, simplified)?;
    rewriter.release(m)?;
    hoist.release(m)
}

#[derive(Default)]
struct Equations {
    candidates: Candidates,
    vars: Vec<Expr>,
    origins: RefVector,
    definitions: RefVector,
}

impl Equations {
    fn insert(&mut self, m: &mut AstManager, form: Expr, var: Expr, def: Expr) {
        self.candidates.insert(var, def);
        self.vars.push(var);
        self.origins.push(m, form);
        self.definitions.push(m, def);
    }
}

pub(super) fn solve_eqs(m: &mut AstManager, goal: &mut Goal) -> Result<(), SmtError> {
    let mut rewriter = Rewriter::new(m, TACTIC_REWRITER_OPTIONS, false);
    for round in 1..=20 {
        let mut eqs = Equations::default();
        if round < 3 {
            distribute_and_or(m, goal)?;
        }
        rewriter.set_substitution(m, OrderedMap::new())?;
        for &form in &goal.forms.items {
            m.limit.checkpoint()?;
            let outer = m.begin_temporaries();
            if let Some((var, def)) = solve(m, &eqs.candidates, form)? {
                eqs.insert(m, form, var, def);
            }
            m.end_temporaries(outer)?;
        }
        if round < 3 {
            context::collect_hoist(m, goal, &mut eqs)?;
        }
        let Equations {
            mut candidates,
            vars,
            mut origins,
            mut definitions,
        } = eqs;
        if vars.is_empty() {
            break;
        }
        let ordered = sort_vars(m, &vars, &mut candidates)?;
        let mut eliminated: IntSet<_> = vars
            .iter()
            .zip(origins.items.iter().copied())
            .filter_map(|(var, form)| candidates.contains_key(var).then_some(form))
            .collect();
        let mut normalized = RefVector::new();
        for &var in &ordered {
            m.limit.checkpoint()?;
            let def = rewriter.rewrite(m, candidates[&var])?;
            rewriter.get_substitution_mut().insert(var, def);
            normalized.push_owned(def);
        }
        definitions.reset(m)?;
        rewriter.reset(m)?;
        for index in 0..goal.forms.len() {
            m.limit.checkpoint()?;
            let form = goal.forms.items[index];
            if eliminated.remove(&form) {
                goal.update(m, index, m.true_expr)?;
            } else {
                let result = rewriter.rewrite(m, form)?;
                goal.update(m, index, result)?;
                m.dec_ref(result)?;
                if goal.is_inconsistent {
                    break;
                }
            }
        }
        origins.reset(m)?;
        if goal.is_inconsistent {
            normalized.reset(m)?;
            break;
        }
        // generic_model_converter::add retains each declaration and definition through the search.
        for &var in &ordered {
            m.inc_decl_ref(m.decls[var as usize]);
        }
        goal.elim_true(m)?;
        if round > 10 && ordered.len() == 1 {
            break;
        }
    }
    rewriter.release(m)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::smtlib_parser::parse_smtlib;
    use crate::util::rlimit::ResourceLimit;
    use prove_decide::Limits;

    #[test]
    fn solves_in_dependency_order_and_keeps_the_back_edge_of_a_cycle() {
        let declarations = "(declare-const x Int)(declare-const y Int)(declare-const z Int)
            (declare-const c Bool)(declare-fun f (Int) Int)(declare-fun p (Int) Bool)";
        for (assertions, expected, steps) in [
            (
                "(assert (= x (f y)))(assert (= y z))(assert (p x))",
                vec!["(p (f z))"],
                52,
            ),
            (
                "(assert (= x (f y)))(assert (= y (f x)))(assert (p y))",
                vec!["(= x (f (f x)))", "(p (f x))"],
                70,
            ),
            (
                "(assert (ite c (= x y) (= z x)))(assert (p x))",
                vec!["(p (ite c y z))"],
                44,
            ),
            (
                "(assert (= (mod (+ x 1) 3) (mod y 3)))(assert (p x))",
                vec!["(p x)"],
                48,
            ),
            (
                "(assert (= (mod (mod (f x) 3) 2) 0))(assert (p x))",
                vec!["(= (mod (mod (f x) 3) 2) 0)", "(p x)"],
                28,
            ),
            (
                "(assert (= x (f x)))(assert (p x))",
                vec!["(= x (f x))", "(p x)"],
                20,
            ),
            (
                "(assert (or (not (or (not (= x y)) (not (p x)))) (p z)))",
                vec!["(or (p y) (p z))"],
                77,
            ),
            (
                "(assert (= (+ x y z) 4))(assert (p x))",
                vec!["(p (+ 4 (* -1 y) (* -1 z)))"],
                60,
            ),
            (
                "(assert (or (and (= x y) (= y z) (p x)) (and (= x z) (p y))))(assert (p z))",
                vec!["(p x)", "(or (p y) (and (= x y) (= y x) (p x)))"],
                111,
            ),
        ] {
            let mut m =
                AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)));
            let mut goal = Goal::new();
            parse_smtlib(&format!("{declarations}{assertions}"), &mut m, |m, expr| {
                goal.assert(m, expr)
            })
            .unwrap();
            let start = m.limit.count();
            solve_eqs(&mut m, &mut goal).unwrap();
            assert_eq!(m.limit.count() - start, steps, "{assertions}");
            let actual: Vec<_> = goal
                .forms
                .items
                .iter()
                .map(|&expr| m.to_string(expr))
                .collect();
            assert_eq!(actual, expected, "{assertions}");
        }
    }
}
