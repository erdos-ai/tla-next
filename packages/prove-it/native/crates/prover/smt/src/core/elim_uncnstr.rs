//! Ported from Z3 4.8.9 (src/tactic/core/collect_occs.cpp and elim_uncnstr_tactic.cpp), MIT
//! license.

use std::collections::{HashMap, HashSet};

use prove_num::Int;

use super::ast::{
    AstManager, Decl, Expr, KIND_APP, KIND_QUANTIFIER, OP_ADD, OP_AND, OP_EQ, OP_GE, OP_ITE, OP_LE,
    OP_MUL, OP_NOT, OP_OR, OP_SUB, SORT_BOOL, SORT_INT, Sort,
};
use super::expr_ref;
use super::goal::Goal;
use super::ref_vector::RefVector;
use super::rewriter_tpl::{LastResult, Reduced, RewriterConfig, RewriterTpl};
use crate::util::error::SmtError;

pub(super) fn unconstrained_consts(m: &AstManager, goal: &Goal) -> Result<HashSet<Expr>, SmtError> {
    let mut visited = HashSet::new();
    let mut once = HashSet::new();
    let mut todo = goal.forms.items.clone();
    while let Some(expr) = todo.pop() {
        if !visited.insert(expr) {
            once.remove(&expr);
        } else if m.is_uninterpreted_const(expr) {
            once.insert(expr);
        } else if m.kinds[expr as usize] == KIND_APP {
            m.push_args(expr, &mut todo);
        } else if m.kinds[expr as usize] == KIND_QUANTIFIER {
            todo.push(m.get_quantifier(expr)?.body);
        }
    }
    Ok(once)
}

#[derive(Default)]
struct ElimUnconstrained {
    vars: HashSet<Expr>,
    cache: HashMap<Expr, Expr>,
    cache_domain: RefVector,
    fresh_vars: RefVector,
}

// Z3's model converter keeps these definitions alive through the SMT search. Their
// references affect AST sharing, IDs and hence the search even for check-sat alone.
fn add_def(m: &mut AstManager, var: Expr, def: Expr) {
    m.inc_decl_ref(m.decls[var as usize]);
    m.inc_ref(def);
}

impl RewriterConfig for ElimUnconstrained {
    fn reduce_app(
        &mut self,
        m: &mut AstManager,
        _last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Reduced, SmtError> {
        let Some(index) = args.iter().position(|arg| self.vars.contains(arg)) else {
            return Ok(Reduced::Failed);
        };
        let op = m.func_decls[decl as usize].op;
        let eligible = match op {
            OP_EQ => m.is_bool(args[0]) || m.is_int(args[0]),
            OP_LE | OP_GE | OP_ADD | OP_NOT => true,
            OP_AND | OP_OR | OP_MUL => args.iter().all(|arg| self.vars.contains(arg)),
            OP_ITE => args[index + 1..].iter().any(|arg| self.vars.contains(arg)),
            _ => false,
        };
        if !eligible || !args.iter().all(|arg| m.is_ground_app(*arg)) {
            return Ok(Reduced::Failed);
        }
        let var = args[index];
        // process_eq constructs a value different from the other operand before allocating u.
        let different = if op == OP_EQ {
            let other = args[1 - index];
            if m.is_bool(other) {
                m.mk_app(OP_NOT, &[other], SORT_BOOL)?
            } else {
                let one = m.mk_numeral(&Int::one());
                m.mk_app(OP_ADD, &[other, one], SORT_INT)?
            }
        } else {
            -1
        };

        let app = m.mk_app(decl, args, sort)?;
        if let Some(&fresh) = self.cache.get(&app) {
            m.inc_ref(fresh);
            return Ok(Reduced::Done(fresh));
        }
        let fresh = m.mk_fresh_const(None, sort)?;
        self.fresh_vars.push(m, fresh);
        m.inc_decl_ref(m.decls[fresh as usize]);
        self.cache_domain.push(m, app);
        self.cache.insert(app, fresh);
        match op {
            OP_ITE => {
                if self.vars.contains(&args[1]) && self.vars.contains(&args[2]) {
                    add_def(m, args[1], fresh);
                    add_def(m, args[2], fresh);
                } else {
                    let take_then = self.vars.contains(&args[1]);
                    add_def(
                        m,
                        args[0],
                        if take_then { m.true_expr } else { m.false_expr },
                    );
                    add_def(m, if take_then { args[1] } else { args[2] }, fresh);
                }
            }
            OP_NOT => {
                let def = m.mk_app(OP_NOT, &[fresh], SORT_BOOL)?;
                add_def(m, var, def);
            }
            OP_AND | OP_OR | OP_MUL => {
                let identity = match op {
                    OP_AND => m.true_expr,
                    OP_OR => m.false_expr,
                    _ => m.mk_numeral(&Int::one()),
                };
                add_def(m, args[0], fresh);
                for &arg in &args[1..] {
                    add_def(m, arg, identity);
                }
            }
            OP_LE | OP_GE | OP_EQ => {
                let other = args[1 - index];
                let offset = if op == OP_EQ {
                    different
                } else {
                    let positive = (op == OP_LE) == (index == 0);
                    let one = m.mk_numeral(&Int::from(if positive { 1 } else { -1 }));
                    m.mk_app(OP_ADD, &[other, one], SORT_INT)?
                };
                let def = m.mk_app(OP_ITE, &[fresh, other, offset], m.sorts[other as usize])?;
                add_def(m, var, def);
            }
            OP_ADD => {
                let mut rest = args.to_vec();
                rest.remove(index);
                let def = if rest.is_empty() {
                    fresh
                } else {
                    let sum = if rest.len() == 1 {
                        rest[0]
                    } else {
                        m.mk_app(OP_ADD, &rest, SORT_INT)?
                    };
                    m.mk_app(OP_SUB, &[fresh, sum], SORT_INT)?
                };
                add_def(m, var, def);
            }
            _ => unreachable!(),
        }
        m.inc_ref(fresh);
        Ok(Reduced::Done(fresh))
    }

    fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.cache_domain.reset(m)?;
        self.fresh_vars.reset(m)
    }
}

pub(super) fn elim_uncnstr(m: &mut AstManager, goal: &mut Goal) -> Result<(), SmtError> {
    let vars = unconstrained_consts(m, goal)?;
    if vars.is_empty() {
        return Ok(());
    }
    let mut rw = RewriterTpl::new(
        m,
        ElimUnconstrained {
            vars,
            ..Default::default()
        },
    );
    let mut modified = true;
    let mut new_form = -1;
    loop {
        for index in 0..goal.forms.len() {
            let old_form = goal.forms.items[index];
            let rewritten = rw.rewrite(m, old_form)?;
            new_form = expr_ref::assign_owned(m, new_form, rewritten)?;
            if old_form != new_form {
                modified = true;
                goal.update(m, index, new_form)?;
            }
        }
        if !modified {
            break;
        }
        modified = false;
        rw.reset(m)?;
        rw.cfg.vars = unconstrained_consts(m, goal)?;
        if rw.cfg.vars.is_empty() {
            break;
        }
    }
    rw.release(m)?;
    expr_ref::release(m, new_form)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::smtlib_parser::parse_smtlib;
    use crate::util::rlimit::ResourceLimit;
    use prove_decide::Limits;

    fn rewrite(text: &str) -> Vec<String> {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut m = AstManager::new(ResourceLimit::new(&limits));
        let mut goal = Goal::new();
        parse_smtlib(text, &mut m, |m, form| goal.assert(m, form)).unwrap();
        elim_uncnstr(&mut m, &mut goal).unwrap();
        goal.forms
            .items
            .iter()
            .map(|&form| m.to_string(form))
            .collect()
    }

    #[test]
    fn abstracts_a_shared_sum_once_and_keeps_uninterpreted_equality() {
        let script = "
            (declare-sort U 0)
            (declare-fun a () Int) (declare-fun b () Int)
            (declare-fun v () U) (declare-fun w () U)
            (declare-fun f (Int) Bool)
            (assert (f (+ a b))) (assert (not (f (+ a b)))) (assert (= v w))";
        assert_eq!(rewrite(script), ["(f k!0)", "(not (f k!0))", "(= v w)"]);
    }

    #[test]
    fn recollects_unconstrained_constants_between_rounds() {
        let script = "
            (declare-fun a () Int) (declare-fun b () Int) (declare-fun p () Bool)
            (assert (<= (+ a b) 0)) (assert (not p))";
        assert_eq!(rewrite(script), ["k!2", "k!1"]);
    }
}
