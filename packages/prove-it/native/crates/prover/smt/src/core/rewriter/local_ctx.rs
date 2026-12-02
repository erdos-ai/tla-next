//! Ported from Z3 4.8.9 (src/ast/rewriter/bool_rewriter.cpp), MIT license.

use super::{
    AstManager, Expr, HashSet, LastResult, OP_EQ, OP_ITE, OP_OR, SORT_BOOL, SmtError, ThRewriterCfg,
};

#[derive(Default)]
struct Literals {
    positive: HashSet<Expr>,
    negative: HashSet<Expr>,
}

impl Literals {
    fn value(&self, m: &AstManager, arg: Expr) -> Option<bool> {
        let neg = m.is_not(arg);
        let atom = if neg { m.get_arg(arg, 0) } else { arg };
        if self.negative.contains(&atom) {
            Some(!neg)
        } else if self.positive.contains(&atom) {
            Some(neg)
        } else {
            None
        }
    }

    fn push(&mut self, m: &AstManager, arg: Expr, args: &mut Vec<Expr>) {
        let fresh = if m.is_not(arg) {
            self.negative.insert(m.get_arg(arg, 0))
        } else {
            self.positive.insert(arg)
        };
        if fresh {
            args.push(arg);
        }
    }
}

impl ThRewriterCfg {
    pub(super) fn local_ctx_simp(
        &mut self,
        m: &mut AstManager,
        args: &[Expr],
    ) -> Result<Option<Expr>, SmtError> {
        let mut args = args.to_vec();
        let mut forward = true;
        let mut modified = false;
        let mut simplified = false;
        let mut last = LastResult::new();
        loop {
            self.local_ctx_cost += 2 * args.len();
            let mut lits = Literals::default();
            let mut next = Vec::with_capacity(args.len());
            for i in 0..args.len() {
                let mut arg = args[if forward { i } else { args.len() - 1 - i }];
                if m.is_not(arg)
                    && let inner = m.get_arg(arg, 0)
                    && m.get_op(inner) == OP_OR
                    && let Some(new) = self.simp_nested_not_or(m, &mut last, &lits, inner)?
                {
                    arg = new;
                    modified = true;
                }
                if let Some(new) = self.simp_nested_eq_ite(m, &mut last, &lits, arg)? {
                    arg = new;
                    modified = true;
                }
                if m.is_true(arg) {
                    return Ok(Some(arg));
                }
                if m.get_op(arg) == OP_OR {
                    for j in 0..m.get_num_args(arg) {
                        lits.push(m, m.get_arg(arg, j), &mut next);
                    }
                } else if !m.is_false(arg) {
                    lits.push(m, arg, &mut next);
                }
            }
            if !forward {
                if !modified {
                    return if simplified {
                        m.mk_or(&args).map(Some)
                    } else {
                        Ok(None)
                    };
                }
                next.reverse();
                simplified = true;
                modified = false;
            }
            args = next;
            forward = !forward;
        }
    }

    fn simp_nested_not_or(
        &mut self,
        m: &mut AstManager,
        last: &mut LastResult,
        lits: &Literals,
        inner: Expr,
    ) -> Result<Option<Expr>, SmtError> {
        let len = m.get_num_args(inner);
        self.local_ctx_cost += len;
        let mut kept = Vec::with_capacity(len);
        for i in 0..len {
            let arg = m.get_arg(inner, i);
            match lits.value(m, arg) {
                Some(true) => return Ok(Some(m.false_expr)),
                Some(false) => {}
                None => kept.push(arg),
            }
        }
        if kept.len() == len {
            return Ok(None);
        }
        match kept.as_slice() {
            [] => Ok(Some(m.true_expr)),
            [only] => self.mk_not(m, last, *only).map(Some),
            _ => {
                let or = m.mk_or(&kept)?;
                m.mk_not(or).map(Some)
            }
        }
    }

    fn simp_nested_eq_ite(
        &mut self,
        m: &mut AstManager,
        last: &mut LastResult,
        lits: &Literals,
        expr: Expr,
    ) -> Result<Option<Expr>, SmtError> {
        self.local_ctx_cost += 3;
        let neg = m.is_not(expr);
        let inner = if neg { m.get_arg(expr, 0) } else { expr };
        let op = m.get_op(inner);
        if op != OP_EQ && op != OP_ITE {
            return Ok(None);
        }
        let mut args = m.get_args(inner);
        let mut modified = false;
        for arg in &mut args {
            if let Some(value) = lits.value(m, *arg) {
                *arg = if value { m.true_expr } else { m.false_expr };
                modified = true;
            }
        }
        if !modified {
            return Ok(None);
        }
        let result = if op == OP_EQ {
            self.mk_eq(m, last, args[0], args[1])?
        } else {
            self.mk_nested_ite(m, last, args[0], args[1], args[2])?
        };
        if neg {
            self.mk_not(m, last, result).map(Some)
        } else {
            Ok(Some(result))
        }
    }

    fn mk_nested_ite(
        &mut self,
        m: &mut AstManager,
        last: &mut LastResult,
        condition: Expr,
        then_branch: Expr,
        else_branch: Expr,
    ) -> Result<Expr, SmtError> {
        if m.is_true(condition) || then_branch == else_branch {
            return Ok(then_branch);
        }
        if m.is_false(condition) {
            return Ok(else_branch);
        }
        if m.sorts[then_branch as usize] == SORT_BOOL {
            if m.is_true(then_branch) {
                return if m.is_false(else_branch) {
                    Ok(condition)
                } else {
                    m.mk_or(&[condition, else_branch])
                };
            }
            if m.is_false(then_branch) {
                if m.is_true(else_branch) {
                    return self.mk_not(m, last, condition);
                }
                let not_else = self.mk_not(m, last, else_branch)?;
                let or = m.mk_or(&[condition, not_else])?;
                return m.mk_not(or);
            }
            if m.is_true(else_branch) {
                let not_condition = self.mk_not(m, last, condition)?;
                return m.mk_or(&[not_condition, then_branch]);
            }
            if m.is_false(else_branch) || condition == else_branch {
                let not_condition = self.mk_not(m, last, condition)?;
                let not_then = self.mk_not(m, last, then_branch)?;
                let or = m.mk_or(&[not_condition, not_then])?;
                return m.mk_not(or);
            }
            if condition == then_branch {
                return m.mk_or(&[condition, else_branch]);
            }
            if (m.is_not(then_branch) && m.get_arg(then_branch, 0) == else_branch)
                || (m.is_not(else_branch) && m.get_arg(else_branch, 0) == then_branch)
            {
                return self.mk_eq(m, last, condition, then_branch);
            }
        }
        m.mk_app(
            OP_ITE,
            &[condition, then_branch, else_branch],
            m.sorts[then_branch as usize],
        )
    }
}
