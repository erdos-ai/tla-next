//! Ported from Z3 (src/cmd_context/check_logic.cpp), MIT license.

use std::collections::HashSet;

use super::Logic;
use crate::core::ast::{
    AstManager, Expr, FAMILY_USER, KIND_QUANTIFIER, KIND_VAR, OP_ADD, OP_DISTINCT, OP_DIV, OP_EQ,
    OP_GE, OP_GT, OP_IDIV, OP_ITE, OP_LE, OP_LT, OP_MOD, OP_MUL, OP_REM, OP_SUB, OP_TO_INT,
    OP_TO_REAL, OP_UMINUS, SORT_INT, SORT_REAL, Sort,
};
use crate::util::error::SmtError;

fn strip(m: &AstManager, expr: Expr, op: i32) -> Expr {
    if m.get_op(expr) == op {
        m.get_arg(expr, 0)
    } else {
        expr
    }
}

fn numeral(m: &AstManager, expr: Expr) -> bool {
    let integer = |e| m.is_numeral(strip(m, strip(m, e, OP_UMINUS), OP_TO_REAL));
    let e = strip(m, expr, OP_UMINUS);
    integer(e) || (m.get_op(e) == OP_DIV && m.get_arg_slice(e).iter().all(|arg| integer(*arg)))
}

fn diff_variable(m: &AstManager, expr: Expr) -> bool {
    m.get_family(expr) == FAMILY_USER || m.get_op(expr) == OP_ITE
}

fn diff_argument(m: &AstManager, mut expr: Expr) -> bool {
    loop {
        if diff_variable(m, expr) || numeral(m, expr) {
            return true;
        }
        if !matches!(m.get_op(expr), OP_ADD | OP_SUB) {
            return false;
        }
        let mut terms = m
            .get_arg_slice(expr)
            .iter()
            .filter(|arg| !numeral(m, **arg));
        let Some(&term) = terms.next() else {
            return true;
        };
        if terms.next().is_some() {
            return false;
        }
        expr = term;
    }
}

fn diff_predicate(m: &AstManager, mut lhs: Expr, mut rhs: Expr) -> bool {
    if diff_argument(m, lhs) && diff_argument(m, rhs) {
        return true;
    }
    if numeral(m, lhs) {
        std::mem::swap(&mut lhs, &mut rhs);
    }
    if !numeral(m, rhs) || m.get_op(lhs) != OP_SUB {
        return false;
    }
    let [a, b] = *m.get_arg_slice(lhs) else {
        return false;
    };
    (diff_variable(m, a) && diff_variable(m, b))
        || (m.get_op(a) == OP_ADD
            && m.get_op(b) == OP_ADD
            && m.get_num_args(a) == m.get_num_args(b)
            && [a, b].iter().all(|e| {
                let args = m.get_arg_slice(*e);
                !args.is_empty() && args.iter().all(|arg| *arg == args[0])
            }))
}

impl Logic {
    pub(in crate::core) fn restricts_terms(&self) -> bool {
        !self.unknown
    }

    fn allows_ast_sort(&self, sort: Sort) -> bool {
        match sort {
            SORT_INT => self.ints,
            SORT_REAL => self.reals,
            _ => true,
        }
    }

    pub(in crate::core) fn validate_declaration(
        &self,
        domain: &[Sort],
        range: Sort,
    ) -> Result<(), SmtError> {
        if (self.uf || domain.is_empty())
            && self.allows_ast_sort(range)
            && domain.iter().all(|sort| self.allows_ast_sort(*sort))
        {
            Ok(())
        } else {
            Err(SmtError::Unsupported(
                "a declaration outside the selected logic".into(),
            ))
        }
    }

    pub(in crate::core) fn allows_expr(
        &self,
        m: &AstManager,
        root: Expr,
    ) -> Result<bool, SmtError> {
        let mut seen = HashSet::new();
        let mut todo = vec![root];
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            let sort = m.sorts[expr as usize];
            let kind = m.kinds[expr as usize];
            let args = m.get_arg_slice(expr);
            let valid_op = match m.get_op(expr) {
                OP_TO_INT | OP_TO_REAL => self.ints && self.reals,
                OP_MUL if !self.nonlinear => {
                    args.iter().filter(|a| !numeral(m, **a)).nth(1).is_none()
                }
                OP_DIV | OP_IDIV | OP_MOD | OP_REM if !self.nonlinear => numeral(m, args[1]),
                OP_EQ | OP_LE | OP_LT | OP_GT | OP_GE
                    if self.diff && matches!(m.sorts[args[0] as usize], SORT_INT | SORT_REAL) =>
                {
                    diff_predicate(m, args[0], args[1])
                }
                OP_DISTINCT | OP_ITE if self.diff && matches!(sort, SORT_INT | SORT_REAL) => {
                    diff_argument(m, expr)
                }
                _ => true,
            };
            if !valid_op
                || !self.allows_ast_sort(sort)
                || (!self.quantifiers && matches!(kind, KIND_VAR | KIND_QUANTIFIER))
            {
                return Ok(false);
            }
            if kind == KIND_QUANTIFIER {
                todo.extend(m.get_quantifier(expr)?.annotations());
            }
            todo.extend(args);
        }
        Ok(true)
    }
}

pub(super) fn rejected_assertions(text: &str) -> Result<Vec<usize>, String> {
    use crate::core::smtlib_parser::{ParserMode, parse_solver_script};
    use crate::util::rlimit::ResourceLimit;
    use prove_decide::Limits;

    let limit = ResourceLimit::new(&Limits::new(f64::INFINITY, None, None));
    let mut manager = AstManager::new(limit);
    let script = parse_solver_script(text, &mut manager, ParserMode::ValidateLogic, |_, _| Ok(()))
        .map_err(|error| error.to_string())?;
    Ok(script.rejected_assertions)
}
