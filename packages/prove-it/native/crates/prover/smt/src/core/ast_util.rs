//! Ported from Z3 (src/ast/ast_util.cpp), MIT license.

use std::collections::{HashMap, HashSet};

use crate::core::ast::{AstManager, Expr, OP_AND, OP_IMPLIES, OP_NOT, OP_OR};
use crate::core::ref_vector::RefVector;
use crate::util::error::SmtError;

pub fn mk_not(m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
    if m.is_not(expr) {
        Ok(m.get_arg(expr, 0))
    } else if m.is_true(expr) {
        Ok(m.false_expr)
    } else if m.is_false(expr) {
        Ok(m.true_expr)
    } else {
        m.mk_not(expr)
    }
}

fn replace_by_last(
    m: &mut AstManager,
    result: &mut RefVector,
    index: usize,
) -> Result<(), SmtError> {
    let last = result.items[result.len() - 1];
    result.set(m, index, last)?;
    result.pop(m)
}

fn flatten_vector(
    m: &mut AstManager,
    result: &mut RefVector,
    is_and: bool,
) -> Result<(), SmtError> {
    let mut pin = RefVector::new();
    let mut seen = HashSet::new();
    let junction = if is_and { OP_AND } else { OP_OR };
    let dual = if is_and { OP_OR } else { OP_AND };
    let unit = if is_and { m.true_expr } else { m.false_expr };
    let zero = if is_and { m.false_expr } else { m.true_expr };
    let mut index = 0;
    while index < result.len() {
        let expr = result.items[index];
        if !seen.insert(expr) {
            replace_by_last(m, result, index)?;
            continue;
        }
        pin.push(m, expr);
        let inner = if m.is_not(expr) {
            m.get_arg(expr, 0)
        } else {
            -1
        };
        let inner_op = if inner == -1 { -1 } else { m.get_op(inner) };
        if m.get_op(expr) == junction {
            for arg_index in 0..m.get_num_args(expr) {
                let arg = m.get_arg(expr, arg_index);
                result.push(m, arg);
            }
            replace_by_last(m, result, index)?;
            continue;
        }
        if inner_op == OP_NOT {
            let arg = m.get_arg(inner, 0);
            result.set(m, index, arg)?;
            continue;
        }
        if inner_op == dual {
            for arg_index in 0..m.get_num_args(inner) {
                let arg = m.get_arg(inner, arg_index);
                let negated = mk_not(m, arg)?;
                result.push(m, negated);
            }
            replace_by_last(m, result, index)?;
            continue;
        }
        if is_and && inner_op == OP_IMPLIES {
            let first = m.get_arg(inner, 0);
            result.push(m, first);
            let second = m.get_arg(inner, 1);
            let negated = mk_not(m, second)?;
            result.set(m, index, negated)?;
            continue;
        }
        if !is_and && m.get_op(expr) == OP_IMPLIES {
            let second = m.get_arg(expr, 1);
            result.push(m, second);
            let first = m.get_arg(expr, 0);
            let negated = mk_not(m, first)?;
            result.set(m, index, negated)?;
            continue;
        }
        if expr == unit || inner == zero {
            replace_by_last(m, result, index)?;
            continue;
        }
        if expr == zero || inner == unit {
            result.reset(m)?;
            result.push(m, zero);
            break;
        }
        index += 1;
    }
    pin.reset(m)
}

pub fn flatten_and_vector(m: &mut AstManager, result: &mut RefVector) -> Result<(), SmtError> {
    flatten_vector(m, result, true)
}

pub fn flatten_or_vector(m: &mut AstManager, result: &mut RefVector) -> Result<(), SmtError> {
    flatten_vector(m, result, false)
}

/// push_not with Z3's references: the result comes with a reference, which the caller releases.
pub fn push_not_owned(m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
    let mut frames = vec![(expr, 0, 0)];
    let mut cache = HashMap::new();
    let mut args = RefVector::new();
    while let Some((current, next, start)) = frames.last_mut() {
        let op = m.get_op(*current);
        let result = if let Some(&cached) = cache.get(current) {
            cached
        } else if op != OP_AND && op != OP_OR {
            mk_not(m, *current)?
        } else if *next < m.get_num_args(*current) {
            let arg = m.get_arg(*current, *next);
            *next += 1;
            frames.push((arg, 0, args.len()));
            continue;
        } else if op == OP_AND {
            m.mk_or(&args.items[*start..])?
        } else {
            m.mk_and(&args.items[*start..])?
        };
        if m.get_ref_count(*current) > 1 && (op == OP_AND || op == OP_OR) {
            cache.insert(*current, result);
        }
        m.inc_ref(result);
        args.shrink(m, *start)?;
        frames.pop();
        if frames.is_empty() {
            return Ok(result);
        }
        args.push_owned(result);
    }
    unreachable!("the root frame returns its result")
}
