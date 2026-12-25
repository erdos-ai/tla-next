//! Contextual equation collection in solve_eqs_tactic.cpp.

use prove_decide::IntSet;

use super::{Equations, available, occurs};
use crate::core::ast::{AstManager, Expr, KIND_QUANTIFIER, OP_EQ, OP_OR};
use crate::core::ast_util::{flatten_and_vector, flatten_or_vector};
use crate::core::goal::Goal;
use crate::core::ref_vector::RefVector;
use crate::util::error::SmtError;

fn negated_or(m: &AstManager, expr: Expr) -> bool {
    m.is_not(expr) && m.get_op(m.get_arg(expr, 0)) == OP_OR
}

fn flatten(m: &mut AstManager, form: Expr, is_and: bool) -> Result<RefVector, SmtError> {
    let mut result = RefVector::new();
    result.push(m, form);
    if is_and {
        flatten_and_vector(m, &mut result)?;
    } else {
        flatten_or_vector(m, &mut result)?;
    }
    Ok(result)
}

// mark_occurs visits quantifier bodies and skips their patterns.
fn mark_occurs(m: &AstManager, goal: &Goal, var: Expr) -> Result<IntSet<Expr>, SmtError> {
    let mut occurs = IntSet::from_iter([var]);
    let mut visited = IntSet::from_iter([var]);
    let mut todo: Vec<_> = goal.forms.items.iter().map(|&form| (form, false)).collect();
    while let Some((expr, exiting)) = todo.pop() {
        if visited.contains(&expr) {
            continue;
        }
        let children = if m.kinds[expr as usize] == KIND_QUANTIFIER {
            std::slice::from_ref(&m.get_quantifier(expr)?.body)
        } else if m.is_app(expr) {
            m.get_arg_slice(expr)
        } else {
            &[]
        };
        if exiting {
            visited.insert(expr);
            if children.iter().any(|child| occurs.contains(child)) {
                occurs.insert(expr);
            }
        } else {
            todo.push((expr, true));
            todo.extend(children.iter().map(|&child| (child, false)));
        }
    }
    Ok(occurs)
}

struct Compatibility {
    eq: Expr,
    marked: IntSet<Expr>,
    compatible: IntSet<Expr>,
    all: bool,
}

impl Compatibility {
    fn check(&mut self, m: &mut AstManager, root: Expr) -> Result<bool, SmtError> {
        let mut todo = vec![root];
        let mut pinned = RefVector::new();
        let mut ok = true;
        while let Some(expr) = todo.pop() {
            if !m.is_not(expr) && !self.marked.contains(&expr) {
                self.all = false;
                continue;
            }
            if self.compatible.contains(&expr) {
                continue;
            }
            let is_and = negated_or(m, expr);
            if !is_and && m.get_op(expr) != OP_OR {
                ok = false;
                break;
            }
            let mut args = flatten(m, expr, is_and)?;
            self.compatible.insert(expr);
            if !is_and || !args.items.contains(&self.eq) {
                todo.extend(args.items.iter().rev());
            }
            pinned.items.append(&mut args.items);
        }
        pinned.reset(m)?;
        Ok(ok)
    }
}

struct Path<'a> {
    outer: Option<&'a Path<'a>>,
    args: &'a [Expr],
    index: usize,
    is_and: bool,
}

fn compatible(
    m: &mut AstManager,
    goal: &Goal,
    idx: usize,
    mut path: Option<&Path>,
    var: Expr,
    eq: Expr,
) -> Result<bool, SmtError> {
    let mut check = Compatibility {
        eq,
        marked: mark_occurs(m, goal, var)?,
        compatible: IntSet::default(),
        all: false,
    };
    for (i, &form) in goal.forms.items.iter().enumerate() {
        if idx != i && !check.check(m, form)? {
            return Ok(false);
        }
    }
    check.all = true;
    while let Some(parent) = path {
        for (i, &sibling) in parent.args.iter().enumerate() {
            if i == parent.index {
                continue;
            }
            if parent.is_and {
                if !check.all && check.marked.contains(&sibling) {
                    return Ok(false);
                }
            } else if !occurs(m, var, sibling)? {
                check.all = false;
            } else if !check.check(m, sibling)? {
                return Ok(false);
            }
        }
        path = parent.outer;
    }
    Ok(true)
}

struct HoistNnf<'a> {
    goal: &'a Goal,
    index: usize,
    marked: IntSet<Expr>,
    eqs: &'a mut Equations,
}

impl HoistNnf<'_> {
    fn visit(
        &mut self,
        m: &mut AstManager,
        form: Expr,
        path: Option<&Path>,
        depth: usize,
    ) -> Result<(), SmtError> {
        if depth > 3 || !self.marked.insert(form) {
            return Ok(());
        }
        m.limit.checkpoint()?;
        let is_and = negated_or(m, form);
        if !is_and && m.get_op(form) != OP_OR {
            return Ok(());
        }
        let mut args = flatten(m, form, is_and)?;
        for (i, &arg) in args.items.iter().enumerate() {
            if is_and && m.get_op(arg) == OP_EQ {
                for (v, d) in [(0, 1), (1, 0)] {
                    let var = m.get_arg(arg, v);
                    let def = m.get_arg(arg, d);
                    if available(m, &self.eqs.candidates, var)
                        && !occurs(m, var, def)?
                        && compatible(m, self.goal, self.index, path, var, arg)?
                    {
                        self.eqs.insert(m, arg, var, def);
                        break;
                    }
                }
            } else {
                let frame = Path {
                    outer: path,
                    args: &args.items,
                    index: i,
                    is_and,
                };
                self.visit(m, arg, Some(&frame), depth + 1)?;
            }
        }
        args.reset(m)
    }
}

pub(super) fn collect_hoist(
    m: &mut AstManager,
    goal: &Goal,
    eqs: &mut Equations,
) -> Result<(), SmtError> {
    let mut nnf = HoistNnf {
        goal,
        index: 0,
        marked: IntSet::default(),
        eqs,
    };
    for (idx, &form) in goal.forms.items.iter().enumerate() {
        m.limit.checkpoint()?;
        nnf.index = idx;
        nnf.visit(m, form, None, 0)?;
    }
    Ok(())
}
