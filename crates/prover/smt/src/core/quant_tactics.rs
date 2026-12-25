//! Ported from Z3 (src/tactic/smtlogics/quant_tactics.cpp and qflia_tactic.cpp,
//! src/tactic/core/simplify_tactic.cpp), MIT license.

use prove_decide::{IntMap, IntSet};

use crate::core::arith_rewriter::TACTIC_ARITH_OPTIONS;
use crate::core::ast::{
    AstManager, Expr, FAMILY_ARITH, KIND_APP, KIND_QUANTIFIER, KIND_VAR, OP_ABS, OP_ADD, OP_AND,
    OP_DISTINCT, OP_DIV, OP_EQ, OP_FALSE, OP_GE, OP_GT, OP_IDIV, OP_IMPLIES, OP_IS_INT, OP_ITE,
    OP_LE, OP_LT, OP_MOD, OP_MUL, OP_NOT, OP_NUM, OP_OR, OP_SUB, OP_TO_INT, OP_TO_REAL, OP_TRUE,
    OP_UMINUS, OP_UNINTERPRETED, OP_XOR, SORT_BOOL, SORT_REAL,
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
    let mut visited = IntSet::default();
    let mut disabled = IntSet::default();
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

fn is_nonzero_divisor(m: &mut AstManager, divisor: Expr) -> Result<bool, SmtError> {
    let mut rewriter = Rewriter::new(m, TACTIC_REWRITER_OPTIONS, false);
    let value = rewriter.rewrite(m, divisor)?;
    let total = m.is_numeral(value) && !m.get_rational_value(value).is_zero();
    m.dec_ref(value)?;
    rewriter.release(m)?;
    Ok(total)
}

fn is_horn_theory_expr(m: &mut AstManager, root: Expr) -> Result<bool, SmtError> {
    let mut stack = vec![root];
    let mut seen = IntSet::default();
    while let Some(expr) = stack.pop() {
        if !seen.insert(expr) {
            continue;
        }
        if m.kinds[expr as usize] == KIND_VAR
            || m.is_numeral(expr)
            || m.is_true(expr)
            || m.is_false(expr)
        {
            continue;
        }
        if !m.is_app(expr) {
            return Ok(false);
        }
        match m.get_op(expr) {
            OP_ADD | OP_SUB | OP_UMINUS | OP_MUL | OP_ABS | OP_TO_REAL | OP_TO_INT | OP_LE
            | OP_GE | OP_LT | OP_GT | OP_IS_INT | OP_EQ | OP_DISTINCT | OP_ITE | OP_AND | OP_OR
            | OP_XOR | OP_NOT | OP_IMPLIES => {
                m.push_args(expr, &mut stack);
            }
            OP_IDIV | OP_MOD | OP_DIV => {
                let args = m.get_arg_slice(expr);
                if args.len() != 2 {
                    return Ok(false);
                }
                let divisor = args[1];
                if !is_nonzero_divisor(m, divisor)? {
                    return Ok(false);
                }
                m.push_args(expr, &mut stack);
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn is_horn_predicate(m: &mut AstManager, expr: Expr) -> Result<bool, SmtError> {
    if !m.is_uninterpreted(expr) || !m.is_bool(expr) {
        return Ok(false);
    }
    let args = m.get_arg_slice(expr).to_vec();
    for arg in args {
        if !is_horn_theory_expr(m, arg)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_horn_theory_atom(m: &mut AstManager, expr: Expr) -> Result<bool, SmtError> {
    if !m.is_bool(expr) || !m.is_app(expr) {
        return Ok(false);
    }
    if !matches!(
        m.get_op(expr),
        OP_LE | OP_GE | OP_LT | OP_GT | OP_IS_INT | OP_EQ | OP_DISTINCT | OP_XOR
    ) {
        return Ok(false);
    }
    let args = m.get_arg_slice(expr).to_vec();
    for arg in args {
        if !is_horn_theory_expr(m, arg)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HornShape {
    Taut,
    NegOnly,
    OneHead(Expr),
    MultiHead,
    NonHorn,
}

impl HornShape {
    fn conj(self, other: Self) -> Self {
        match (self, other) {
            (Self::NonHorn, _) | (_, Self::NonHorn) => Self::NonHorn,
            (Self::Taut, x) | (x, Self::Taut) => x,
            (Self::NegOnly, x) | (x, Self::NegOnly) => x,
            (Self::OneHead(a), Self::OneHead(b)) if a == b => Self::OneHead(a),
            (Self::OneHead(_), Self::OneHead(_)) | (Self::MultiHead, _) | (_, Self::MultiHead) => {
                Self::MultiHead
            }
        }
    }

    fn disj(self, other: Self) -> Self {
        match (self, other) {
            (Self::Taut, _) | (_, Self::Taut) => Self::Taut,
            (Self::NonHorn, _) | (_, Self::NonHorn) => Self::NonHorn,
            (Self::NegOnly, x) | (x, Self::NegOnly) => x,
            (Self::OneHead(a), Self::OneHead(b)) if a == b => Self::OneHead(a),
            (Self::OneHead(_), Self::OneHead(_)) | (Self::MultiHead, _) | (_, Self::MultiHead) => {
                Self::NonHorn
            }
        }
    }

    fn lift_quantifier(self) -> Self {
        match self {
            Self::OneHead(_) => Self::MultiHead,
            other => other,
        }
    }
}

#[derive(Clone, Copy)]
struct HornNode {
    value: Option<bool>,
    pos: HornShape,
    neg: HornShape,
    is_atom: bool,
}

impl HornNode {
    fn shape(self, positive: bool) -> HornShape {
        if positive { self.pos } else { self.neg }
    }
}

fn horn_fragment_info(
    m: &mut AstManager,
    root: Expr,
) -> Result<Option<IntMap<Expr, HornNode>>, SmtError> {
    let mut info: IntMap<Expr, HornNode> = IntMap::default();
    let mut stack = vec![(root, false)];
    while let Some((expr, ready)) = stack.pop() {
        if info.contains_key(&expr) {
            continue;
        }
        if m.is_true(expr) {
            info.insert(
                expr,
                HornNode {
                    value: Some(true),
                    pos: HornShape::Taut,
                    neg: HornShape::NegOnly,
                    is_atom: true,
                },
            );
            continue;
        }
        if m.is_false(expr) {
            info.insert(
                expr,
                HornNode {
                    value: Some(false),
                    pos: HornShape::NegOnly,
                    neg: HornShape::Taut,
                    is_atom: true,
                },
            );
            continue;
        }
        if is_horn_predicate(m, expr)? {
            info.insert(
                expr,
                HornNode {
                    value: None,
                    pos: HornShape::OneHead(expr),
                    neg: HornShape::NegOnly,
                    is_atom: true,
                },
            );
            continue;
        }
        if (m.kinds[expr as usize] == KIND_VAR && m.is_bool(expr)) || is_horn_theory_atom(m, expr)?
        {
            info.insert(
                expr,
                HornNode {
                    value: None,
                    pos: HornShape::NegOnly,
                    neg: HornShape::NegOnly,
                    is_atom: true,
                },
            );
            continue;
        }
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            let quantifier = m.get_quantifier(expr)?;
            let body = quantifier.body;
            let is_forall = quantifier.is_forall;
            if !ready {
                stack.push((expr, true));
                if !info.contains_key(&body) {
                    stack.push((body, false));
                }
                continue;
            }
            let child = info[&body];
            let (pos, neg) = if is_forall {
                (child.pos.lift_quantifier(), HornShape::NonHorn)
            } else {
                (HornShape::NonHorn, child.neg.lift_quantifier())
            };
            info.insert(
                expr,
                HornNode {
                    value: None,
                    pos,
                    neg,
                    is_atom: false,
                },
            );
            continue;
        }
        if !m.is_app(expr) {
            return Ok(None);
        }
        let op = m.get_op(expr);
        let args = m.get_arg_slice(expr);
        let supported = (m.is_not(expr) && args.len() == 1)
            || matches!(op, OP_AND | OP_OR)
            || (op == OP_IMPLIES && args.len() == 2)
            || (op == OP_ITE && args.len() == 3);
        if !supported {
            return Ok(None);
        }
        if !ready {
            stack.push((expr, true));
            for &arg in args {
                if !info.contains_key(&arg) {
                    stack.push((arg, false));
                }
            }
            continue;
        }
        let value = if m.is_not(expr) {
            info[&args[0]].value.map(|b| !b)
        } else if op == OP_AND {
            if args.iter().any(|arg| info[arg].value == Some(false)) {
                Some(false)
            } else if args.iter().all(|arg| info[arg].value == Some(true)) {
                Some(true)
            } else {
                None
            }
        } else if op == OP_OR {
            if args.iter().any(|arg| info[arg].value == Some(true)) {
                Some(true)
            } else if args.iter().all(|arg| info[arg].value == Some(false)) {
                Some(false)
            } else {
                None
            }
        } else if op == OP_IMPLIES {
            match (info[&args[0]].value, info[&args[1]].value) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            }
        } else {
            match info[&args[0]].value {
                Some(true) => info[&args[1]].value,
                Some(false) => info[&args[2]].value,
                None if info[&args[1]].value == info[&args[2]].value => info[&args[1]].value,
                None => None,
            }
        };
        let (pos, neg) = match value {
            Some(true) => (HornShape::Taut, HornShape::NegOnly),
            Some(false) => (HornShape::NegOnly, HornShape::Taut),
            None if m.is_not(expr) => {
                let child = info[&args[0]];
                (child.neg, child.pos)
            }
            None if op == OP_AND => {
                let pos = args
                    .iter()
                    .fold(HornShape::Taut, |acc, arg| acc.conj(info[arg].pos));
                let neg = args
                    .iter()
                    .fold(HornShape::NegOnly, |acc, arg| acc.disj(info[arg].neg));
                (pos, neg)
            }
            None if op == OP_OR => {
                let pos = args
                    .iter()
                    .fold(HornShape::NegOnly, |acc, arg| acc.disj(info[arg].pos));
                let neg = args
                    .iter()
                    .fold(HornShape::Taut, |acc, arg| acc.conj(info[arg].neg));
                (pos, neg)
            }
            None if op == OP_IMPLIES => {
                let lhs = info[&args[0]];
                let rhs = info[&args[1]];
                (lhs.neg.disj(rhs.pos), lhs.pos.conj(rhs.neg))
            }
            None => {
                let cond = info[&args[0]];
                let then_node = info[&args[1]];
                let else_node = info[&args[2]];
                match cond.value {
                    Some(true) => (then_node.pos, then_node.neg),
                    Some(false) => (else_node.pos, else_node.neg),
                    None => (
                        cond.neg
                            .disj(then_node.pos)
                            .conj(cond.pos.disj(else_node.pos)),
                        cond.neg
                            .disj(then_node.neg)
                            .conj(cond.pos.disj(else_node.neg)),
                    ),
                }
            }
        };
        info.insert(
            expr,
            HornNode {
                value,
                pos,
                neg,
                is_atom: false,
            },
        );
    }
    Ok(Some(info))
}

fn is_horn_clause(
    m: &AstManager,
    info: &IntMap<Expr, HornNode>,
    initial: Vec<(Expr, bool)>,
) -> bool {
    const MAX_CLAUSES: usize = 64;
    let mut clauses = vec![(initial, IntSet::default(), IntSet::default())];
    let mut expanded = 1usize;
    while let Some((mut lits, mut seen, mut positives)) = clauses.pop() {
        let mut satisfied = false;
        while let Some((expr, pol)) = lits.pop() {
            let node = info[&expr];
            if let Some(value) = node.value {
                if value == pol {
                    satisfied = true;
                    break;
                }
                continue;
            }
            if node.shape(pol) == HornShape::Taut {
                satisfied = true;
                break;
            }
            if m.is_not(expr) {
                lits.push((m.get_arg(expr, 0), !pol));
                continue;
            }
            if seen.contains(&(expr, !pol)) {
                satisfied = true;
                break;
            }
            if !seen.insert((expr, pol)) {
                continue;
            }
            if node.is_atom {
                if let HornShape::OneHead(pred) = node.shape(pol) {
                    positives.insert(pred);
                }
                continue;
            }
            if !m.is_app(expr) {
                if node.shape(pol) == HornShape::NegOnly {
                    continue;
                }
                return false;
            }
            let op = m.get_op(expr);
            let args = m.get_arg_slice(expr);
            match (pol, op) {
                (true, OP_OR) | (false, OP_AND) => {
                    lits.extend(args.iter().map(|&arg| (arg, pol)));
                }
                (true, OP_IMPLIES) => {
                    lits.push((args[0], false));
                    lits.push((args[1], true));
                }
                (true, OP_AND) | (false, OP_OR) => {
                    let mut symbolic = args.iter().copied().filter(|arg| info[arg].value.is_none());
                    let Some(first) = symbolic.next() else {
                        continue;
                    };
                    let rest: Vec<Expr> = symbolic.collect();
                    if expanded + rest.len() > MAX_CLAUSES {
                        if node.shape(pol) == HornShape::NegOnly {
                            continue;
                        }
                        return false;
                    }
                    expanded += rest.len();
                    for arg in rest {
                        let mut branch = lits.clone();
                        branch.push((arg, pol));
                        clauses.push((branch, seen.clone(), positives.clone()));
                    }
                    lits.push((first, pol));
                }
                (false, OP_IMPLIES) => {
                    if info[&args[0]].value == Some(true) {
                        lits.push((args[1], false));
                    } else if info[&args[1]].value == Some(false) {
                        lits.push((args[0], true));
                    } else {
                        if expanded + 1 > MAX_CLAUSES {
                            if node.shape(pol) == HornShape::NegOnly {
                                continue;
                            }
                            return false;
                        }
                        expanded += 1;
                        let mut branch = lits.clone();
                        branch.push((args[1], false));
                        clauses.push((branch, seen.clone(), positives.clone()));
                        lits.push((args[0], true));
                    }
                }
                (_, OP_ITE) => match info[&args[0]].value {
                    Some(true) => lits.push((args[1], pol)),
                    Some(false) => lits.push((args[2], pol)),
                    None => {
                        if expanded + 1 > MAX_CLAUSES {
                            if node.shape(pol) == HornShape::NegOnly {
                                continue;
                            }
                            return false;
                        }
                        expanded += 1;
                        let mut branch = lits.clone();
                        branch.push((args[0], true));
                        branch.push((args[2], pol));
                        clauses.push((branch, seen.clone(), positives.clone()));
                        lits.push((args[0], false));
                        lits.push((args[1], pol));
                    }
                },
                _ => return false,
            }
        }
        if !satisfied && positives.len() > 1 {
            return false;
        }
    }
    true
}

fn is_horn_formula(m: &mut AstManager, root: Expr, positive: bool) -> Result<bool, SmtError> {
    let Some(info) = horn_fragment_info(m, root)? else {
        return Ok(false);
    };
    if info[&root].shape(positive) != HornShape::NonHorn {
        return Ok(true);
    }
    let mut stack = vec![(root, positive)];
    while let Some((expr, pol)) = stack.pop() {
        if info[&expr].shape(pol) != HornShape::NonHorn {
            continue;
        }
        if m.is_not(expr) {
            stack.push((m.get_arg(expr, 0), !pol));
            continue;
        }
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            let quantifier = m.get_quantifier(expr)?;
            if quantifier.is_forall != pol {
                return Ok(false);
            }
            stack.push((quantifier.body, pol));
            continue;
        }
        let op = m.get_op(expr);
        let args = m.get_arg_slice(expr);
        match (pol, op) {
            (true, OP_AND) | (false, OP_OR) => {
                stack.extend(args.iter().map(|&arg| (arg, pol)));
            }
            (false, OP_IMPLIES) => {
                stack.push((args[0], true));
                stack.push((args[1], false));
            }
            (_, OP_ITE) => match info[&args[0]].value {
                Some(true) => stack.push((args[1], pol)),
                Some(false) => stack.push((args[2], pol)),
                None => {
                    if !is_horn_clause(m, &info, vec![(args[0], false), (args[1], pol)])
                        || !is_horn_clause(m, &info, vec![(args[0], true), (args[2], pol)])
                    {
                        return Ok(false);
                    }
                }
            },
            (true, OP_OR) | (false, OP_AND) | (true, OP_IMPLIES) => {
                if !is_horn_clause(m, &info, vec![(expr, pol)]) {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// horn_tactic::get_formula_kind flattens disjunctions before choosing a rule head.
fn horn_rule(m: &mut AstManager, root: Expr, positive: bool) -> Result<bool, SmtError> {
    let mut todo = vec![(root, positive)];
    let mut body = Vec::new();
    let mut heads = 0;
    let mut visits = IntMap::default();
    while let Some((expr, positive)) = todo.pop() {
        let count = visits.entry((expr, positive)).or_insert(0u8);
        if *count == 2 {
            continue;
        }
        *count += 1;
        let args = m.get_arg_slice(expr);
        match (positive, m.get_op(expr)) {
            (true, OP_OR) | (false, OP_AND) => {
                todo.extend(args.iter().map(|arg| (*arg, positive)));
            }
            (true, OP_IMPLIES) => todo.extend([(args[0], false), (args[1], true)]),
            (_, OP_NOT) => todo.push((args[0], !positive)),
            (true, OP_TRUE) | (false, OP_FALSE) => return Ok(true),
            (false, OP_TRUE) | (true, OP_FALSE) => {}
            (true, OP_UNINTERPRETED) if m.is_bool(expr) => heads += 1,
            _ => body.push((expr, !positive)),
        }
    }
    if heads > 1 {
        return Ok(false);
    }
    let mut seen = IntSet::default();
    while let Some((expr, positive)) = body.pop() {
        if !seen.insert((expr, positive)) {
            continue;
        }
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            let q = m.get_quantifier(expr)?;
            if q.is_forall == positive || m.is_ground(q.body) {
                body.push((q.body, positive));
                continue;
            }
            if !positive && m.is_uninterpreted(q.body) {
                return Ok(false);
            }
        }
        let args = m.get_arg_slice(expr);
        match m.get_op(expr) {
            OP_NOT => body.push((args[0], !positive)),
            OP_AND | OP_OR => body.extend(args.iter().map(|arg| (*arg, positive))),
            OP_IMPLIES => body.extend([(args[0], !positive), (args[1], positive)]),
            OP_ITE => {
                let [c, t, e] = [args[0], args[1], args[2]];
                if is_horn_theory_expr(m, expr)? {
                    continue;
                }
                if m.is_true(c) || m.is_false(c) {
                    body.push((if m.is_true(c) { t } else { e }, positive));
                } else if heads == 0
                    && (m.is_uninterpreted_const(c)
                        || !positive && m.is_uninterpreted(t) && m.is_uninterpreted(e))
                {
                    return Ok(false);
                } else {
                    return Err(SmtError::Unsupported("a conditional Horn rule body".into()));
                }
            }
            OP_UNINTERPRETED if !positive => {
                return Err(SmtError::Unsupported(
                    "a negated predicate in a Horn rule body".into(),
                ));
            }
            _ => {}
        }
    }
    Ok(true)
}

// horn_tactic registers predicates in rules. A free constant inside a theory atom
// survives as an uninterpreted symbol in the fixedpoint query.
pub(super) fn apply_horn_tactic(
    m: &mut AstManager,
    assertions: &[Expr],
) -> Result<Option<Goal>, SmtError> {
    let goal = initial_goal(m, assertions)?;
    if goal.is_decided() {
        return Ok(Some(goal));
    }
    let mut unsupported = false;
    for &form in &goal.forms.items {
        let mut atom = form;
        let mut positive = true;
        loop {
            if m.is_not(atom) {
                positive = !positive;
                atom = m.get_arg(atom, 0);
            } else if m.kinds[atom as usize] == KIND_QUANTIFIER {
                let quantifier = m.get_quantifier(atom)?;
                if quantifier.is_forall != positive {
                    return Ok(None);
                }
                atom = quantifier.body;
            } else {
                break;
            }
        }
        if !horn_rule(m, atom, positive)? {
            return Ok(None);
        }
        if is_horn_formula(m, atom, positive)? {
            continue;
        }
        let mut todo = vec![atom];
        let mut seen = IntSet::default();
        let mut unregistered = false;
        let mut can_discard = false;
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            if m.kinds[expr as usize] == KIND_QUANTIFIER {
                unsupported = true;
                can_discard = true;
            } else if !m.is_app(expr) {
                unsupported = true;
            } else {
                if m.is_uninterpreted(expr) && !(expr == atom && m.is_bool(atom)) {
                    if !m.is_bool(expr) || matches!(m.get_op(atom), OP_EQ | OP_DISTINCT) {
                        unregistered = true;
                    } else {
                        unsupported = true;
                    }
                }
                let args = m.get_arg_slice(expr);
                if m.is_uninterpreted(expr) && args.iter().any(|&arg| m.is_uninterpreted_const(arg))
                {
                    unregistered = true;
                }
                if matches!(m.get_op(expr), OP_AND | OP_OR | OP_IMPLIES | OP_ITE) {
                    can_discard |= args.iter().any(|arg| m.is_true(*arg) || m.is_false(*arg));
                }
                if matches!(m.get_op(expr), OP_IDIV | OP_MOD | OP_DIV) {
                    let divisor = args[1];
                    unsupported |= !is_nonzero_divisor(m, divisor)?;
                }
                m.push_args(expr, &mut todo);
            }
        }
        if unregistered && !can_discard {
            return Ok(None);
        }
        unsupported |= unregistered;
    }
    if unsupported {
        return Err(SmtError::Unsupported(
            "a rule outside the supported Horn fragment".into(),
        ));
    }
    Ok(Some(apply_ufnia_tactic(m, assertions)?))
}

// bounded_int2bv_solver converts integer constants with a nonempty, closed interval.
fn finite_domain_bounds(m: &AstManager, assertions: &[Expr]) -> Option<bool> {
    use crate::util::ordered_map::OrderedMap;
    use prove_num::Int;

    let mut bounds = OrderedMap::<Expr, (Option<Int>, Option<Int>)>::new();
    let mut todo = assertions.to_vec();
    let mut seen = IntSet::default();
    while let Some(mut expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        if m.get_op(expr) == OP_AND {
            todo.extend(m.get_arg_slice(expr));
            continue;
        }
        let mut negated = false;
        while m.is_not(expr) {
            negated = !negated;
            expr = m.get_arg(expr, 0);
        }
        let op = m.get_op(expr);
        if !matches!(op, OP_EQ | OP_LE | OP_LT | OP_GE | OP_GT) || negated && op == OP_EQ {
            return None;
        }
        let [mut variable, mut numeral] = *m.get_arg_slice(expr) else {
            return None;
        };
        let swapped = !m.is_uninterpreted_const(variable);
        if swapped {
            std::mem::swap(&mut variable, &mut numeral);
        }
        if !m.is_uninterpreted_const(variable) || !m.is_int(variable) {
            return None;
        }
        let mut negative = false;
        while m.get_op(numeral) == OP_UMINUS {
            negative = !negative;
            numeral = m.get_arg(numeral, 0);
        }
        let n = m.get_numeral(numeral)?;
        let value = if negative { -n } else { n.clone() };
        let (lower, upper) = bounds.get_or_insert_with(variable, Default::default);
        let is_lower = matches!(op, OP_GE | OP_GT) ^ swapped ^ negated;
        let strict = matches!(op, OP_LT | OP_GT) ^ negated;
        if op == OP_EQ || is_lower {
            let value = if strict {
                &value + &Int::one()
            } else {
                value.clone()
            };
            if lower.as_ref().is_none_or(|bound| value > *bound) {
                *lower = Some(value);
            }
        }
        if op == OP_EQ || !is_lower {
            let value = if strict { &value - &Int::one() } else { value };
            if upper.as_ref().is_none_or(|bound| value < *bound) {
                *upper = Some(value);
            }
        }
    }
    Some(
        bounds
            .iter()
            .all(|(_, bounds)| matches!(bounds, (Some(lo), Some(hi)) if lo <= hi)),
    )
}

// inc_sat_solver simplifies and propagates before sending a finite-domain goal to SAT.
pub(super) fn apply_qffd_tactic(
    m: &mut AstManager,
    assertions: &[Expr],
    scoped: bool,
) -> Result<Option<Goal>, SmtError> {
    let mut goal = initial_goal(m, assertions)?;
    simplify(m, &mut goal, TACTIC_REWRITER_OPTIONS)?;
    if !goal.is_decided() {
        propagate_values(m, &mut goal)?;
    }
    if !goal.is_decided() {
        simplify(
            m,
            &mut goal,
            RewriterOptions {
                is_eliminating_and: true,
                is_pulling_cheap_ite: true,
                is_local_ctx: true,
                ..TACTIC_REWRITER_OPTIONS
            },
        )?;
    }
    if !goal.is_decided() {
        let mut todo = goal.forms.items.clone();
        let mut seen = IntSet::default();
        let mut interpreted = false;
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            if !scoped
                && m.get_family(expr) == FAMILY_ARITH
                && let Some(bounded) = finite_domain_bounds(m, assertions)
            {
                return Ok(bounded.then_some(goal));
            }
            if !m.is_app(expr) || m.get_family(expr) == FAMILY_ARITH {
                return Err(SmtError::Unsupported(
                    "a finite-domain arithmetic or quantified goal".into(),
                ));
            }
            interpreted |= !m.is_bool(expr) || m.is_uninterpreted(expr) && m.get_num_args(expr) > 0;
            m.push_args(expr, &mut todo);
        }
        if interpreted {
            return Ok(None);
        }
    }
    Ok(Some(goal))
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
    let mut seen = IntSet::default();
    let mut todo = goal.forms.items.clone();
    let mut has_patterns = false;
    let mut num_exprs = 0;
    while let Some(expr) = todo.pop() {
        if !seen.insert(expr) {
            continue;
        }
        match m.kinds[expr as usize] {
            KIND_QUANTIFIER => {
                num_exprs += 1;
                let quantifier = m.get_quantifier(expr)?;
                has_patterns |= !quantifier.annotations().is_empty();
                todo.push(quantifier.body);
                todo.extend_from_slice(quantifier.annotations());
            }
            KIND_APP => {
                // expr_counter_proc counts the binary applications in a flattened associative term.
                if matches!(m.get_op(expr), OP_AND | OP_OR | OP_XOR | OP_ADD | OP_MUL) {
                    num_exprs += m.get_num_args(expr).saturating_sub(1);
                } else {
                    num_exprs += 1;
                }
                m.push_args(expr, &mut todo);
            }
            _ => num_exprs += 1,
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

// default_tactic.cpp probes the simplified goal. On the encoder's sorts, a user sort
// excludes all specialists. Otherwise QF_AUFLIA, QF_NIA and LIRA cover all the arithmetic
// branches that can match. The pure Boolean case is complete in the kernel too.
fn needs_default_preamble(m: &AstManager, goal: &Goal) -> Result<bool, SmtError> {
    let mut todo = goal.forms.items.clone();
    let mut seen = IntSet::default();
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
            return Ok(true);
        }
        if sort == SORT_REAL {
            return Ok(false);
        }
        ground_bools &= sort == SORT_BOOL;
        if m.kinds[expr as usize] == KIND_QUANTIFIER {
            ground_bools = false;
            qfauflia = false;
            qfnia = false;
            let quantifier = m.get_quantifier(expr)?;
            lira &= quantifier.annotations().is_empty();
            todo.push(quantifier.body);
            todo.extend_from_slice(quantifier.annotations());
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
    Ok(!(ground_bools || qfauflia || (qfnia && nonlinear) || lira))
}

/// Z3 4.8.9's default_tactic.cpp and qflia_tactic.cpp, up to the SMT kernel.
pub fn apply_default_tactic(m: &mut AstManager, assertions: &[Expr]) -> Result<Goal, SmtError> {
    let mut goal = initial_goal(m, assertions)?;
    simplify(m, &mut goal, TACTIC_REWRITER_OPTIONS)?;
    if goal.is_decided() || !needs_default_preamble(m, &goal)? {
        return Ok(goal);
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
    fn unary_associative_terms_add_no_binary_applications_to_the_probe() {
        let mut m = AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)));
        let term = m.mk_app(OP_OR, &[m.true_expr], SORT_BOOL).unwrap();
        let mut goal = Goal::new();
        goal.forms.push(&mut m, term);
        assert_eq!(quantifier_probes(&m, &goal).unwrap().num_exprs, 1);
    }

    #[test]
    fn auflia_probes_the_preprocessed_goal() {
        let cup = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../tests/fixtures/smt/logics/uf-cup.smt"
        ));
        let clean = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../tests/fixtures/smt/clean_proof-39.smt"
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
