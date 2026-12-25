//! Ported from Z3 (src/ast/rewriter/th_rewriter.cpp, bool_rewriter.cpp, arith_rewriter.cpp), MIT
//! license.

mod local_ctx;

use std::collections::{HashMap, HashSet};

use crate::core::arith_rewriter::{ArithRewriter, KERNEL_ARITH_OPTIONS, TACTIC_ARITH_OPTIONS};
use crate::core::ast::{
    AstManager, Decl, Expr, FAMILY_ARITH, FAMILY_BASIC, KIND_APP, KIND_QUANTIFIER, KIND_VAR,
    OP_ABS, OP_ADD, OP_AND, OP_DISTINCT, OP_DIV, OP_EQ, OP_GE, OP_GT, OP_IDIV, OP_IMPLIES,
    OP_IS_INT, OP_ITE, OP_LE, OP_LT, OP_MOD, OP_MUL, OP_NOT, OP_OR, OP_REM, OP_SUB, OP_TO_INT,
    OP_TO_REAL, OP_UMINUS, OP_UNINTERPRETED, OP_XOR, QuantifierData, SORT_BOOL, Sort,
    is_arith_sort,
};
use crate::core::ast_lt::is_ast_less;
use crate::core::der::Der;
use crate::core::poly_rewriter::{ArithRewriterOptions, get_reduced_expr};
use crate::core::rewriter_tpl::{
    LastResult, Reduced, Rewrite, RewriterConfig, RewriterEngine, UNBOUNDED_DEPTH,
    get_rewrite_depth,
};
use crate::core::var_subst::UnusedVarsEliminator;
use crate::util::error::SmtError;
use crate::util::ordered_map::OrderedMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RewriterOptions {
    /// Replaces (and a b) with (not (or (not a) (not b))), as Z3's asserted_formulas does after
    /// NNF.
    pub is_eliminating_and: bool,
    pub arith: ArithRewriterOptions,
    /// rewrite_patterns: the patterns of a quantifier are rewritten like its body. The kernel's
    /// rewriters set it, and the tactics' leave it off.
    pub is_rewriting_patterns: bool,
    /// pull_cheap_ite: a binary predicate or a function of an ite with values distributes over
    /// the ite. Optional in the TypeScript, where absent is false.
    pub is_pulling_cheap_ite: bool,
    pub is_local_ctx: bool,
}

pub const KERNEL_REWRITER_OPTIONS: RewriterOptions = RewriterOptions {
    is_eliminating_and: false,
    arith: KERNEL_ARITH_OPTIONS,
    is_rewriting_patterns: true,
    is_pulling_cheap_ite: false,
    is_local_ctx: false,
};

pub const TACTIC_REWRITER_OPTIONS: RewriterOptions = RewriterOptions {
    is_eliminating_and: false,
    arith: TACTIC_ARITH_OPTIONS,
    is_rewriting_patterns: false,
    is_pulling_cheap_ite: false,
    is_local_ctx: false,
};

struct ReduceFrame {
    expr: Expr,
    depth: u32,
    child_index: usize,
    spos: usize,
}

enum BoolStep {
    Not(Expr),
    Equal(Expr, Expr),
    Reduced(Reduced),
}

enum BoolFrame {
    NegatedEqual(Expr),
    PlainEqual(Expr, Expr),
    Branch {
        op: Decl,
        condition: Expr,
        negate: bool,
    },
    ValueIte {
        condition: Expr,
        other: Expr,
        value: Expr,
        then_branch: bool,
    },
}

#[derive(Clone, Debug)]
pub struct ThRewriterCfg {
    pub options: RewriterOptions,
    is_nested_der: bool,
    local_ctx_cost: usize,
    arith: ArithRewriter,
    substitution: OrderedMap<Expr, Expr>,
    unused_vars_eliminator: UnusedVarsEliminator,
    der: Der,
}

impl RewriterConfig for ThRewriterCfg {
    const IS_SUBSTITUTING: bool = true;

    fn is_flat_assoc(&self, m: &AstManager, decl: Decl) -> bool {
        let op = m.func_decls[decl as usize].op;
        op == OP_AND || op == OP_OR || op == OP_ADD
    }

    fn is_rewriting_patterns(&self) -> bool {
        self.options.is_rewriting_patterns
    }

    fn get_subst(&mut self, _m: &mut AstManager, expr: Expr) -> Result<Option<Expr>, SmtError> {
        Ok(self.get_subst_of(expr))
    }

    fn reduce_app(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Reduced, SmtError> {
        if m.func_decls[decl as usize].op == OP_UNINTERPRETED
            && (args.len() != 2 || !self.options.is_pulling_cheap_ite)
        {
            return Ok(Reduced::Failed);
        }
        let outer = m.begin_temporaries();
        let result = self.reduce_app_top(m, last_result, decl, args, sort)?;
        if let Some(expr) = get_reduced_expr(result) {
            m.inc_ref(expr);
        }
        m.end_temporaries(outer)?;
        Ok(result)
    }

    fn reduce_quantifier(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        body: Expr,
        patterns: &[Expr],
    ) -> Result<Expr, SmtError> {
        m.with_temporaries(|m| self.reduce_quantifier_core(m, expr, body, patterns))
    }

    fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.unused_vars_eliminator.release(m)?;
        self.der.release(m)
    }
}

impl ThRewriterCfg {
    pub fn new(m: &AstManager, options: RewriterOptions, is_nested_der: bool) -> ThRewriterCfg {
        ThRewriterCfg {
            options,
            is_nested_der,
            local_ctx_cost: 0,
            arith: ArithRewriter::new(options.arith),
            substitution: OrderedMap::new(),
            unused_vars_eliminator: UnusedVarsEliminator::new(m),
            der: Der::new(m),
        }
    }

    pub fn get_subst_of(&self, expr: Expr) -> Option<Expr> {
        if self.substitution.is_empty() {
            None
        } else {
            self.substitution.get(&expr).copied()
        }
    }

    fn reduce_to(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        expr: Expr,
        depth: u32,
    ) -> Result<Expr, SmtError> {
        let mut frames: Vec<ReduceFrame> = Vec::new();
        let mut results: Vec<Expr> = Vec::new();
        let visit = |m: &AstManager,
                     frames: &mut Vec<ReduceFrame>,
                     results: &mut Vec<Expr>,
                     term: Expr,
                     term_depth: u32| {
            if term_depth == 0 || m.kinds[term as usize] != KIND_APP || m.get_num_args(term) == 0 {
                results.push(term);
            } else {
                frames.push(ReduceFrame {
                    expr: term,
                    depth: if term_depth == UNBOUNDED_DEPTH {
                        term_depth
                    } else {
                        term_depth - 1
                    },
                    child_index: 0,
                    spos: results.len(),
                });
            }
        };
        visit(m, &mut frames, &mut results, expr, depth);
        while let Some(frame) = frames.last_mut() {
            if frame.child_index < m.get_num_args(frame.expr) {
                let arg = m.get_arg(frame.expr, frame.child_index);
                frame.child_index += 1;
                let frame_depth = frame.depth;
                visit(m, &mut frames, &mut results, arg, frame_depth);
                continue;
            }
            let (frame_expr, spos) = (frame.expr, frame.spos);
            frames.pop();
            let decl = m.decls[frame_expr as usize];
            let new_args = results.split_off(spos);
            let sort = m.sorts[frame_expr as usize];
            match self.reduce_app_top(m, last_result, decl, &new_args, sort)? {
                Reduced::Failed => results.push(m.mk_app(decl, &new_args, sort)?),
                Reduced::Done(reduced) => results.push(reduced),
                Reduced::Rewrite(rewrite) => visit(
                    m,
                    &mut frames,
                    &mut results,
                    rewrite.expr,
                    get_rewrite_depth(&rewrite),
                ),
            }
        }
        results
            .first()
            .copied()
            .ok_or_else(|| SmtError::Invariant("reduce_to has no result".into()))
    }

    /// updt_params with elim_and, which asserted_formulas turns on after NNF. The caller resets the
    /// rewriter.
    pub fn set_eliminating_and(&mut self, is_eliminating_and: bool) {
        self.options = RewriterOptions {
            is_eliminating_and,
            ..self.options
        };
    }

    fn reduce_quantifier_core(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        body: Expr,
        new_patterns: &[Expr],
    ) -> Result<Expr, SmtError> {
        let data = m.get_quantifier(expr)?;
        let is_negated = m.is_not(body);
        let junction = if is_negated { m.get_arg(body, 0) } else { body };
        let junction_op = if data.is_forall != is_negated {
            OP_AND
        } else {
            OP_OR
        };
        if m.get_op(junction) == junction_op
            && m.some_arg(junction, |arg, _| {
                let atom = if m.is_not(arg) {
                    m.get_arg(arg, 0)
                } else {
                    arg
                };
                m.kinds[atom as usize] == KIND_VAR
                    && (m.values[atom as usize] as usize) < data.sorts.len()
            })
        {
            return Ok(if data.is_forall {
                m.false_expr
            } else {
                m.true_expr
            });
        }
        let data = data.clone();
        let nested = if m.kinds[body as usize] == KIND_QUANTIFIER {
            let nested = m.get_quantifier(body)?;
            let is_merged = nested.is_forall == data.is_forall
                && data.annotations().is_empty()
                && nested.annotations().is_empty();
            is_merged.then(|| nested.clone())
        } else {
            None
        };
        let mut patterns: Vec<Expr> = Vec::new();
        for pattern in new_patterns {
            if !patterns.contains(pattern) {
                patterns.push(*pattern);
            }
        }
        let merged = match nested {
            Some(nested) => {
                let mut sorts = data.sorts.clone();
                sorts.extend_from_slice(&nested.sorts);
                let mut names = data.names.clone();
                names.extend_from_slice(&nested.names);
                m.mk_quantifier(QuantifierData {
                    sorts,
                    names,
                    body: nested.body,
                    patterns: Vec::new(),
                    weight: data.weight.min(nested.weight),
                    ..data
                })?
            }
            None => {
                let mut data = data.with_annotations(self.substitute_patterns(m, &patterns)?);
                data.body = body;
                m.mk_quantifier(data)?
            }
        };
        let reduced = self.unused_vars_eliminator.apply(m, merged)?;
        m.release_later(reduced)?;
        if m.kinds[reduced as usize] != KIND_QUANTIFIER
            || !m.get_quantifier(reduced)?.annotations().is_empty()
        {
            return Ok(reduced);
        }
        let eliminated = self.der.apply(m, reduced)?;
        if eliminated == reduced || self.is_nested_der {
            return Ok(eliminated);
        }
        let mut nested_rewriter = Rewriter::new(m, self.options, true);
        let rewritten = nested_rewriter.rewrite(m, eliminated)?;
        nested_rewriter.release(m)?;
        m.release_later(rewritten)?;
        Ok(rewritten)
    }

    fn substitute_patterns(
        &self,
        m: &mut AstManager,
        patterns: &[Expr],
    ) -> Result<Vec<Expr>, SmtError> {
        if self.substitution.is_empty() {
            return Ok(patterns.to_vec());
        }
        let mut cache: HashMap<Expr, Expr> = HashMap::new();
        let mut result = Vec::new();
        for pattern in patterns {
            if m.get_op(*pattern) != crate::core::ast::OP_PATTERN {
                result.push(self.replace_in_pattern(m, &mut cache, *pattern)?);
                continue;
            }
            let mut terms = Vec::new();
            for index in 0..m.get_num_args(*pattern) {
                let arg = m.get_arg(*pattern, index);
                terms.push(self.replace_in_pattern(m, &mut cache, arg)?);
            }
            result.push(m.mk_pattern(&terms)?);
        }
        Ok(result)
    }

    fn replace_in_pattern(
        &self,
        m: &mut AstManager,
        cache: &mut HashMap<Expr, Expr>,
        expr: Expr,
    ) -> Result<Expr, SmtError> {
        let mut todo = vec![(expr, 0)];
        while let Some((term, index)) = todo.last_mut() {
            if let Some(replacement) = self.substitution.get(term) {
                cache.insert(*term, *replacement);
            } else if !cache.contains_key(term) {
                if m.kinds[*term as usize] != KIND_APP || m.get_num_args(*term) == 0 {
                    cache.insert(*term, *term);
                } else if *index < m.get_num_args(*term) {
                    let arg = m.get_arg(*term, *index);
                    *index += 1;
                    todo.push((arg, 0));
                    continue;
                } else {
                    let args = m.map_args(*term, |arg, _| cache[&arg]);
                    let result =
                        m.mk_app(m.decls[*term as usize], &args, m.sorts[*term as usize])?;
                    cache.insert(*term, result);
                }
            }
            todo.pop();
        }
        Ok(cache[&expr])
    }

    /// th_rewriter::mk_app: one reduction, without rewriting what it returns.
    pub fn mk_app(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Expr, SmtError> {
        match self.reduce_app_top(m, last_result, decl, args, sort)? {
            Reduced::Failed => m.mk_app(decl, args, sort),
            Reduced::Done(reduced) => Ok(reduced),
            Reduced::Rewrite(rewrite) => Ok(rewrite.expr),
        }
    }

    /// th_rewriter's mk_app, with the result of a Rewrite rewritten again.
    pub fn mk_app_core(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Expr, SmtError> {
        match self.reduce_app_top(m, last_result, decl, args, sort)? {
            Reduced::Failed => m.mk_app(decl, args, sort),
            Reduced::Done(reduced) => Ok(reduced),
            Reduced::Rewrite(rewrite) => {
                self.reduce_to(m, last_result, rewrite.expr, get_rewrite_depth(&rewrite))
            }
        }
    }

    fn reduce_app_top(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Reduced, SmtError> {
        let reduced = self.reduce_app_core(m, last_result, decl, args)?;
        if matches!(reduced, Reduced::Rewrite(_)) || !self.options.is_pulling_cheap_ite {
            return Ok(reduced);
        }
        let Reduced::Done(result) = reduced else {
            let pulled = if args.len() == 2 {
                self.pull_ite(m, decl, args[0], args[1], sort)?
            } else {
                None
            };
            return Ok(pulled.map_or(Reduced::Failed, Reduced::Rewrite));
        };
        if m.kinds[result as usize] == KIND_APP && m.get_num_args(result) == 2 {
            let pulled = self.pull_ite(
                m,
                m.decls[result as usize],
                m.get_arg(result, 0),
                m.get_arg(result, 1),
                m.sorts[result as usize],
            )?;
            return Ok(pulled.map_or(Reduced::Done(result), Reduced::Rewrite));
        }
        Ok(reduced)
    }

    fn pull_ite(
        &mut self,
        m: &mut AstManager,
        decl: Decl,
        first: Expr,
        second: Expr,
        sort: Sort,
    ) -> Result<Option<Rewrite>, SmtError> {
        if sort == SORT_BOOL && m.sorts[first as usize] != SORT_BOOL {
            if self.is_ite(m, first) {
                if m.is_unique_value(second) && m.get_ref_count(first) == 1 {
                    return Ok(Some(
                        self.pull_ite_core(m, decl, first, second, sort, false)?,
                    ));
                }
                if self.is_ite(m, second) && m.get_arg(first, 0) == m.get_arg(second, 0) {
                    let mut branches = Vec::new();
                    for index in [1, 2] {
                        let args = [m.get_arg(first, index), m.get_arg(second, index)];
                        branches.push(m.mk_app(decl, &args, sort)?);
                    }
                    let expr = m.mk_app(
                        OP_ITE,
                        &[m.get_arg(first, 0), branches[0], branches[1]],
                        SORT_BOOL,
                    )?;
                    return Ok(Some(Rewrite { expr, depth: 2 }));
                }
            }
            if self.is_ite(m, second) && m.is_unique_value(first) && m.get_ref_count(second) == 1 {
                return Ok(Some(
                    self.pull_ite_core(m, decl, second, first, sort, true)?,
                ));
            }
        }
        let family = m.func_decls[decl as usize].family;
        if family != FAMILY_BASIC && family != FAMILY_ARITH {
            return Ok(None);
        }
        if m.is_unique_value(first) && self.is_ite_value_tree(m, second) {
            return Ok(Some(
                self.pull_ite_core(m, decl, second, first, sort, true)?,
            ));
        }
        if m.is_unique_value(second) && self.is_ite_value_tree(m, first) {
            return Ok(Some(
                self.pull_ite_core(m, decl, first, second, sort, false)?,
            ));
        }
        Ok(None)
    }

    fn pull_ite_core(
        &mut self,
        m: &mut AstManager,
        decl: Decl,
        ite: Expr,
        value: Expr,
        sort: Sort,
        is_swapped: bool,
    ) -> Result<Rewrite, SmtError> {
        let mut branches = Vec::new();
        for branch in [m.get_arg(ite, 1), m.get_arg(ite, 2)] {
            branches.push(if m.func_decls[decl as usize].op == OP_EQ {
                if branch == value {
                    m.true_expr
                } else if self.are_distinct(m, branch, value) {
                    m.false_expr
                } else {
                    m.mk_eq(branch, value)?
                }
            } else {
                let args = if is_swapped {
                    [value, branch]
                } else {
                    [branch, value]
                };
                m.mk_app(decl, &args, sort)?
            });
        }
        let expr = m.mk_app(OP_ITE, &[m.get_arg(ite, 0), branches[0], branches[1]], sort)?;
        Ok(Rewrite { expr, depth: 2 })
    }

    fn is_ite_value_tree(&self, m: &AstManager, expr: Expr) -> bool {
        if !self.is_ite(m, expr) || m.get_ref_count(expr) != 1 {
            return false;
        }
        let mut todo = vec![expr];
        while let Some(ite) = todo.pop() {
            for branch in [m.get_arg(ite, 1), m.get_arg(ite, 2)] {
                if self.is_ite(m, branch) && m.get_ref_count(branch) == 1 {
                    todo.push(branch);
                } else if !m.is_unique_value(branch) {
                    return false;
                }
            }
        }
        true
    }

    pub fn reduce_app_core(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
    ) -> Result<Reduced, SmtError> {
        let op = m.func_decls[decl as usize].op;
        match op {
            OP_AND => self.mk_and_core(m, last_result, args),
            OP_OR => Ok(Reduced::Done(self.mk_or(m, args)?)),
            OP_NOT => Ok(Reduced::Done(self.mk_not(m, last_result, args[0])?)),
            OP_IMPLIES => {
                let negation = self.mk_not(m, last_result, args[0])?;
                Ok(Reduced::Done(self.mk_or(m, &[negation, args[1]])?))
            }
            OP_XOR => {
                let negation = self.mk_not(m, last_result, args[0])?;
                Ok(Reduced::Done(self.mk_eq(
                    m,
                    last_result,
                    negation,
                    args[1],
                )?))
            }
            OP_EQ => {
                if is_arith_sort(m.sorts[args[0] as usize]) {
                    let reduced = self.arith.mk_eq(m, args[0], args[1])?;
                    if reduced != Reduced::Failed {
                        return Ok(reduced);
                    }
                }
                self.reduce_bool(m, last_result, BoolStep::Equal(args[0], args[1]))
            }
            OP_DISTINCT => self.mk_distinct(m, last_result, args),
            OP_ITE => self.mk_ite(m, last_result, args[0], args[1], args[2]),
            OP_LE => self.arith.mk_le(m, args[0], args[1]),
            OP_GE => self.arith.mk_ge(m, args[0], args[1]),
            OP_LT => self.arith.mk_lt(m, args[0], args[1]),
            OP_GT => self.arith.mk_gt(m, args[0], args[1]),
            OP_ADD => self.arith.reduce_add(m, args),
            OP_SUB => self.arith.mk_sub(m, args),
            OP_UMINUS => self.arith.mk_uminus(m, args[0]),
            OP_MUL => self.arith.mk_mul(m, args),
            OP_IDIV => self.arith.mk_idiv(m, args[0], args[1]),
            OP_MOD => self.arith.mk_mod(m, args[0], args[1]),
            OP_REM => self.arith.mk_rem(m, args[0], args[1]),
            OP_ABS => self.arith.mk_abs(m, args[0]),
            OP_DIV => self.arith.mk_div(m, args[0], args[1]),
            OP_TO_REAL => self.arith.mk_to_real(m, args[0]),
            OP_TO_INT => self.arith.mk_to_int(m, args[0]),
            OP_IS_INT => self.arith.mk_is_int(m, args[0]),
            _ => Ok(Reduced::Failed),
        }
    }

    pub fn mk_not(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        arg: Expr,
    ) -> Result<Expr, SmtError> {
        let reduced = self.reduce_bool(m, last_result, BoolStep::Not(arg))?;
        Ok(get_reduced_expr(reduced).expect("negation produces an expression"))
    }

    fn reduce_bool(
        &self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        mut step: BoolStep,
    ) -> Result<Reduced, SmtError> {
        let mut frames = Vec::new();
        loop {
            step = match step {
                BoolStep::Not(arg) => {
                    if m.is_not(arg) {
                        BoolStep::Reduced(Reduced::Done(m.get_arg(arg, 0)))
                    } else if m.get_op(arg) == OP_EQ
                        && m.sorts[m.get_arg(arg, 0) as usize] == SORT_BOOL
                    {
                        frames.push(BoolFrame::NegatedEqual(m.get_arg(arg, 1)));
                        BoolStep::Not(m.get_arg(arg, 0))
                    } else {
                        BoolStep::Reduced(Reduced::Done(m.mk_not(arg)?))
                    }
                }
                BoolStep::Equal(left, right) => {
                    self.reduce_equal(m, last_result, left, right, &mut frames)?
                }
                BoolStep::Reduced(reduced) => match frames.pop() {
                    None => return Ok(reduced),
                    Some(BoolFrame::PlainEqual(left, right)) => {
                        let expr = match get_reduced_expr(reduced) {
                            Some(expr) => expr,
                            None => m.mk_eq(left, right)?,
                        };
                        BoolStep::Reduced(Reduced::Done(expr))
                    }
                    Some(BoolFrame::NegatedEqual(right)) => {
                        let left =
                            get_reduced_expr(reduced).expect("negation produces an expression");
                        frames.push(BoolFrame::PlainEqual(left, right));
                        BoolStep::Equal(left, right)
                    }
                    Some(BoolFrame::Branch {
                        op,
                        condition,
                        negate,
                    }) => {
                        let eq = get_reduced_expr(reduced)
                            .expect("branch equality produces an expression");
                        last_result.set(m, -1)?;
                        let literal = if negate {
                            m.mk_not(condition)?
                        } else {
                            condition
                        };
                        let expr = m.mk_app(op, &[eq, literal], SORT_BOOL)?;
                        BoolStep::Reduced(Reduced::Rewrite(Rewrite { expr, depth: 2 }))
                    }
                    Some(BoolFrame::ValueIte {
                        condition,
                        other,
                        value,
                        then_branch,
                    }) => {
                        let eq = get_reduced_expr(reduced).expect("an ite of values reduces");
                        let other_eq = if other == value {
                            m.true_expr
                        } else if self.are_distinct(m, other, value) {
                            m.false_expr
                        } else {
                            m.mk_eq(other, value)?
                        };
                        let args = if then_branch {
                            [condition, eq, other_eq]
                        } else {
                            [condition, other_eq, eq]
                        };
                        let expr = m.mk_app(OP_ITE, &args, SORT_BOOL)?;
                        BoolStep::Reduced(Reduced::Rewrite(Rewrite { expr, depth: 2 }))
                    }
                },
            };
        }
    }

    /// bool_rewriter::mk_flat_or_core and mk_nflat_or_core: lifts the disjuncts of nested
    /// disjunctions one level, drops false and duplicates, and detects true or a complementary
    /// pair. With sort_disjunctions, a disjunction that changed or is out of ast_lt's order is
    /// stably sorted by id.
    pub fn mk_or(&mut self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        let is_nested = args.iter().any(|arg| m.get_op(*arg) == OP_OR);
        let nested_args;
        let flat_args = if is_nested {
            nested_args = self.flatten_args(m, args, OP_OR);
            &nested_args
        } else {
            args
        };
        m.flat_literals.clear();
        for arg in flat_args.iter().copied() {
            if m.is_true(arg) {
                return Ok(m.true_expr);
            }
            if m.is_false(arg) {
                continue;
            }
            if m.flat_literals_add(arg) {
                return Ok(m.true_expr);
            }
        }
        let is_changed = is_nested || m.flat_literals.list.len() != flat_args.len();
        let mut disjuncts = std::mem::take(&mut m.flat_literals.list);
        let result = self.mk_flat_or(m, &mut disjuncts, is_changed);
        m.flat_literals.list = disjuncts;
        result
    }

    fn mk_flat_or(
        &mut self,
        m: &mut AstManager,
        disjuncts: &mut [Expr],
        is_changed: bool,
    ) -> Result<Expr, SmtError> {
        if self.options.is_local_ctx
            && disjuncts.len() > 1
            && self.local_ctx_cost <= 10_000_000
            && let Some(simplified) = self.local_ctx_simp(m, disjuncts)?
        {
            return Ok(simplified);
        }
        let mut is_out_of_order = false;
        for index in 1..disjuncts.len() {
            if is_ast_less(m, disjuncts[index], disjuncts[index - 1])? {
                is_out_of_order = true;
                break;
            }
        }
        if is_changed || is_out_of_order {
            disjuncts.sort_by_key(|arg| m.ids[*arg as usize]);
        }
        m.mk_or(disjuncts)
    }

    fn mk_and_core(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        args: &[Expr],
    ) -> Result<Reduced, SmtError> {
        if self.options.is_eliminating_and {
            return Ok(Reduced::Done(self.mk_and_as_or(m, last_result, args)?));
        }
        if !args.iter().any(|arg| m.get_op(*arg) == OP_AND) {
            return Ok(Reduced::Done(self.mk_nflat_and(m, args)?));
        }
        let flat_args = self.flatten_args(m, args, OP_AND);
        let expr = self.mk_nflat_and(m, &flat_args)?;
        Ok(Reduced::Rewrite(Rewrite { expr, depth: 1 }))
    }

    fn flatten_args(&self, m: &AstManager, args: &[Expr], op: i32) -> Vec<Expr> {
        let mut flat_args = Vec::new();
        for arg in args {
            if m.get_op(*arg) == op {
                m.push_args(*arg, &mut flat_args);
            } else {
                flat_args.push(*arg);
            }
        }
        flat_args
    }

    pub fn mk_and(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        args: &[Expr],
    ) -> Result<Expr, SmtError> {
        let result = self.mk_and_core(m, last_result, args)?;
        get_reduced_expr(result).ok_or_else(|| SmtError::Invariant("mk_and failed".into()))
    }

    fn mk_nflat_and(&self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        m.flat_literals.clear();
        for arg in args.iter().copied() {
            if m.is_true(arg) {
                continue;
            }
            if m.is_false(arg) || m.flat_literals_add(arg) {
                return Ok(m.false_expr);
            }
        }
        let conjuncts = std::mem::take(&mut m.flat_literals.list);
        let result = match conjuncts.len() {
            0 => Ok(m.true_expr),
            1 => Ok(conjuncts[0]),
            _ => m.mk_and(&conjuncts),
        };
        m.flat_literals.list = conjuncts;
        result
    }

    fn mk_and_as_or(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        args: &[Expr],
    ) -> Result<Expr, SmtError> {
        let mut negations = Vec::new();
        for arg in args.iter().copied() {
            negations.push(m.with_temporaries(|m| self.mk_not(m, last_result, arg))?);
        }
        let result = m.with_temporaries(|m| {
            let disjunction = self.mk_or(m, &negations)?;
            self.mk_not(m, last_result, disjunction)
        })?;
        for negation in &negations {
            m.dec_ref(*negation)?;
        }
        m.release_later(result)?;
        Ok(result)
    }

    fn try_ite_eq(
        &self,
        m: &mut AstManager,
        ite: Expr,
        other: Expr,
    ) -> Result<Option<Rewrite>, SmtError> {
        if !self.is_ite(m, ite) {
            return Ok(None);
        }
        if m.get_arg(ite, 1) == other && self.are_distinct(m, m.get_arg(ite, 2), other) {
            return Ok(Some(Rewrite {
                expr: m.get_arg(ite, 0),
                depth: 1,
            }));
        }
        if m.get_arg(ite, 2) == other && self.are_distinct(m, m.get_arg(ite, 1), other) {
            return Ok(Some(Rewrite {
                expr: m.mk_not(m.get_arg(ite, 0))?,
                depth: 1,
            }));
        }
        Ok(None)
    }

    fn is_ite(&self, m: &AstManager, expr: Expr) -> bool {
        m.get_op(expr) == OP_ITE
    }

    fn are_distinct(&self, m: &AstManager, first: Expr, second: Expr) -> bool {
        first != second && m.is_unique_value(first) && m.is_unique_value(second)
    }

    fn reduce_value_ites(
        &self,
        m: &mut AstManager,
        left: Expr,
        right: Expr,
    ) -> Result<Reduced, SmtError> {
        if !self.is_ite(m, left)
            || !self.is_ite(m, right)
            || ![
                m.get_arg(left, 1),
                m.get_arg(left, 2),
                m.get_arg(right, 1),
                m.get_arg(right, 2),
            ]
            .iter()
            .all(|arg| m.is_unique_value(*arg))
        {
            return Ok(Reduced::Failed);
        }
        let mk_or = |m: &mut AstManager, args: &[Expr]| m.mk_app(OP_OR, args, SORT_BOOL);
        let (left_condition, right_condition) = (m.get_arg(left, 0), m.get_arg(right, 0));
        let else_eq = m.mk_eq(m.get_arg(left, 2), m.get_arg(right, 2))?;
        let mut clauses = vec![mk_or(m, &[left_condition, right_condition, else_eq])?];
        let left_not = m.mk_not(left_condition)?;
        let right_not = m.mk_not(right_condition)?;
        let then_eq = m.mk_eq(m.get_arg(left, 1), m.get_arg(right, 1))?;
        clauses.push(mk_or(m, &[left_not, right_not, then_eq])?);
        let then_else_eq = m.mk_eq(m.get_arg(left, 1), m.get_arg(right, 2))?;
        clauses.push(mk_or(m, &[left_not, right_condition, then_else_eq])?);
        let else_then_eq = m.mk_eq(m.get_arg(left, 2), m.get_arg(right, 1))?;
        clauses.push(mk_or(m, &[left_condition, right_not, else_then_eq])?);
        Ok(Reduced::Rewrite(Rewrite {
            expr: m.mk_app(OP_AND, &clauses, SORT_BOOL)?,
            depth: UNBOUNDED_DEPTH,
        }))
    }

    fn try_ite_value(
        &self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        mut ite: Expr,
        value: Expr,
        frames: &mut Vec<BoolFrame>,
    ) -> Result<Option<BoolStep>, SmtError> {
        loop {
            let condition = m.get_arg(ite, 0);
            let then_expr = m.get_arg(ite, 1);
            let else_expr = m.get_arg(ite, 2);
            let branch = if self.are_distinct(m, value, else_expr) {
                Some((then_expr, OP_AND, false))
            } else if self.are_distinct(m, value, then_expr) {
                Some((else_expr, OP_AND, true))
            } else if value == then_expr {
                if value == else_expr {
                    return Ok(Some(BoolStep::Reduced(Reduced::Done(m.true_expr))));
                }
                Some((else_expr, OP_OR, false))
            } else if value == else_expr {
                Some((then_expr, OP_OR, true))
            } else {
                None
            };
            if let Some((branch, op, negate)) = branch {
                frames.push(BoolFrame::Branch {
                    op,
                    condition,
                    negate,
                });
                // Z3 only simplifies a disjoint branch's equality below depth 500.
                return if op == OP_AND && m.depths[branch as usize] >= 500 {
                    Ok(Some(BoolStep::Reduced(Reduced::Done(
                        m.mk_eq(branch, value)?,
                    ))))
                } else {
                    frames.push(BoolFrame::PlainEqual(branch, value));
                    Ok(Some(BoolStep::Equal(branch, value)))
                };
            }
            let is_value_ite = |expr| {
                self.is_ite(m, expr)
                    && m.is_unique_value(m.get_arg(expr, 1))
                    && m.is_unique_value(m.get_arg(expr, 2))
            };
            if is_value_ite(then_expr) {
                frames.push(BoolFrame::ValueIte {
                    condition,
                    value,
                    other: else_expr,
                    then_branch: true,
                });
                ite = then_expr;
            } else if is_value_ite(else_expr) {
                frames.push(BoolFrame::ValueIte {
                    condition,
                    value,
                    other: then_expr,
                    then_branch: false,
                });
                ite = else_expr;
            } else {
                last_result.set(m, -1)?;
                return Ok(self
                    .is_disjoint_from(m, ite, value)
                    .then_some(BoolStep::Reduced(Reduced::Done(m.false_expr))));
            }
        }
    }

    fn is_disjoint_from(&self, m: &AstManager, ite: Expr, value: Expr) -> bool {
        let mut visited: HashSet<Expr> = HashSet::new();
        let mut todo = vec![ite];
        while let Some(expr) = todo.pop() {
            if !visited.insert(expr) {
                continue;
            }
            if self.are_distinct(m, expr, value) {
                continue;
            }
            if !self.is_ite(m, expr) {
                return false;
            }
            todo.push(m.get_arg(expr, 1));
            todo.push(m.get_arg(expr, 2));
        }
        true
    }

    pub fn mk_eq(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        left: Expr,
        right: Expr,
    ) -> Result<Expr, SmtError> {
        match get_reduced_expr(self.reduce_bool(m, last_result, BoolStep::Equal(left, right))?) {
            Some(expr) => Ok(expr),
            None => m.mk_eq(left, right),
        }
    }

    fn reduce_equal(
        &self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        input_left: Expr,
        input_right: Expr,
        frames: &mut Vec<BoolFrame>,
    ) -> Result<BoolStep, SmtError> {
        if input_left == input_right {
            return Ok(BoolStep::Reduced(Reduced::Done(m.true_expr)));
        }
        if m.is_unique_value(input_left) && m.is_unique_value(input_right) {
            return Ok(BoolStep::Reduced(Reduced::Done(m.false_expr)));
        }
        let ite_eq = match self.try_ite_eq(m, input_left, input_right)? {
            Some(ite_eq) => Some(ite_eq),
            None => self.try_ite_eq(m, input_right, input_left)?,
        };
        if let Some(ite_eq) = ite_eq {
            return Ok(BoolStep::Reduced(Reduced::Rewrite(ite_eq)));
        }
        let value_ite = if self.is_ite(m, input_left) && m.is_unique_value(input_right) {
            Some((input_left, input_right))
        } else if self.is_ite(m, input_right) && m.is_unique_value(input_left) {
            Some((input_right, input_left))
        } else {
            None
        };
        if let Some((ite, value)) = value_ite {
            if let Some(step) = self.try_ite_value(m, last_result, ite, value, frames)? {
                return Ok(step);
            }
        } else {
            let reduced = self.reduce_value_ites(m, input_left, input_right)?;
            if reduced != Reduced::Failed {
                return Ok(BoolStep::Reduced(reduced));
            }
        }
        if m.sorts[input_left as usize] != SORT_BOOL {
            return Ok(BoolStep::Reduced(Reduced::Failed));
        }
        let is_unfolded = m.is_not(input_left) && m.is_not(input_right);
        let left = if is_unfolded {
            m.get_arg(input_left, 0)
        } else {
            input_left
        };
        let right = if is_unfolded {
            m.get_arg(input_right, 0)
        } else {
            input_right
        };
        if m.is_true(left) {
            return Ok(BoolStep::Reduced(Reduced::Done(right)));
        }
        if m.is_false(left) {
            return Ok(BoolStep::Not(right));
        }
        if m.is_true(right) {
            return Ok(BoolStep::Reduced(Reduced::Done(left)));
        }
        if m.is_false(right) {
            return Ok(BoolStep::Not(left));
        }
        if m.is_complement(left, right) {
            return Ok(BoolStep::Reduced(Reduced::Done(m.false_expr)));
        }
        let is_swapped = m.is_not(right);
        let lhs = if is_swapped { right } else { left };
        let rhs = if is_swapped { left } else { right };
        if m.is_not(lhs) {
            let eq = m.mk_eq(m.get_arg(lhs, 0), rhs)?;
            return Ok(BoolStep::Reduced(Reduced::Rewrite(Rewrite {
                expr: m.mk_not(eq)?,
                depth: 2,
            })));
        }
        if is_unfolded {
            return Ok(BoolStep::Reduced(Reduced::Rewrite(Rewrite {
                expr: m.mk_eq(lhs, rhs)?,
                depth: 1,
            })));
        }
        if m.get_op(lhs) == OP_EQ && m.get_op(rhs) == OP_EQ {
            let is_negation_of =
                |expr: Expr, other: Expr| m.is_not(expr) && m.get_arg(expr, 0) == other;
            let (lhs0, lhs1) = (m.get_arg(lhs, 0), m.get_arg(lhs, 1));
            let (rhs0, rhs1) = (m.get_arg(rhs, 0), m.get_arg(rhs, 1));
            if (lhs0 == rhs0 && (is_negation_of(rhs1, lhs1) || is_negation_of(lhs1, rhs1)))
                || (lhs1 == rhs1 && (is_negation_of(rhs0, lhs0) || is_negation_of(lhs0, rhs0)))
            {
                return Ok(BoolStep::Reduced(Reduced::Done(m.false_expr)));
            }
        }
        Ok(BoolStep::Reduced(Reduced::Failed))
    }

    // bool_rewriter::mk_distinct_core: two arguments become a disequality, which the main loop
    // rewrites again, since mk_eq may dispatch to other rewriters. Z3 keeps a longer distinct,
    // which tlapm does not send, and this port expands it into disequalities.
    fn mk_distinct(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        args: &[Expr],
    ) -> Result<Reduced, SmtError> {
        if args.len() == 2 {
            let eq = self.mk_eq(m, last_result, args[0], args[1])?;
            let expr = self.mk_not(m, last_result, eq)?;
            return Ok(Reduced::Rewrite(Rewrite { expr, depth: 2 }));
        }
        let mut pairs: Vec<Expr> = Vec::new();
        for left in 0..args.len() {
            for right in left + 1..args.len() {
                m.limit.check_time()?;
                let eq = self.mk_eq(m, last_result, args[left], args[right])?;
                pairs.push(self.mk_not(m, last_result, eq)?);
            }
        }
        Ok(Reduced::Done(self.mk_and(m, last_result, &pairs)?))
    }

    fn mk_ite(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        input_condition: Expr,
        input_then: Expr,
        input_else: Expr,
    ) -> Result<Reduced, SmtError> {
        let is_negated = m.is_not(input_condition);
        let condition = if is_negated {
            m.get_arg(input_condition, 0)
        } else {
            input_condition
        };
        let else_candidate = if is_negated { input_then } else { input_else };
        let then_candidate = if is_negated { input_else } else { input_then };
        let then_expr =
            if self.is_ite(m, then_candidate) && m.get_arg(then_candidate, 0) == condition {
                m.get_arg(then_candidate, 1)
            } else {
                then_candidate
            };
        let sort = m.sorts[then_expr as usize];
        if self.is_ite(m, else_candidate) && m.get_arg(else_candidate, 1) == then_expr {
            let disjunction =
                m.mk_app(OP_OR, &[condition, m.get_arg(else_candidate, 0)], SORT_BOOL)?;
            let expr = m.mk_app(
                OP_ITE,
                &[disjunction, then_expr, m.get_arg(else_candidate, 2)],
                sort,
            )?;
            return Ok(Reduced::Rewrite(Rewrite { expr, depth: 3 }));
        }
        let else_expr =
            if self.is_ite(m, else_candidate) && m.get_arg(else_candidate, 0) == condition {
                m.get_arg(else_candidate, 2)
            } else {
                else_candidate
            };
        if m.is_true(condition) {
            return Ok(Reduced::Done(then_expr));
        }
        if m.is_false(condition) {
            return Ok(Reduced::Done(else_expr));
        }
        if then_expr == else_expr {
            return Ok(Reduced::Done(then_expr));
        }
        if sort == SORT_BOOL {
            if m.is_true(then_expr) {
                return Ok(Reduced::Done(if m.is_false(else_expr) {
                    condition
                } else {
                    self.mk_or(m, &[condition, else_expr])?
                }));
            }
            if m.is_false(then_expr) {
                if m.is_true(else_expr) {
                    return Ok(Reduced::Done(self.mk_not(m, last_result, condition)?));
                }
                let negation = self.mk_not(m, last_result, condition)?;
                let expr = self.mk_and(m, last_result, &[negation, else_expr])?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 1 }));
            }
            if m.is_true(else_expr) {
                let negation = self.mk_not(m, last_result, condition)?;
                return Ok(Reduced::Done(self.mk_or(m, &[negation, then_expr])?));
            }
            if m.is_false(else_expr) || else_expr == condition {
                let expr = self.mk_and(m, last_result, &[condition, then_expr])?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 1 }));
            }
            if then_expr == condition {
                return Ok(Reduced::Done(self.mk_or(m, &[condition, else_expr])?));
            }
            if (m.is_not(then_expr) && m.get_arg(then_expr, 0) == else_expr)
                || (m.is_not(else_expr) && m.get_arg(else_expr, 0) == then_expr)
            {
                return Ok(Reduced::Done(self.mk_eq(
                    m,
                    last_result,
                    condition,
                    then_expr,
                )?));
            }
        }
        let is_else_ite = self.is_ite(m, else_expr);
        if self.is_ite(m, then_expr) {
            if else_expr == m.get_arg(then_expr, 1) {
                let negation = self.mk_not(m, last_result, m.get_arg(then_expr, 0))?;
                let conjunction = self.mk_and(m, last_result, &[condition, negation])?;
                let expr = m.mk_app(
                    OP_ITE,
                    &[conjunction, m.get_arg(then_expr, 2), else_expr],
                    sort,
                )?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 2 }));
            }
            if else_expr == m.get_arg(then_expr, 2) {
                let conjunction =
                    self.mk_and(m, last_result, &[condition, m.get_arg(then_expr, 0)])?;
                let expr = m.mk_app(
                    OP_ITE,
                    &[conjunction, m.get_arg(then_expr, 1), else_expr],
                    sort,
                )?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 2 }));
            }
            let is_same_branches = is_else_ite
                && m.get_arg(then_expr, 1) == m.get_arg(else_expr, 1)
                && m.get_arg(then_expr, 2) == m.get_arg(else_expr, 2);
            let is_swapped_branches = is_else_ite
                && m.get_arg(then_expr, 1) == m.get_arg(else_expr, 2)
                && m.get_arg(then_expr, 2) == m.get_arg(else_expr, 1);
            if is_same_branches || is_swapped_branches {
                let first = self.mk_and(m, last_result, &[condition, m.get_arg(then_expr, 0)])?;
                let negation = self.mk_not(m, last_result, condition)?;
                let last = if is_same_branches {
                    m.get_arg(else_expr, 0)
                } else {
                    self.mk_not(m, last_result, m.get_arg(else_expr, 0))?
                };
                let second = self.mk_and(m, last_result, &[negation, last])?;
                let disjunction = self.mk_or(m, &[first, second])?;
                let expr = m.mk_app(
                    OP_ITE,
                    &[
                        disjunction,
                        m.get_arg(then_expr, 1),
                        m.get_arg(then_expr, 2),
                    ],
                    sort,
                )?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 3 }));
            }
        }
        if is_else_ite {
            if then_expr == m.get_arg(else_expr, 1) {
                let disjunction = self.mk_or(m, &[condition, m.get_arg(else_expr, 0)])?;
                let expr = m.mk_app(
                    OP_ITE,
                    &[disjunction, then_expr, m.get_arg(else_expr, 2)],
                    sort,
                )?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 1 }));
            }
            if then_expr == m.get_arg(else_expr, 2) {
                let negation = self.mk_not(m, last_result, m.get_arg(else_expr, 0))?;
                let disjunction = self.mk_or(m, &[condition, negation])?;
                let expr = m.mk_app(
                    OP_ITE,
                    &[disjunction, then_expr, m.get_arg(else_expr, 1)],
                    sort,
                )?;
                return Ok(Reduced::Rewrite(Rewrite { expr, depth: 1 }));
            }
        }
        Ok(Reduced::Done(m.mk_app(
            OP_ITE,
            &[condition, then_expr, else_expr],
            sort,
        )?))
    }

    pub fn mk_add(&mut self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        match self.arith.mk_add(m, args)? {
            Some(result) => Ok(result),
            None => self.arith.mk_add_app(m, args),
        }
    }

    pub fn mk_sub(
        &mut self,
        m: &mut AstManager,
        first: Expr,
        second: Expr,
    ) -> Result<Expr, SmtError> {
        let result = self.arith.mk_sub(m, &[first, second])?;
        get_reduced_expr(result).ok_or_else(|| SmtError::Invariant("mk_sub failed".into()))
    }
}

#[derive(Clone, Debug)]
pub struct Rewriter {
    pub cfg: ThRewriterCfg,
    pub engine: RewriterEngine,
}

impl Rewriter {
    pub fn new(m: &AstManager, options: RewriterOptions, is_nested_der: bool) -> Rewriter {
        Rewriter {
            cfg: ThRewriterCfg::new(m, options, is_nested_der),
            engine: RewriterEngine::new(m),
        }
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.cfg.release(m)?;
        self.engine.release(m)
    }

    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.engine.reset(m)
    }

    pub fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.engine.cleanup(m)
    }

    /// The result comes with a reference, which the caller releases.
    pub fn rewrite(&mut self, m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
        self.engine.rewrite(m, &mut self.cfg, expr)
    }

    pub fn rewrite_with_bindings(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        bindings: &[Expr],
    ) -> Result<Expr, SmtError> {
        self.engine
            .rewrite_with_bindings(m, &mut self.cfg, expr, bindings)
    }

    pub fn release_result(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.engine.set_last_result(m, -1)
    }

    /// updt_params with elim_and, which asserted_formulas turns on after NNF. The caller resets the
    /// rewriter.
    pub fn set_eliminating_and(&mut self, is_eliminating_and: bool) {
        self.cfg.set_eliminating_and(is_eliminating_and);
    }

    /// th_rewriter::set_substitution: rewrites replace each key of the substitution with its
    /// value, and the rewriter is reset. The caller may extend the substitution between rewrites
    /// without a reset, through `get_substitution_mut`.
    pub fn set_substitution(
        &mut self,
        m: &mut AstManager,
        substitution: OrderedMap<Expr, Expr>,
    ) -> Result<(), SmtError> {
        self.cfg.substitution = substitution;
        self.reset(m)
    }

    pub fn get_substitution_mut(&mut self) -> &mut OrderedMap<Expr, Expr> {
        &mut self.cfg.substitution
    }

    pub fn get_subst(&self, expr: Expr) -> Option<Expr> {
        self.cfg.get_subst_of(expr)
    }

    pub fn is_flat_assoc(&self, m: &AstManager, decl: Decl) -> bool {
        self.cfg.is_flat_assoc(m, decl)
    }

    pub fn is_rewriting_patterns(&self) -> bool {
        self.cfg.is_rewriting_patterns()
    }

    /// The result comes with a reference.
    pub fn reduce_app(
        &mut self,
        m: &mut AstManager,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Reduced, SmtError> {
        self.cfg
            .reduce_app(m, self.engine.last_result_mut(), decl, args, sort)
    }

    /// The result comes with a reference.
    pub fn reduce_quantifier(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        body: Expr,
        patterns: &[Expr],
    ) -> Result<Expr, SmtError> {
        self.cfg.reduce_quantifier(m, expr, body, patterns)
    }

    /// th_rewriter::mk_app: one reduction, without rewriting what it returns.
    pub fn mk_app(
        &mut self,
        m: &mut AstManager,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Expr, SmtError> {
        self.cfg
            .mk_app(m, self.engine.last_result_mut(), decl, args, sort)
    }

    /// th_rewriter's mk_app, with the result of a Rewrite rewritten again.
    pub fn mk_app_core(
        &mut self,
        m: &mut AstManager,
        decl: Decl,
        args: &[Expr],
        sort: Sort,
    ) -> Result<Expr, SmtError> {
        self.cfg
            .mk_app_core(m, self.engine.last_result_mut(), decl, args, sort)
    }

    pub fn reduce_app_core(
        &mut self,
        m: &mut AstManager,
        last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
    ) -> Result<Reduced, SmtError> {
        self.cfg.reduce_app_core(m, last_result, decl, args)
    }

    pub fn mk_not(&mut self, m: &mut AstManager, arg: Expr) -> Result<Expr, SmtError> {
        self.cfg.mk_not(m, self.engine.last_result_mut(), arg)
    }

    pub fn mk_or(&mut self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        self.cfg.mk_or(m, args)
    }

    pub fn mk_and(&mut self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        self.cfg.mk_and(m, self.engine.last_result_mut(), args)
    }

    pub fn mk_eq(&mut self, m: &mut AstManager, left: Expr, right: Expr) -> Result<Expr, SmtError> {
        self.cfg
            .mk_eq(m, self.engine.last_result_mut(), left, right)
    }

    pub fn mk_add(&mut self, m: &mut AstManager, args: &[Expr]) -> Result<Expr, SmtError> {
        self.cfg.mk_add(m, args)
    }

    pub fn mk_sub(
        &mut self,
        m: &mut AstManager,
        first: Expr,
        second: Expr,
    ) -> Result<Expr, SmtError> {
        self.cfg.mk_sub(m, first, second)
    }
}
