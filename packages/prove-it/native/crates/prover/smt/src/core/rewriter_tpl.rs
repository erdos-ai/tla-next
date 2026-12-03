//! Ported from Z3 (src/ast/rewriter/rewriter.h, rewriter.cpp, rewriter_def.h), MIT license.

use crate::core::act_cache::ActCache;
use crate::core::ast::{
    AstManager, Decl, Expr, KIND_APP, KIND_QUANTIFIER, KIND_VAR, OP_ITE, QuantifierData, Sort,
};
use crate::util::error::SmtError;
use crate::util::ordered_map::OrderedSet;

/// The depth of a rewrite without a bound, the TypeScript's `Infinity`.
pub const UNBOUNDED_DEPTH: u32 = u32::MAX;

/// A result that the main loop rewrites again to depth levels, like Z3's BR_REWRITE1 (depth 1) to
/// BR_REWRITE_FULL (depth [`UNBOUNDED_DEPTH`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub expr: Expr,
    pub depth: u32,
}

/// What `reduce_app` returns: BR_FAILED, a result, or a result to rewrite again. A result comes
/// with a reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduced {
    Failed,
    Done(Expr),
    Rewrite(Rewrite),
}

pub fn get_rewrite_depth(rewrite: &Rewrite) -> u32 {
    if rewrite.depth >= 3 {
        UNBOUNDED_DEPTH
    } else {
        rewrite.depth
    }
}

/// m_r: the last result of a rewriter, which Z3 holds until it assigns the next one.
#[derive(Clone, Copy, Debug)]
pub struct LastResult {
    expr: Expr,
}

impl LastResult {
    pub fn new() -> LastResult {
        LastResult { expr: -1 }
    }

    pub fn get(&self) -> Expr {
        self.expr
    }

    /// setLastResult: the new value gains a reference before the old one loses its own.
    pub fn set(&mut self, m: &mut AstManager, expr: Expr) -> Result<(), SmtError> {
        if expr != -1 {
            m.inc_ref(expr);
        }
        if self.expr != -1 {
            m.dec_ref(self.expr)?;
        }
        self.expr = expr;
        Ok(())
    }
}

impl Default for LastResult {
    fn default() -> LastResult {
        LastResult::new()
    }
}

/// The hooks of default_rewriter_cfg, which a configuration overrides. The results of
/// `reduce_app` and `reduce_quantifier` come with a reference, and -1 is Z3's false.
pub trait RewriterConfig: Sized {
    const IS_SUBSTITUTING: bool = false;
    const IS_EXPANDING_MACROS: bool = false;

    fn is_flat_assoc(&self, _m: &AstManager, _decl: Decl) -> bool {
        false
    }

    fn is_rewriting_patterns(&self) -> bool {
        true
    }

    fn get_subst(&mut self, _m: &mut AstManager, _expr: Expr) -> Result<Option<Expr>, SmtError> {
        Ok(None)
    }

    fn reduce_app(
        &mut self,
        _m: &mut AstManager,
        _last_result: &mut LastResult,
        _decl: Decl,
        _args: &[Expr],
        _sort: Sort,
    ) -> Result<Reduced, SmtError> {
        Ok(Reduced::Failed)
    }

    /// get_macro: the definition of decl over (:var i) for argument i, or -1.
    fn get_macro(&mut self, _m: &mut AstManager, _decl: Decl) -> Result<Expr, SmtError> {
        Ok(-1)
    }

    /// reduce_macro: whether a ground definition is rewritten rather than taken as it is.
    fn is_reducing_macro(&self) -> bool {
        false
    }

    fn reduce_quantifier(
        &mut self,
        _m: &mut AstManager,
        _expr: Expr,
        _body: Expr,
        _patterns: &[Expr],
    ) -> Result<Expr, SmtError> {
        Ok(-1)
    }

    /// The configuration of a rewriter like this one, for a constant that rewrites to a term with
    /// arguments; `None` for default_rewriter_cfg.
    fn mk_nested(&mut self, _m: &mut AstManager) -> Result<Option<Self>, SmtError> {
        Ok(None)
    }

    fn push_nested(
        &mut self,
        m: &mut AstManager,
        parents: &mut Vec<Self>,
    ) -> Result<bool, SmtError> {
        if let Some(nested) = self.mk_nested(m)? {
            parents.push(std::mem::replace(self, nested));
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn pop_nested(&mut self, m: &mut AstManager, parents: &mut Vec<Self>) -> Result<(), SmtError> {
        self.release(m)?;
        *self = parents.pop().expect("active nested configuration");
        Ok(())
    }

    fn rewrite_nested(
        &mut self,
        m: &mut AstManager,
        blocked: &OrderedSet<Expr>,
        expr: Expr,
        target: Expr,
    ) -> Result<Expr, SmtError> {
        match self.mk_nested(m)? {
            Some(nested) => rewrite_nested_with(m, nested, blocked, expr, target),
            None => rewrite_nested_with(m, DefaultRewriterConfig, blocked, expr, target),
        }
    }

    fn release(&mut self, _m: &mut AstManager) -> Result<(), SmtError> {
        Ok(())
    }
}

/// rewriteConstResult's nested rewriter: a rewriter with the configuration cfg rewrites target, with
/// blocked and expr blocked, and is released. The result comes with a reference.
pub fn rewrite_nested_with<N: RewriterConfig>(
    m: &mut AstManager,
    cfg: N,
    blocked: &OrderedSet<Expr>,
    expr: Expr,
    target: Expr,
) -> Result<Expr, SmtError> {
    let mut nested = RewriterTpl::new(m, cfg);
    for inner_blocked in blocked.iter() {
        nested.engine.blocked.insert(*inner_blocked);
    }
    nested.engine.blocked.insert(expr);
    let result = nested.rewrite(m, target)?;
    nested.release(m)?;
    Ok(result)
}

#[derive(Clone, Copy, Debug, Default)]
pub struct DefaultRewriterConfig;

impl RewriterConfig for DefaultRewriterConfig {}

const PROCESS_CHILDREN: u8 = 0;
const REWRITE_BUILTIN: u8 = 1;
const EXPAND_DEF: u8 = 2;

#[derive(Clone, Copy, Debug)]
struct Frame {
    curr: Expr,
    state: u8,
    child_index: usize,
    max_depth: u32,
    spos: usize,
    is_caching: bool,
    has_new_child: bool,
}

#[derive(Clone, Copy, Debug)]
struct Scope {
    root: Expr,
    num_qvars: i32,
}

#[derive(Clone, Debug)]
struct RewriterCore {
    frames: Vec<Frame>,
    num_frames: usize,
    result_stack: Vec<Expr>,
    caches: Vec<ActCache>,
    scopes: Vec<Scope>,
    root: Expr,
    num_qvars: i32,
}

impl RewriterCore {
    fn new(m: &AstManager) -> RewriterCore {
        RewriterCore {
            frames: Vec::new(),
            num_frames: 0,
            result_stack: Vec::new(),
            caches: vec![ActCache::new(m.get_num_asts())],
            scopes: Vec::new(),
            root: -1,
            num_qvars: 0,
        }
    }

    fn cache(&mut self) -> &mut ActCache {
        let index = self.scopes.len();
        &mut self.caches[index]
    }

    fn is_caching(&self, m: &AstManager, expr: Expr) -> bool {
        m.get_ref_count(expr) > 1
            && expr != self.root
            && (m.kinds[expr as usize] == KIND_QUANTIFIER
                || (m.kinds[expr as usize] == KIND_APP && m.get_num_args(expr) > 0))
    }

    fn push_result(&mut self, m: &mut AstManager, expr: Expr) {
        m.inc_ref(expr);
        self.result_stack.push(expr);
    }

    fn shrink_results(&mut self, m: &mut AstManager, size: usize) -> Result<(), SmtError> {
        for index in size..self.result_stack.len() {
            m.dec_ref(self.result_stack[index])?;
        }
        self.result_stack.truncate(size);
        Ok(())
    }

    fn set_new_child_flag(&mut self, old_expr: Expr, new_expr: Expr) {
        if old_expr != new_expr && self.num_frames > 0 {
            self.frames[self.num_frames - 1].has_new_child = true;
        }
    }

    fn push_frame(&mut self, expr: Expr, is_caching: bool, max_depth: u32) {
        let frame = Frame {
            curr: expr,
            state: PROCESS_CHILDREN,
            child_index: 0,
            max_depth,
            spos: self.result_stack.len(),
            is_caching,
            has_new_child: false,
        };
        if self.num_frames == self.frames.len() {
            self.frames.push(frame);
        } else {
            self.frames[self.num_frames] = frame;
        }
        self.num_frames += 1;
    }

    fn begin_scope(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.scopes.push(Scope {
            root: self.root,
            num_qvars: self.num_qvars,
        });
        if self.scopes.len() == self.caches.len() {
            self.caches.push(ActCache::new(m.get_num_asts()));
        }
        self.cache().reset(m)
    }

    fn end_scope(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.cache().reset(m)?;
        let scope = self
            .scopes
            .pop()
            .ok_or_else(|| SmtError::Invariant("the rewriter has no scope to end".into()))?;
        self.root = scope.root;
        self.num_qvars = scope.num_qvars;
        Ok(())
    }

    fn reset_core(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.caches[0].reset(m)?;
        self.num_frames = 0;
        self.shrink_results(m, 0)?;
        self.root = -1;
        self.num_qvars = 0;
        self.scopes = Vec::new();
        Ok(())
    }

    fn release_caches(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        for cache in &mut self.caches {
            cache.reset(m)?;
        }
        Ok(())
    }

    fn cleanup_core(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.release_caches(m)?;
        self.shrink_results(m, 0)?;
        self.caches = vec![ActCache::new(m.get_num_asts())];
        self.frames = Vec::new();
        self.num_frames = 0;
        self.scopes = Vec::new();
        self.root = -1;
        self.num_qvars = 0;
        Ok(())
    }

    fn pop_result(&mut self) -> Result<Expr, SmtError> {
        self.result_stack
            .pop()
            .ok_or_else(|| SmtError::Invariant("the rewriter has no result".into()))
    }
}

fn get_quantifier_child(m: &AstManager, quantifier: Expr, index: usize) -> Result<Expr, SmtError> {
    let data = m.get_quantifier(quantifier)?;
    Ok(if index == 0 {
        data.body
    } else {
        data.annotations()[index - 1]
    })
}

#[derive(Clone, Copy, Debug)]
enum ShiftMode {
    Shift {
        bound: i32,
        shift1: i32,
        shift2: i32,
    },
    Inv {
        amount: i32,
    },
}

#[derive(Clone, Debug)]
struct VarShifterCore {
    core: RewriterCore,
    mode: ShiftMode,
}

impl VarShifterCore {
    fn new(m: &AstManager, mode: ShiftMode) -> VarShifterCore {
        VarShifterCore {
            core: RewriterCore::new(m),
            mode,
        }
    }

    fn process_var(&mut self, m: &mut AstManager, variable: Expr) {
        let index = m.values[variable as usize];
        if index < self.core.num_qvars {
            self.core.push_result(m, variable);
            return;
        }
        let shifted = match self.mode {
            ShiftMode::Shift {
                bound,
                shift1,
                shift2,
            } => {
                index
                    + if index - self.core.num_qvars >= bound {
                        shift1
                    } else {
                        shift2
                    }
            }
            ShiftMode::Inv { amount } => index - amount,
        };
        let sort = m.sorts[variable as usize];
        let result = m.mk_var(shifted, sort);
        self.core.push_result(m, result);
        self.core.set_new_child_flag(variable, -1);
    }

    fn visit(&mut self, m: &mut AstManager, expr: Expr) -> bool {
        if m.is_ground_app(expr) {
            self.core.push_result(m, expr);
            return true;
        }
        let is_caching = self.core.is_caching(m, expr);
        if is_caching && let Some(cached) = self.core.cache().find(m, expr, 0) {
            self.core.push_result(m, cached);
            self.core.set_new_child_flag(expr, cached);
            return true;
        }
        if m.kinds[expr as usize] == KIND_VAR {
            self.process_var(m, expr);
            return true;
        }
        self.core.push_frame(expr, is_caching, UNBOUNDED_DEPTH);
        false
    }

    fn process_app(&mut self, m: &mut AstManager, expr: Expr, top: usize) -> Result<(), SmtError> {
        let num_args = m.get_num_args(expr);
        while self.core.frames[top].child_index < num_args {
            let arg = m.get_arg(expr, self.core.frames[top].child_index);
            self.core.frames[top].child_index += 1;
            if !self.visit(m, arg) {
                return Ok(());
            }
        }
        let frame = self.core.frames[top];
        let result = if frame.has_new_child {
            m.mk_app(
                m.decls[expr as usize],
                &self.core.result_stack[frame.spos..],
                m.sorts[expr as usize],
            )?
        } else {
            expr
        };
        self.finish(m, expr, frame, result)?;
        if frame.is_caching {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        Ok(())
    }

    fn process_quantifier(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let (body, num_decls, num_children) = {
            let data = m.get_quantifier(expr)?;
            (data.body, data.sorts.len(), 1 + data.annotations().len())
        };
        if self.core.frames[top].child_index == 0 {
            self.core.begin_scope(m)?;
            self.core.num_qvars += num_decls as i32;
            self.core.root = body;
        }
        while self.core.frames[top].child_index < num_children {
            let child = get_quantifier_child(m, expr, self.core.frames[top].child_index)?;
            self.core.frames[top].child_index += 1;
            if !self.visit(m, child) {
                return Ok(());
            }
        }
        let frame = self.core.frames[top];
        let result = if frame.has_new_child {
            let data = m.get_quantifier(expr)?;
            let data = QuantifierData {
                body: self.core.result_stack[frame.spos],
                ..data
                    .clone()
                    .with_annotations(self.core.result_stack[frame.spos + 1..].to_vec())
            };
            m.mk_quantifier(data)?
        } else {
            expr
        };
        self.finish(m, expr, frame, result)?;
        self.core.end_scope(m)?;
        if frame.is_caching {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        Ok(())
    }

    fn finish(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        frame: Frame,
        result: Expr,
    ) -> Result<(), SmtError> {
        self.core.shrink_results(m, frame.spos)?;
        self.core.push_result(m, result);
        self.core.num_frames -= 1;
        self.core.set_new_child_flag(expr, result);
        Ok(())
    }

    fn main_loop(&mut self, m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
        self.core.root = expr;
        if !self.visit(m, expr) {
            while self.core.num_frames > 0 {
                let top = self.core.num_frames - 1;
                let frame = self.core.frames[top];
                let curr = frame.curr;
                if frame.child_index == 0
                    && frame.is_caching
                    && let Some(cached) = self.core.cache().find(m, curr, 0)
                {
                    self.core.push_result(m, cached);
                    self.core.num_frames -= 1;
                    self.core.set_new_child_flag(curr, cached);
                    continue;
                }
                if m.kinds[curr as usize] == KIND_APP {
                    self.process_app(m, curr, top)?;
                } else {
                    self.process_quantifier(m, curr, top)?;
                }
            }
        }
        self.core.pop_result()
    }

    fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.reset_core(m)
    }

    fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.cleanup_core(m)
    }

    fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.release_caches(m)
    }
}

/// var_shifter: a free variable with index at least bound moves up by shift1, any other by shift2.
#[derive(Clone, Debug)]
pub struct VarShifter {
    inner: VarShifterCore,
}

impl VarShifter {
    pub fn new(m: &AstManager) -> VarShifter {
        VarShifter {
            inner: VarShifterCore::new(
                m,
                ShiftMode::Shift {
                    bound: 0,
                    shift1: 0,
                    shift2: 0,
                },
            ),
        }
    }

    /// Returns the result with a reference, which the caller releases.
    pub fn shift(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        bound: i32,
        shift1: i32,
        shift2: i32,
    ) -> Result<Expr, SmtError> {
        if m.is_ground_app(expr) {
            m.inc_ref(expr);
            return Ok(expr);
        }
        self.inner.core.caches[0].reset(m)?;
        self.inner.mode = ShiftMode::Shift {
            bound,
            shift1,
            shift2,
        };
        self.inner.main_loop(m, expr)
    }

    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.reset(m)
    }

    pub fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.cleanup(m)
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.release(m)
    }
}

/// inv_var_shifter: the free variables move down by amount.
#[derive(Clone, Debug)]
pub struct InvVarShifter {
    inner: VarShifterCore,
}

impl InvVarShifter {
    pub fn new(m: &AstManager) -> InvVarShifter {
        InvVarShifter {
            inner: VarShifterCore::new(m, ShiftMode::Inv { amount: 0 }),
        }
    }

    /// Returns the result with a reference, which the caller releases.
    pub fn shift(&mut self, m: &mut AstManager, expr: Expr, amount: i32) -> Result<Expr, SmtError> {
        if m.is_ground_app(expr) || amount == 0 {
            m.inc_ref(expr);
            return Ok(expr);
        }
        self.inner.core.caches[0].reset(m)?;
        self.inner.mode = ShiftMode::Inv { amount };
        self.inner.main_loop(m, expr)
    }

    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.reset(m)
    }

    pub fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.cleanup(m)
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.inner.release(m)
    }
}

#[derive(Clone, Debug, Default)]
struct SubstCore {
    bindings: Vec<Expr>,
    shifts: Vec<usize>,
}

impl SubstCore {
    fn set_inv_bindings(&mut self, bindings: &[Expr]) {
        self.bindings.clear();
        self.shifts.clear();
        for binding in bindings {
            self.bindings.push(*binding);
            self.shifts.push(bindings.len());
        }
    }

    fn set_bindings(&mut self, bindings: &[Expr]) {
        self.bindings.clear();
        self.shifts.clear();
        for binding in bindings.iter().rev() {
            self.bindings.push(*binding);
            self.shifts.push(bindings.len());
        }
    }

    fn update_inv_binding_at(&mut self, index: usize, binding: Expr) {
        self.bindings[index] = binding;
    }

    fn clear(&mut self) {
        self.bindings.clear();
        self.shifts.clear();
    }

    fn truncate(&mut self, count: usize) {
        self.bindings.truncate(self.bindings.len() - count);
        self.shifts.truncate(self.shifts.len() - count);
    }

    fn get_binding(&self, index: i32) -> Option<(Expr, usize)> {
        let index = usize::try_from(index).ok()?;
        if index >= self.bindings.len() {
            return None;
        }
        let position = self.bindings.len() - index - 1;
        let binding = self.bindings[position];
        (binding != -1).then(|| (binding, self.bindings.len() - self.shifts[position]))
    }
}

fn process_subst_var(
    m: &mut AstManager,
    core: &mut RewriterCore,
    subst: &SubstCore,
    shifter: &mut VarShifter,
    is_shifted: &mut bool,
    variable: Expr,
) -> Result<bool, SmtError> {
    let Some((binding, amount)) = subst.get_binding(m.values[variable as usize]) else {
        core.push_result(m, variable);
        return Ok(false);
    };
    if m.is_ground_app(binding) || amount == 0 {
        core.push_result(m, binding);
    } else if let Some(cached) = core.cache().find(m, binding, amount as u32) {
        core.push_result(m, cached);
    } else {
        *is_shifted = true;
        let shifted = shifter.shift(m, binding, 0, amount as i32, 0)?;
        core.push_result(m, shifted);
        core.cache().insert(m, binding, amount as u32, shifted)?;
        m.dec_ref(shifted)?;
    }
    Ok(true)
}

#[derive(Clone, Debug)]
pub struct RewriterEngine {
    core: RewriterCore,
    subst: SubstCore,
    last_result: LastResult,
    new_args: Vec<Expr>,
    shifter: VarShifter,
    inv_shifter: InvVarShifter,
    /// m_blocked: the constants that a nested rewriter does not expand.
    pub blocked: OrderedSet<Expr>,
    pending_const: Option<Expr>,
}

impl RewriterEngine {
    pub fn new(m: &AstManager) -> RewriterEngine {
        RewriterEngine {
            core: RewriterCore::new(m),
            subst: SubstCore::default(),
            last_result: LastResult::new(),
            new_args: Vec::new(),
            shifter: VarShifter::new(m),
            inv_shifter: InvVarShifter::new(m),
            blocked: OrderedSet::new(),
            pending_const: None,
        }
    }

    pub fn set_inv_bindings(&mut self, bindings: &[Expr]) {
        self.subst.set_inv_bindings(bindings);
    }

    pub fn set_bindings(&mut self, bindings: &[Expr]) {
        self.subst.set_bindings(bindings);
    }

    pub fn update_inv_binding_at(&mut self, index: usize, binding: Expr) {
        self.subst.update_inv_binding_at(index, binding);
    }

    /// reset: releases the outermost cache and the bindings.
    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.reset_core(m)?;
        self.subst.clear();
        self.shifter.reset(m)?;
        self.inv_shifter.reset(m)
    }

    /// cleanup: releases every cache.
    pub fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.cleanup_core(m)?;
        self.subst.bindings = Vec::new();
        self.shifter.cleanup(m)?;
        self.inv_shifter.cleanup(m)?;
        self.subst.shifts = Vec::new();
        Ok(())
    }

    /// ~rewriter_tpl: the members go in the reverse order of their declarations
    /// (rewriter.h:224-227), the last result m_r first, then the inverse shifter's cache and the
    /// other shifter's, then the rewriter's.
    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.last_result.set(m, -1)?;
        self.inv_shifter.release(m)?;
        self.shifter.release(m)?;
        self.core.release_caches(m)
    }

    pub fn last_result_mut(&mut self) -> &mut LastResult {
        &mut self.last_result
    }

    pub fn set_last_result(&mut self, m: &mut AstManager, expr: Expr) -> Result<(), SmtError> {
        self.last_result.set(m, expr)
    }

    /// operator(): the result comes with a reference, which the caller releases.
    pub fn rewrite<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
    ) -> Result<Expr, SmtError> {
        m.without_temporaries(|m| self.rewrite_core(m, cfg, expr))
    }

    fn rewrite_core<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
    ) -> Result<Expr, SmtError> {
        if self.core.num_frames > 0 || !self.core.scopes.is_empty() {
            self.core.num_frames = 0;
            self.core.shrink_results(m, 0)?;
            self.core.scopes = Vec::new();
            self.core.caches[0].reset(m)?;
        }
        self.pending_const = None;
        let mut parents = Vec::new();
        let mut configs = Vec::new();
        let mut root = Some(expr);
        let mut resume = false;
        let result = (|| loop {
            if let Some(expr) = root.take() {
                self.core.root = expr;
                self.core.num_qvars = 0;
                m.limit.checkpoint()?;
                self.visit(m, cfg, expr, UNBOUNDED_DEPTH)?;
                continue;
            }
            if let Some(constant) = self.pending_const.take() {
                let target = self.last_result.get();
                if cfg.push_nested(m, &mut configs)? {
                    let mut child = Self::new(m);
                    std::mem::swap(&mut child.blocked, &mut self.blocked);
                    child.blocked.insert(constant);
                    parents.push((std::mem::replace(self, child), constant));
                    root = Some(target);
                    continue;
                }
                let result = cfg.rewrite_nested(m, &self.blocked, constant, target)?;
                resume = self.resume_const(m, constant, result)?;
                continue;
            }
            if self.core.num_frames == 0 {
                let result = self.core.pop_result()?;
                let Some((mut parent, constant)) = parents.pop() else {
                    break Ok(result);
                };
                cfg.pop_nested(m, &mut configs)?;
                self.release(m)?;
                self.blocked.remove(&constant);
                std::mem::swap(&mut parent.blocked, &mut self.blocked);
                *self = parent;
                resume = self.resume_const(m, constant, result)?;
                continue;
            }
            if !resume {
                m.limit.checkpoint()?;
            }
            resume = false;
            let top = self.core.num_frames - 1;
            let frame = self.core.frames[top];
            let curr = frame.curr;
            if frame.child_index == 0
                && frame.state == PROCESS_CHILDREN
                && frame.is_caching
                && let Some(cached) = self.core.cache().find(m, curr, 0)
            {
                self.core.push_result(m, cached);
                self.core.num_frames -= 1;
                self.core.set_new_child_flag(curr, cached);
                continue;
            }
            let kind = m.kinds[curr as usize];
            if kind == KIND_APP {
                self.process_app(m, cfg, curr, top)?;
            } else if kind == KIND_QUANTIFIER {
                self.process_quantifier(m, cfg, curr, top)?;
            } else {
                self.core.num_frames -= 1;
                self.process_var(m, curr)?;
            }
        })();
        while let Some((mut parent, constant)) = parents.pop() {
            cfg.pop_nested(m, &mut configs)?;
            self.core.shrink_results(m, 0)?;
            self.release(m)?;
            self.blocked.remove(&constant);
            std::mem::swap(&mut parent.blocked, &mut self.blocked);
            *self = parent;
        }
        result
    }

    /// operator() with bindings: resets the rewriter and substitutes bindings[n - 1 - i] for
    /// (:var i).
    pub fn rewrite_with_bindings<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
        bindings: &[Expr],
    ) -> Result<Expr, SmtError> {
        self.reset(m)?;
        self.set_inv_bindings(bindings);
        self.rewrite(m, cfg, expr)
    }

    fn cache_result(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        result: Expr,
        is_caching: bool,
    ) -> Result<(), SmtError> {
        if is_caching {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        Ok(())
    }

    fn visit<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
        max_depth: u32,
    ) -> Result<bool, SmtError> {
        let replacement = if C::IS_SUBSTITUTING {
            cfg.get_subst(m, expr)?
        } else {
            None
        };
        if let Some(replacement) = replacement {
            self.core.push_result(m, replacement);
            self.core.set_new_child_flag(expr, replacement);
            return Ok(true);
        }
        if max_depth == 0 {
            self.core.push_result(m, expr);
            return Ok(true);
        }
        let is_caching = self.core.is_caching(m, expr);
        if is_caching && let Some(cached) = self.core.cache().find(m, expr, 0) {
            self.core.push_result(m, cached);
            self.core.set_new_child_flag(expr, cached);
            return Ok(true);
        }
        let kind = m.kinds[expr as usize];
        if kind == KIND_VAR {
            self.process_var(m, expr)?;
            return Ok(true);
        }
        if kind == KIND_APP && m.get_num_args(expr) == 0 {
            if !self.process_const(m, cfg, expr)? {
                if !self.blocked.contains(&expr) {
                    self.pending_const = Some(expr);
                    return Ok(false);
                }
                self.finish_const(m, expr);
            }
            return Ok(true);
        }
        self.core.push_frame(
            expr,
            is_caching,
            if max_depth == UNBOUNDED_DEPTH {
                max_depth
            } else {
                max_depth - 1
            },
        );
        Ok(false)
    }

    fn process_const<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
    ) -> Result<bool, SmtError> {
        let mut current = expr;
        m.inc_ref(current);
        let mut is_retried = false;
        loop {
            let decl = m.decls[current as usize];
            let sort = m.sorts[current as usize];
            let reduced = cfg.reduce_app(m, &mut self.last_result, decl, &[], sort)?;
            match reduced {
                Reduced::Done(result) | Reduced::Rewrite(Rewrite { expr: result, .. }) => {
                    self.last_result.set(m, result)?;
                    m.dec_ref(result)?;
                }
                Reduced::Failed => {}
            }
            if reduced == Reduced::Failed && !is_retried {
                self.core.push_result(m, current);
                m.dec_ref(current)?;
                return Ok(true);
            }
            let result = match reduced {
                Reduced::Failed | Reduced::Done(_) => {
                    if reduced == Reduced::Failed {
                        self.last_result.set(m, current)?;
                    }
                    let last = self.last_result.get();
                    self.core.push_result(m, last);
                    self.last_result.set(m, -1)?;
                    self.core.set_new_child_flag(expr, -1);
                    m.dec_ref(current)?;
                    return Ok(true);
                }
                Reduced::Rewrite(rewrite) => rewrite.expr,
            };
            if m.kinds[result as usize] != KIND_APP || m.get_num_args(result) > 0 {
                m.dec_ref(current)?;
                return Ok(false);
            }
            m.inc_ref(result);
            m.dec_ref(current)?;
            current = result;
            is_retried = true;
        }
    }

    fn finish_const(&mut self, m: &mut AstManager, expr: Expr) {
        self.core.set_new_child_flag(expr, -1);
        self.core.push_result(m, self.last_result.get());
    }

    fn resume_const(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        result: Expr,
    ) -> Result<bool, SmtError> {
        self.last_result.set(m, result)?;
        m.dec_ref(result)?;
        self.finish_const(m, expr);
        if let Some(top) = self.core.num_frames.checked_sub(1) {
            let frame = self.core.frames[top];
            if frame.state == REWRITE_BUILTIN {
                self.finish_rewrite_builtin(m, frame.curr, top)?;
                self.last_result.set(m, -1)?;
                return Ok(false);
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn process_var(&mut self, m: &mut AstManager, variable: Expr) -> Result<(), SmtError> {
        let mut is_shifted = false;
        if process_subst_var(
            m,
            &mut self.core,
            &self.subst,
            &mut self.shifter,
            &mut is_shifted,
            variable,
        )? {
            self.core.set_new_child_flag(variable, -1);
        }
        Ok(())
    }

    fn process_app<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let state = self.core.frames[top].state;
        if state == REWRITE_BUILTIN {
            return self.finish_rewrite_builtin(m, expr, top);
        }
        if state == EXPAND_DEF {
            return self.finish_expand_def(m, expr, top);
        }
        let num_args = m.get_num_args(expr);
        if self.core.frames[top].max_depth == 0 && !C::IS_SUBSTITUTING && m.get_op(expr) != OP_ITE {
            while self.core.frames[top].child_index < num_args {
                let arg = m.get_arg(expr, self.core.frames[top].child_index);
                self.core.push_result(m, arg);
                self.core.frames[top].child_index += 1;
            }
        }
        while self.core.frames[top].child_index < num_args {
            if self.is_constant_folded(m, cfg, expr, top)? {
                return Ok(());
            }
            let arg = m.get_arg(expr, self.core.frames[top].child_index);
            self.core.frames[top].child_index += 1;
            let max_depth = self.core.frames[top].max_depth;
            if !self.visit(m, cfg, arg, max_depth)? {
                return Ok(());
            }
        }
        let decl = m.decls[expr as usize];
        if cfg.is_flat_assoc(m, decl) && m.get_ref_count(expr) <= 1 && self.core.num_frames > 1 {
            let previous = self.core.frames[self.core.num_frames - 2];
            if m.kinds[previous.curr as usize] == KIND_APP
                && m.decls[previous.curr as usize] == decl
                && previous.state == PROCESS_CHILDREN
            {
                self.core.num_frames -= 1;
                self.core.set_new_child_flag(expr, -1);
                return Ok(());
            }
        }
        let spos = self.core.frames[top].spos;
        self.new_args.clear();
        self.new_args
            .extend_from_slice(&self.core.result_stack[spos..]);
        let sort = m.sorts[expr as usize];
        let reduced = cfg.reduce_app(m, &mut self.last_result, decl, &self.new_args, sort)?;
        let reduced = match reduced {
            Reduced::Rewrite(rewrite) => {
                self.last_result.set(m, rewrite.expr)?;
                m.dec_ref(rewrite.expr)?;
                self.core.shrink_results(m, spos)?;
                self.core.push_result(m, rewrite.expr);
                self.core.frames[top].state = REWRITE_BUILTIN;
                if self.visit(m, cfg, rewrite.expr, get_rewrite_depth(&rewrite))? {
                    self.finish_rewrite_builtin(m, expr, top)?;
                }
                if self.pending_const.is_none() {
                    self.last_result.set(m, -1)?;
                }
                return Ok(());
            }
            Reduced::Done(result) => result,
            Reduced::Failed => -1,
        };
        let definition = if reduced == -1 && C::IS_EXPANDING_MACROS {
            cfg.get_macro(m, decl)?
        } else {
            -1
        };
        if definition != -1 && (!m.is_ground_app(definition) || cfg.is_reducing_macro()) {
            self.core.frames[top].state = EXPAND_DEF;
            let size = self.subst.bindings.len();
            for index in (0..self.new_args.len()).rev() {
                self.subst.bindings.push(self.new_args[index]);
                self.subst.shifts.push(size);
            }
            self.core.push_result(m, definition);
            self.core.begin_scope(m)?;
            self.core.num_qvars += self.new_args.len() as i32;
            self.core.root = definition;
            self.core.push_frame(definition, false, UNBOUNDED_DEPTH);
            return Ok(());
        }
        if definition != -1 {
            self.last_result.set(m, definition)?;
        } else if reduced == -1 {
            let result = if self.core.frames[top].has_new_child {
                m.mk_app(decl, &self.new_args, sort)?
            } else {
                expr
            };
            self.last_result.set(m, result)?;
        } else {
            self.last_result.set(m, reduced)?;
            m.dec_ref(reduced)?;
        }
        let result = self.last_result.get();
        let frame = self.core.frames[top];
        self.core.shrink_results(m, frame.spos)?;
        self.core.push_result(m, result);
        self.cache_result(m, expr, result, frame.is_caching)?;
        self.core.num_frames -= 1;
        self.core.set_new_child_flag(expr, result);
        self.last_result.set(m, -1)
    }

    fn finish_rewrite_builtin(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let result = self.core.pop_result()?;
        self.core.result_stack.push(result);
        self.last_result.set(m, result)?;
        let size = self.core.result_stack.len() - 1;
        self.core.shrink_results(m, size)?;
        let size = self.core.result_stack.len().saturating_sub(1);
        self.core.shrink_results(m, size)?;
        self.core.push_result(m, result);
        let is_caching = self.core.frames[top].is_caching;
        self.cache_result(m, expr, result, is_caching)?;
        self.core.num_frames -= 1;
        self.core.set_new_child_flag(expr, -1);
        Ok(())
    }

    fn finish_expand_def(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let num_args = m.get_num_args(expr);
        self.subst.truncate(num_args);
        self.core.num_qvars -= num_args as i32;
        self.core.end_scope(m)?;
        let rewritten = self.core.pop_result()?;
        self.core.result_stack.push(rewritten);
        if m.is_ground_app(rewritten) {
            self.last_result.set(m, rewritten)?;
        } else {
            let shifted = self.inv_shifter.shift(m, rewritten, num_args as i32)?;
            self.last_result.set(m, shifted)?;
            m.dec_ref(shifted)?;
        }
        let result = self.last_result.get();
        let frame = self.core.frames[top];
        self.core.shrink_results(m, frame.spos)?;
        self.core.push_result(m, result);
        self.cache_result(m, expr, result, frame.is_caching)?;
        self.core.num_frames -= 1;
        self.core.set_new_child_flag(expr, -1);
        Ok(())
    }

    fn is_constant_folded<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
        top: usize,
    ) -> Result<bool, SmtError> {
        let frame = self.core.frames[top];
        if frame.child_index != 1 || m.get_op(expr) != OP_ITE {
            return Ok(false);
        }
        let condition = self.core.result_stack[frame.spos];
        let arg = if m.is_true(condition) {
            m.get_arg(expr, 1)
        } else if m.is_false(condition) {
            m.get_arg(expr, 2)
        } else {
            return Ok(false);
        };
        self.core.shrink_results(m, frame.spos)?;
        self.core.push_result(m, arg);
        self.core.frames[top].state = REWRITE_BUILTIN;
        if self.visit(m, cfg, arg, frame.max_depth)? {
            self.finish_rewrite_builtin(m, expr, top)?;
        }
        if self.pending_const.is_none() {
            self.last_result.set(m, -1)?;
        }
        Ok(true)
    }

    fn process_quantifier<C: RewriterConfig>(
        &mut self,
        m: &mut AstManager,
        cfg: &mut C,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let (body, num_decls, num_patterns) = {
            let data = m.get_quantifier(expr)?;
            (data.body, data.sorts.len(), data.annotations().len())
        };
        if self.core.frames[top].child_index == 0 {
            self.core.begin_scope(m)?;
            self.core.root = body;
            let size = self.subst.bindings.len();
            for _ in 0..num_decls {
                self.subst.bindings.push(-1);
                self.subst.shifts.push(size);
            }
            self.core.num_qvars += num_decls as i32;
        }
        let is_rewriting_patterns = cfg.is_rewriting_patterns();
        let num_children = if is_rewriting_patterns {
            1 + num_patterns
        } else {
            1
        };
        while self.core.frames[top].child_index < num_children {
            let child = get_quantifier_child(m, expr, self.core.frames[top].child_index)?;
            self.core.frames[top].child_index += 1;
            let max_depth = self.core.frames[top].max_depth;
            if !self.visit(m, cfg, child, max_depth)? {
                return Ok(());
            }
        }
        let frame = self.core.frames[top];
        let new_body = self.core.result_stack[frame.spos];
        let patterns = if is_rewriting_patterns {
            self.core.result_stack[frame.spos + 1..].to_vec()
        } else {
            m.get_quantifier(expr)?.annotations().to_vec()
        };
        for pattern in &patterns {
            m.inc_ref(*pattern);
        }
        let reduced = cfg.reduce_quantifier(m, expr, new_body, &patterns)?;
        if reduced == -1 {
            let result = if frame.has_new_child {
                let data = m.get_quantifier(expr)?;
                let data = QuantifierData {
                    body: new_body,
                    ..data.clone().with_annotations(patterns.clone())
                };
                m.mk_quantifier(data)?
            } else {
                expr
            };
            self.last_result.set(m, result)?;
        } else {
            self.last_result.set(m, reduced)?;
            m.dec_ref(reduced)?;
        }
        let result = self.last_result.get();
        self.core.shrink_results(m, frame.spos)?;
        self.core.push_result(m, result);
        self.subst.truncate(num_decls);
        self.core.end_scope(m)?;
        self.cache_result(m, expr, result, frame.is_caching)?;
        self.last_result.set(m, -1)?;
        self.core.num_frames -= 1;
        self.core.set_new_child_flag(expr, result);
        for pattern in &patterns {
            m.dec_ref(*pattern)?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct RewriterTpl<C: RewriterConfig> {
    pub cfg: C,
    pub engine: RewriterEngine,
}

impl<C: RewriterConfig> RewriterTpl<C> {
    pub fn new(m: &AstManager, cfg: C) -> RewriterTpl<C> {
        RewriterTpl {
            cfg,
            engine: RewriterEngine::new(m),
        }
    }

    pub fn set_inv_bindings(&mut self, bindings: &[Expr]) {
        self.engine.set_inv_bindings(bindings);
    }

    pub fn set_bindings(&mut self, bindings: &[Expr]) {
        self.engine.set_bindings(bindings);
    }

    pub fn update_inv_binding_at(&mut self, index: usize, binding: Expr) {
        self.engine.update_inv_binding_at(index, binding);
    }

    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.engine.reset(m)
    }

    pub fn cleanup(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.engine.cleanup(m)
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.cfg.release(m)?;
        self.engine.release(m)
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

    pub fn set_last_result(&mut self, m: &mut AstManager, expr: Expr) -> Result<(), SmtError> {
        self.engine.set_last_result(m, expr)
    }
}

const FRAME_CACHING: u8 = 1;
const FRAME_NEW_CHILD: u8 = 2;
const FRAME_FOLDED: u8 = 4;

#[derive(Clone, Copy, Debug)]
struct BetaFrame {
    expr: Expr,
    child_index: usize,
    start: usize,
    flags: u8,
}

#[derive(Clone, Debug)]
pub struct BetaReducer {
    core: RewriterCore,
    subst: SubstCore,
    last_result: LastResult,
    shifter: VarShifter,
    is_shifted: bool,
    beta_frames: Vec<BetaFrame>,
}

impl BetaReducer {
    pub fn new(m: &AstManager) -> BetaReducer {
        BetaReducer {
            core: RewriterCore::new(m),
            subst: SubstCore::default(),
            last_result: LastResult::new(),
            shifter: VarShifter::new(m),
            is_shifted: false,
            beta_frames: Vec::new(),
        }
    }

    pub fn set_inv_bindings(&mut self, bindings: &[Expr]) {
        self.subst.set_inv_bindings(bindings);
    }

    pub fn set_bindings(&mut self, bindings: &[Expr]) {
        self.subst.set_bindings(bindings);
    }

    pub fn update_inv_binding_at(&mut self, index: usize, binding: Expr) {
        self.subst.update_inv_binding_at(index, binding);
    }

    pub fn reset(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.core.reset_core(m)?;
        self.subst.clear();
        if !self.is_shifted {
            return Ok(());
        }
        self.shifter.reset(m)?;
        self.is_shifted = false;
        Ok(())
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.last_result.set(m, -1)?;
        self.shifter.release(m)?;
        self.core.release_caches(m)
    }

    /// operator(): the result comes with a reference, which the caller releases.
    pub fn rewrite(&mut self, m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
        m.without_temporaries(|m| self.rewrite_core(m, expr))
    }

    fn rewrite_core(&mut self, m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
        if self.core.num_frames > 0 || !self.core.scopes.is_empty() {
            self.core.num_frames = 0;
            self.core.shrink_results(m, 0)?;
            self.core.scopes = Vec::new();
            self.core.caches[0].reset(m)?;
        }
        self.core.root = expr;
        self.core.num_qvars = 0;
        m.limit.checkpoint()?;
        if !self.visit(m, expr)? {
            while self.core.num_frames > 0 {
                m.limit.checkpoint()?;
                let top = self.core.num_frames - 1;
                let frame = self.beta_frames[top];
                let curr = frame.expr;
                if frame.child_index == 0
                    && (frame.flags & (FRAME_CACHING | FRAME_FOLDED)) == FRAME_CACHING
                    && let Some(cached) = self.core.cache().find(m, curr, 0)
                {
                    self.core.push_result(m, cached);
                    self.core.num_frames -= 1;
                    self.mark_new_child(curr, cached);
                    continue;
                }
                if m.kinds[curr as usize] == KIND_APP {
                    self.process_app(m, curr, top)?;
                } else {
                    self.process_quantifier(m, curr, top)?;
                }
            }
        }
        self.core.pop_result()
    }

    /// operator() with bindings: resets the rewriter and substitutes bindings[n - 1 - i] for
    /// (:var i).
    pub fn rewrite_with_bindings(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        bindings: &[Expr],
    ) -> Result<Expr, SmtError> {
        self.reset(m)?;
        self.set_inv_bindings(bindings);
        self.rewrite(m, expr)
    }

    fn mark_new_child(&mut self, old_expr: Expr, new_expr: Expr) {
        if old_expr != new_expr && self.core.num_frames > 0 {
            self.beta_frames[self.core.num_frames - 1].flags |= FRAME_NEW_CHILD;
        }
    }

    fn open_frame(&mut self, expr: Expr, is_caching: bool) {
        let index = self.core.num_frames;
        let frame = BetaFrame {
            expr,
            child_index: 0,
            start: self.core.result_stack.len(),
            flags: if is_caching { FRAME_CACHING } else { 0 },
        };
        if index == self.beta_frames.len() {
            self.beta_frames.push(frame);
        } else {
            self.beta_frames[index] = frame;
        }
        self.core.num_frames += 1;
    }

    fn visit(&mut self, m: &mut AstManager, expr: Expr) -> Result<bool, SmtError> {
        if m.is_ground_app(expr) {
            self.core.push_result(m, expr);
            return Ok(true);
        }
        let is_caching = self.core.is_caching(m, expr);
        if is_caching && let Some(cached) = self.core.cache().find(m, expr, 0) {
            self.core.push_result(m, cached);
            self.mark_new_child(expr, cached);
            return Ok(true);
        }
        if m.kinds[expr as usize] == KIND_VAR {
            self.process_var(m, expr)?;
            return Ok(true);
        }
        self.open_frame(expr, is_caching);
        Ok(false)
    }

    fn process_var(&mut self, m: &mut AstManager, variable: Expr) -> Result<(), SmtError> {
        if process_subst_var(
            m,
            &mut self.core,
            &self.subst,
            &mut self.shifter,
            &mut self.is_shifted,
            variable,
        )? {
            self.mark_new_child(variable, -1);
        }
        Ok(())
    }

    fn process_app(&mut self, m: &mut AstManager, expr: Expr, top: usize) -> Result<(), SmtError> {
        if self.beta_frames[top].flags & FRAME_FOLDED != 0 {
            return self.finish_folded(m, expr, top);
        }
        let num_args = m.get_num_args(expr);
        while self.beta_frames[top].child_index < num_args {
            let child_index = self.beta_frames[top].child_index;
            if child_index == 1 && self.is_constant_folded(m, expr, top)? {
                return Ok(());
            }
            self.beta_frames[top].child_index = child_index + 1;
            let arg = m.get_arg(expr, child_index);
            if !self.visit(m, arg)? {
                return Ok(());
            }
        }
        let frame = self.beta_frames[top];
        let spos = frame.start;
        let result = if frame.flags & FRAME_NEW_CHILD != 0 {
            m.mk_app(
                m.decls[expr as usize],
                &self.core.result_stack[spos..],
                m.sorts[expr as usize],
            )?
        } else {
            expr
        };
        self.last_result.set(m, result)?;
        let result = self.last_result.get();
        self.core.shrink_results(m, spos)?;
        self.core.push_result(m, result);
        if frame.flags & FRAME_CACHING != 0 {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        self.core.num_frames -= 1;
        self.mark_new_child(expr, result);
        self.last_result.set(m, -1)
    }

    fn finish_folded(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let result = self.core.pop_result()?;
        self.core.result_stack.push(result);
        self.last_result.set(m, result)?;
        let size = self.core.result_stack.len() - 1;
        self.core.shrink_results(m, size)?;
        let size = self.core.result_stack.len().saturating_sub(1);
        self.core.shrink_results(m, size)?;
        self.core.push_result(m, result);
        if self.beta_frames[top].flags & FRAME_CACHING != 0 {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        self.core.num_frames -= 1;
        self.mark_new_child(expr, -1);
        Ok(())
    }

    fn is_constant_folded(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<bool, SmtError> {
        if m.get_op(expr) != OP_ITE {
            return Ok(false);
        }
        let spos = self.beta_frames[top].start;
        let condition = self.core.result_stack[spos];
        let arg = if m.is_true(condition) {
            m.get_arg(expr, 1)
        } else if m.is_false(condition) {
            m.get_arg(expr, 2)
        } else {
            return Ok(false);
        };
        self.core.shrink_results(m, spos)?;
        self.core.push_result(m, arg);
        self.beta_frames[top].flags |= FRAME_FOLDED;
        if self.visit(m, arg)? {
            self.finish_folded(m, expr, top)?;
        }
        self.last_result.set(m, -1)?;
        Ok(true)
    }

    fn process_quantifier(
        &mut self,
        m: &mut AstManager,
        expr: Expr,
        top: usize,
    ) -> Result<(), SmtError> {
        let (body, num_decls, num_patterns) = {
            let data = m.get_quantifier(expr)?;
            (data.body, data.sorts.len(), data.annotations().len())
        };
        if self.beta_frames[top].child_index == 0 {
            self.core.begin_scope(m)?;
            self.core.root = body;
            let size = self.subst.bindings.len();
            for _ in 0..num_decls {
                self.subst.bindings.push(-1);
                self.subst.shifts.push(size);
            }
            self.core.num_qvars += num_decls as i32;
        }
        while self.beta_frames[top].child_index <= num_patterns {
            let child_index = self.beta_frames[top].child_index;
            self.beta_frames[top].child_index = child_index + 1;
            let child = get_quantifier_child(m, expr, child_index)?;
            if !self.visit(m, child)? {
                return Ok(());
            }
        }
        let frame = self.beta_frames[top];
        let spos = frame.start;
        let new_body = self.core.result_stack[spos];
        let patterns = self.core.result_stack[spos + 1..].to_vec();
        for pattern in &patterns {
            m.inc_ref(*pattern);
        }
        let result = if frame.flags & FRAME_NEW_CHILD != 0 {
            let data = m.get_quantifier(expr)?;
            let data = QuantifierData {
                body: new_body,
                ..data
                    .clone()
                    .with_annotations(if data.no_patterns.is_empty() {
                        patterns.clone()
                    } else {
                        Vec::new()
                    })
            };
            m.mk_quantifier(data)?
        } else {
            expr
        };
        self.last_result.set(m, result)?;
        let result = self.last_result.get();
        self.core.shrink_results(m, spos)?;
        self.core.push_result(m, result);
        self.subst.truncate(num_decls);
        self.core.end_scope(m)?;
        if frame.flags & FRAME_CACHING != 0 {
            self.core.cache().insert(m, expr, 0, result)?;
        }
        self.last_result.set(m, -1)?;
        self.core.num_frames -= 1;
        self.mark_new_child(expr, result);
        for pattern in &patterns {
            m.dec_ref(*pattern)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::Limits;

    use super::BetaReducer;
    use crate::core::ast::{AstManager, Expr, OP_ITE, SORT_BOOL, SmtSymbol};
    use crate::core::rewriter::{KERNEL_REWRITER_OPTIONS, Rewriter};
    use crate::util::rlimit::ResourceLimit;

    fn mk_manager() -> AstManager {
        AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)))
    }

    fn mk_const(m: &mut AstManager, name: &str) -> Expr {
        let decl = m.mk_func_decl(SmtSymbol::Name(name.into()), &[], SORT_BOOL, false);
        m.mk_app(decl, &[], SORT_BOOL).unwrap()
    }

    #[test]
    fn releases_the_last_result_of_a_rewriter() {
        let mut m = mk_manager();
        let p = mk_const(&mut m, "p");
        let q = mk_const(&mut m, "q");
        let r = mk_const(&mut m, "r");
        let inner = m.mk_and(&[q, r]).unwrap();
        m.inc_ref(inner);
        let expr = m.mk_and(&[p, inner]).unwrap();
        m.inc_ref(expr);
        let num_asts = m.get_num_asts();
        let mut rewriter = Rewriter::new(&m, KERNEL_REWRITER_OPTIONS, false);
        let result = rewriter.rewrite(&mut m, expr).unwrap();
        assert!(m.get_num_asts() > num_asts);
        m.dec_ref(result).unwrap();
        rewriter.release(&mut m).unwrap();
        assert_eq!(m.get_num_asts(), num_asts);
    }

    #[test]
    fn releases_the_last_result_of_a_beta_reducer() {
        let mut m = mk_manager();
        let p = mk_const(&mut m, "p");
        let r = mk_const(&mut m, "r");
        let condition = m.mk_var(0, SORT_BOOL);
        let variable = m.mk_var(1, SORT_BOOL);
        let then_expr = m.mk_and(&[variable, p]).unwrap();
        let expr = m
            .mk_app(OP_ITE, &[condition, then_expr, r], SORT_BOOL)
            .unwrap();
        m.inc_ref(expr);
        let q = mk_const(&mut m, "q");
        m.inc_ref(q);
        let num_asts = m.get_num_asts();
        let mut reducer = BetaReducer::new(&m);
        let true_expr = m.true_expr;
        let result = reducer
            .rewrite_with_bindings(&mut m, expr, &[q, true_expr])
            .unwrap();
        assert!(m.get_num_asts() > num_asts);
        m.dec_ref(result).unwrap();
        reducer.release(&mut m).unwrap();
        assert_eq!(m.get_num_asts(), num_asts);
    }
}
