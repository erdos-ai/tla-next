//! Ported from Z3 (src/ast/rewriter/expr_safe_replace.cpp), MIT license.

use std::collections::BTreeMap;

use prove_decide::IntMap;

use crate::core::ast::{AstManager, Expr, KIND_APP, KIND_VAR, QuantifierData};
use crate::core::ref_vector::RefVector;
use crate::core::rewriter_tpl::VarShifter;
use crate::core::var_subst::VarSubst;
use crate::util::error::SmtError;

#[derive(Clone, Debug, Default)]
pub struct ExprSafeReplace {
    pub sources: RefVector,
    pub targets: RefVector,
    refs: RefVector,
    cache: IntMap<Expr, Expr>,
}

struct Scope {
    replace: ExprSafeReplace,
    todo: Vec<Expr>,
    quantifier: Expr,
    saved_replace: Option<ExprSafeReplace>,
    shifter: VarShifter,
    patterns: RefVector,
    pending: Option<Expr>,
    pattern: Expr,
    source: Expr,
    target: Expr,
}

impl ExprSafeReplace {
    pub fn new() -> ExprSafeReplace {
        ExprSafeReplace::default()
    }

    pub fn insert(&mut self, m: &mut AstManager, source: Expr, target: Expr) {
        self.sources.push(m, source);
        self.targets.push(m, target);
        self.cache.clear();
    }

    /// operator(): the result comes with a reference, which the caller releases.
    pub fn apply(&mut self, m: &mut AstManager, expr: Expr) -> Result<Expr, SmtError> {
        if self.sources.is_empty() {
            m.inc_ref(expr);
            return Ok(expr);
        }
        let mut scopes = Vec::new();
        let mut todo = vec![expr];
        self.init_cache();
        self.refs.push(m, expr);
        loop {
            let current = scopes
                .last_mut()
                .map_or(&mut *self, |scope: &mut Scope| &mut scope.replace);
            if let Some(quantifier) = current.visit(m, &mut todo)? {
                let scope = current.enter_scope(m, quantifier, std::mem::take(&mut todo))?;
                scopes.push(scope);
                continue;
            }
            let Some(scope) = scopes.last_mut() else {
                break;
            };
            let data = m.get_quantifier(scope.quantifier)?.clone();
            let mut body = None;
            if let Some(root) = scope.pending.take() {
                let result = scope.replace.cached_result(m, root)?;
                if scope.patterns.len() == data.annotations().len() {
                    body = Some(result);
                } else {
                    if scope.pattern != -1 {
                        m.dec_ref(scope.pattern)?;
                    }
                    scope.pattern = result;
                    scope.patterns.push(m, result);
                }
            }
            if let Some(&next) = data.annotations().get(scope.patterns.len()) {
                scope.start(m, next, &mut todo);
                continue;
            }
            if body.is_none() {
                if let Some(bindings) = scope.var_bindings(m) {
                    if m.has_quantifier_flags[data.body as usize] == 0 {
                        let count = bindings.last_key_value().map_or(0, |(index, _)| index + 1);
                        let mut args = vec![-1; count];
                        for (index, target) in bindings {
                            args[index] = target;
                        }
                        let mut subst = VarSubst::new(m, false);
                        body = Some(subst.apply(m, data.body, &args)?);
                        subst.release(m)?;
                    } else {
                        let mut replace = ExprSafeReplace::new();
                        for (index, target) in bindings {
                            let var = m.mk_var(index as i32, m.sorts[target as usize]);
                            replace.insert(m, var, target);
                        }
                        scope.saved_replace = Some(std::mem::replace(&mut scope.replace, replace));
                    }
                }
                if body.is_none() {
                    scope.start(m, data.body, &mut todo);
                    continue;
                }
            }
            let mut scope = scopes.pop().expect("active replacement scope");
            if let Some(mut saved) = scope.saved_replace.take() {
                scope.replace.release(m)?;
                std::mem::swap(&mut scope.replace, &mut saved);
            }
            for owned in [scope.pattern, scope.target, scope.source] {
                if owned != -1 {
                    m.dec_ref(owned)?;
                }
            }
            scope.shifter.release(m)?;
            scope.replace.release(m)?;
            let current = scopes
                .last_mut()
                .map_or(&mut *self, |scope| &mut scope.replace);
            current.finish_quantifier(
                m,
                scope.quantifier,
                data,
                body.expect("rewritten body"),
                &mut scope.patterns,
            )?;
            todo = scope.todo;
            todo.pop();
        }
        self.cached_result(m, expr)
    }

    fn cached_result(&mut self, m: &mut AstManager, root: Expr) -> Result<Expr, SmtError> {
        let result = self.cache[&root];
        m.inc_ref(result);
        if self.refs.len() > 1 << 20 {
            self.cache.clear();
            self.refs.reset(m)?;
        }
        Ok(result)
    }

    fn init_cache(&mut self) {
        if self.cache.is_empty() {
            for (index, source) in self.sources.items.iter().enumerate() {
                self.cache
                    .entry(*source)
                    .or_insert(self.targets.items[index]);
            }
        }
    }

    fn visit(
        &mut self,
        m: &mut AstManager,
        todo: &mut Vec<Expr>,
    ) -> Result<Option<Expr>, SmtError> {
        while let Some(current) = todo.last().copied() {
            if self.cache.contains_key(&current) {
                todo.pop();
            } else if m.kinds[current as usize] == KIND_VAR {
                self.cache.insert(current, current);
                todo.pop();
            } else if m.kinds[current as usize] == KIND_APP {
                let mut args = Vec::new();
                let mut is_different = false;
                let mut has_all_args = true;
                for index in 0..m.get_num_args(current) {
                    let arg = m.get_arg(current, index);
                    let replaced = if has_all_args {
                        self.cache.get(&arg).copied()
                    } else {
                        None
                    };
                    if let Some(replaced) = replaced {
                        args.push(replaced);
                        is_different |= arg != replaced;
                        continue;
                    }
                    todo.push(arg);
                    has_all_args = false;
                }
                if has_all_args {
                    let result = if is_different {
                        m.mk_app(m.decls[current as usize], &args, m.sorts[current as usize])?
                    } else {
                        current
                    };
                    if is_different {
                        self.refs.push(m, result);
                    }
                    self.cache.insert(current, result);
                    todo.pop();
                }
            } else {
                let data = m.get_quantifier(current)?.clone();
                if !self
                    .sources
                    .items
                    .iter()
                    .chain(&self.targets.items)
                    .all(|entry| m.is_ground_app(*entry))
                {
                    return Ok(Some(current));
                }
                let mut pending = false;
                for child in std::iter::once(data.body).chain(data.annotations().iter().copied()) {
                    if pending || !self.cache.contains_key(&child) {
                        todo.push(child);
                        pending = true;
                    }
                }
                if pending {
                    continue;
                }
                let body = self.cache[&data.body];
                m.inc_ref(body);
                let mut patterns = RefVector::new();
                for pattern in data.annotations() {
                    patterns.push(m, self.cache[pattern]);
                }
                self.finish_quantifier(m, current, data, body, &mut patterns)?;
                todo.pop();
            }
        }
        Ok(None)
    }

    fn enter_scope(
        &self,
        m: &mut AstManager,
        quantifier: Expr,
        todo: Vec<Expr>,
    ) -> Result<Scope, SmtError> {
        let num_decls = m.get_quantifier(quantifier)?.sorts.len() as i32;
        let mut shifter = VarShifter::new(m);
        let mut replace = Self::new();
        let (mut source, mut target) = (-1, -1);
        for (&from, &to) in self.sources.items.iter().zip(&self.targets.items) {
            let shifted = shifter.shift(m, from, 0, num_decls, 0)?;
            if source != -1 {
                m.dec_ref(source)?;
            }
            source = shifted;
            let shifted = shifter.shift(m, to, 0, num_decls, 0)?;
            if target != -1 {
                m.dec_ref(target)?;
            }
            target = shifted;
            replace.insert(m, source, target);
        }
        Ok(Scope {
            replace,
            todo,
            quantifier,
            saved_replace: None,
            shifter,
            patterns: RefVector::new(),
            pending: None,
            pattern: -1,
            source,
            target,
        })
    }

    fn finish_quantifier(
        &mut self,
        m: &mut AstManager,
        quantifier: Expr,
        data: QuantifierData,
        body: Expr,
        patterns: &mut RefVector,
    ) -> Result<(), SmtError> {
        let result = m.mk_quantifier(QuantifierData {
            body,
            ..data.with_annotations(patterns.items.clone())
        })?;
        self.refs.push(m, result);
        self.cache.insert(quantifier, result);
        patterns.reset(m)?;
        m.dec_ref(body)
    }

    pub fn release(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        self.cache.clear();
        self.refs.reset(m)?;
        self.targets.reset(m)?;
        self.sources.reset(m)
    }
}

impl Scope {
    fn start(&mut self, m: &mut AstManager, expr: Expr, todo: &mut Vec<Expr>) {
        self.replace.init_cache();
        self.replace.refs.push(m, expr);
        self.pending = Some(expr);
        todo.push(expr);
    }

    fn var_bindings(&self, m: &AstManager) -> Option<BTreeMap<usize, Expr>> {
        if !self
            .replace
            .sources
            .items
            .iter()
            .all(|source| m.is_var(*source))
        {
            return None;
        }
        Some(
            self.replace
                .sources
                .items
                .iter()
                .zip(&self.replace.targets.items)
                .map(|(&source, &target)| (m.values[source as usize] as usize, target))
                .collect(),
        )
    }
}
