//! Ported from Z3 (src/smt/qi_queue.cpp, src/smt/smt_checker.cpp), MIT license, see
//! z3-license.txt.

use std::collections::HashMap;
use std::mem;

use crate::core::ast::{
    AstManager, Expr, KIND_APP, KIND_VAR, OP_AND, OP_EQ, OP_FALSE, OP_ITE, OP_NOT, OP_OR, OP_TRUE,
};
use crate::core::context::Context;
use crate::core::enode::EnodeId;
use crate::core::mam_compiler::set_at;
use crate::core::ref_vector::RefVector;
use crate::core::var_subst::VarSubst;
use crate::util::error::SmtError;
use crate::util::lbool::LBool;

const EAGER_COST_THRESHOLD: f64 = 10.0;
const LAZY_COST_THRESHOLD: f64 = 20.0;

#[derive(Clone, Debug)]
struct Entry {
    quantifier: Expr,
    bindings: Vec<EnodeId>,
    cost: f64,
    generation: u32,
    is_instantiated: bool,
}

fn grow(array: &mut Vec<i32>, index: usize) {
    let length = (2 * array.len()).max(index + 1);
    array.resize(length, 0);
}

#[derive(Clone, Debug)]
enum Step {
    Check(Expr, bool),
    Save(usize),
    Args {
        expr: Expr,
        index: usize,
        polarity: bool,
        any: bool,
    },
    WhenTrue(Expr, bool),
    IffElse(Expr, Expr, bool),
}

#[derive(Clone, Debug, Default)]
pub struct Checker {
    bindings: Vec<EnodeId>,
    todo: Vec<Step>,
    frames: Vec<(Expr, usize)>,
    args: Vec<EnodeId>,
    stamp: i32,
    check_stamps: Vec<i32>,
    check_results: Vec<i32>,
    enode_stamps: Vec<i32>,
    enode_results: Vec<Option<EnodeId>>,
}

impl Checker {
    pub fn is_sat(
        &mut self,
        context: &mut Context,
        body: Expr,
        bindings: &[EnodeId],
    ) -> Result<bool, SmtError> {
        self.run(context, body, bindings, true)
    }

    pub fn is_unsat(
        &mut self,
        context: &mut Context,
        body: Expr,
        bindings: &[EnodeId],
    ) -> Result<bool, SmtError> {
        self.run(context, body, bindings, false)
    }

    fn run(
        &mut self,
        context: &mut Context,
        body: Expr,
        bindings: &[EnodeId],
        is_true: bool,
    ) -> Result<bool, SmtError> {
        self.bindings.clear();
        self.bindings.extend_from_slice(bindings);
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.check_stamps.fill(0);
            self.enode_stamps.fill(0);
            self.stamp = 1;
        }
        let mut todo = mem::take(&mut self.todo);
        todo.push(Step::Check(body, is_true));
        let mut result = false;
        while let Some(step) = todo.pop() {
            let (expr, polarity) = match step {
                Step::Check(expr, polarity) => (expr, polarity),
                Step::Save(key) => {
                    self.check_stamps[key] = self.stamp;
                    self.check_results[key] = i32::from(result);
                    continue;
                }
                Step::Args {
                    expr,
                    index,
                    polarity,
                    any,
                } => {
                    if result != any && index < context.m.get_num_args(expr) {
                        todo.push(Step::Args {
                            expr,
                            index: index + 1,
                            polarity,
                            any,
                        });
                        todo.push(Step::Check(context.m.get_arg(expr, index), polarity));
                    }
                    continue;
                }
                Step::WhenTrue(expr, polarity) => {
                    if result {
                        todo.push(Step::Check(expr, polarity));
                    }
                    continue;
                }
                Step::IffElse(first, second, polarity) => {
                    if !result {
                        todo.push(Step::WhenTrue(second, !polarity));
                        todo.push(Step::Check(first, false));
                    }
                    continue;
                }
            };
            let key = expr as usize * 2 + usize::from(polarity);
            if key >= self.check_stamps.len() {
                grow(&mut self.check_stamps, key);
                grow(&mut self.check_results, key);
            }
            if self.check_stamps[key] == self.stamp {
                result = self.check_results[key] == 1;
                continue;
            }
            todo.push(Step::Save(key));
            if context.is_b_internalized(expr) && context.is_relevant(expr) {
                result = self.is_assigned(context, expr, polarity)?;
                continue;
            }
            if context.m.kinds[expr as usize] != KIND_APP {
                result = false;
                continue;
            }
            match context.m.get_op(expr) {
                OP_TRUE => result = polarity,
                OP_FALSE => result = !polarity,
                OP_NOT => todo.push(Step::Check(context.m.get_arg(expr, 0), !polarity)),
                op @ (OP_OR | OP_AND) => {
                    let any = (op == OP_OR) == polarity;
                    result = !any;
                    todo.push(Step::Args {
                        expr,
                        index: 0,
                        polarity,
                        any,
                    });
                }
                OP_EQ => {
                    let first = context.m.get_arg(expr, 0);
                    let second = context.m.get_arg(expr, 1);
                    if context.m.is_bool(first) {
                        todo.push(Step::IffElse(first, second, polarity));
                        todo.push(Step::WhenTrue(second, polarity));
                        todo.push(Step::Check(first, true));
                    } else {
                        let lhs = self.get_enode_eq_to(context, first);
                        let rhs = self.get_enode_eq_to(context, second);
                        result = match (lhs, rhs) {
                            (Some(lhs), Some(rhs))
                                if context.is_relevant(context.node(lhs).owner)
                                    && context.is_relevant(context.node(rhs).owner) =>
                            {
                                if polarity {
                                    context.root(lhs) == context.root(rhs)
                                } else {
                                    context.is_diseq(lhs, rhs)?
                                }
                            }
                            _ => false,
                        };
                    }
                }
                OP_ITE => {
                    let condition = context.m.get_arg(expr, 0);
                    let atom = if context.m.is_not(condition) {
                        context.m.get_arg(condition, 0)
                    } else {
                        condition
                    };
                    let then_branch = context.m.get_arg(expr, 1);
                    let else_branch = context.m.get_arg(expr, 2);
                    if condition != context.m.false_expr
                        && (!context.is_b_internalized(atom) || !context.is_relevant(condition))
                    {
                        todo.push(Step::WhenTrue(else_branch, polarity));
                        todo.push(Step::Check(then_branch, polarity));
                    } else {
                        match context.get_assignment(context.get_literal(condition)?) {
                            LBool::True => todo.push(Step::Check(then_branch, polarity)),
                            LBool::False => todo.push(Step::Check(else_branch, polarity)),
                            LBool::Undef => result = false,
                        }
                    }
                }
                _ => {
                    result = match self.get_enode_eq_to(context, expr) {
                        Some(node)
                            if context.m.is_bool(context.node(node).owner)
                                && context.is_relevant(context.node(node).owner) =>
                        {
                            self.is_assigned(context, context.node(node).owner, polarity)?
                        }
                        _ => false,
                    };
                }
            }
        }
        self.todo = todo;
        Ok(result)
    }

    fn is_assigned(&self, context: &Context, expr: Expr, is_true: bool) -> Result<bool, SmtError> {
        let value = if context.is_b_internalized(expr) {
            context.get_bool_var_assignment(context.get_bool_var(expr)?)
        } else {
            LBool::Undef
        };
        Ok(value != LBool::Undef && is_true == (value == LBool::True))
    }

    fn get_enode_eq_to(&mut self, context: &Context, mut expr: Expr) -> Option<EnodeId> {
        let m = &context.m;
        self.frames.clear();
        self.args.clear();
        loop {
            let mut result = if m.kinds[expr as usize] == KIND_VAR {
                let index = m.values[expr as usize] as usize;
                self.bindings.iter().nth_back(index).copied()
            } else if let Some(existing) = context.get_enode(expr)
                && context.is_relevant(expr)
            {
                Some(existing)
            } else if m.kinds[expr as usize] != KIND_APP || m.get_num_args(expr) == 0 {
                None
            } else if self.enode_stamps.get(expr as usize) == Some(&self.stamp) {
                self.enode_results[expr as usize]
            } else {
                self.frames.push((expr, self.args.len()));
                expr = m.get_arg(expr, 0);
                continue;
            };

            loop {
                let Some(&(parent, start)) = self.frames.last() else {
                    return result;
                };
                if let Some(node) = result {
                    self.args.push(node);
                    let next = self.args.len() - start;
                    if next < m.get_num_args(parent) {
                        expr = m.get_arg(parent, next);
                        break;
                    }
                    result = context
                        .find_congruent(m.decls[parent as usize], &self.args[start..])
                        .filter(|node| context.is_relevant(context.node(*node).owner));
                }
                self.frames.pop();
                self.args.truncate(start);
                set_at(&mut self.enode_stamps, parent as usize, self.stamp, 0);
                set_at(&mut self.enode_results, parent as usize, result, None);
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct QiQueue {
    pub(super) zero_cost: bool,
    new_entries: Vec<Entry>,
    delayed_entries: Vec<Entry>,
    instantiated_trail: Vec<usize>,
    scopes: Vec<usize>,
    checker: Checker,
    subst: VarSubst,
    instances: HashMap<i32, usize>,
    instance_refs: Vec<Expr>,
    instance_starts: Vec<usize>,
    instance_next: Vec<Option<usize>>,
    binding_owners: Vec<Expr>,
    lemmas: RefVector,
    pub num_instances: u32,
}

impl QiQueue {
    pub fn new(m: &AstManager) -> QiQueue {
        QiQueue {
            zero_cost: false,
            new_entries: Vec::new(),
            delayed_entries: Vec::new(),
            instantiated_trail: Vec::new(),
            scopes: Vec::new(),
            checker: Checker::default(),
            subst: VarSubst::new(m, true),
            instances: HashMap::new(),
            instance_refs: Vec::new(),
            instance_starts: Vec::new(),
            instance_next: Vec::new(),
            binding_owners: Vec::new(),
            lemmas: RefVector::new(),
            num_instances: 0,
        }
    }

    fn get_instance(
        &mut self,
        m: &mut AstManager,
        quantifier: Expr,
        bindings: &[Expr],
    ) -> Result<Expr, SmtError> {
        let mut hash = quantifier;
        for binding in bindings {
            hash = hash
                .wrapping_mul(0x9e37_79b1_u32 as i32)
                .wrapping_add(*binding);
        }
        let last = self.instances.get(&hash).copied();
        let mut entry = last;
        while let Some(current) = entry {
            let start = self.instance_starts[current];
            let refs = &self.instance_refs;
            let mut is_same = refs[start] == quantifier;
            let mut index = 0;
            while index < bindings.len() && is_same {
                is_same = refs[start + 1 + index] == bindings[index];
                index += 1;
            }
            if is_same {
                return Ok(refs[start + 1 + bindings.len()]);
            }
            entry = self.instance_next[current];
        }
        let body = m.get_quantifier(quantifier)?.body;
        let instance = self.subst.apply(m, body, bindings)?;
        self.instances.insert(hash, self.instance_starts.len());
        self.instance_starts.push(self.instance_refs.len());
        self.instance_next.push(last);
        m.inc_ref(quantifier);
        self.instance_refs.push(quantifier);
        for binding in bindings {
            m.inc_ref(*binding);
            self.instance_refs.push(*binding);
        }
        self.instance_refs.push(instance);
        Ok(instance)
    }

    pub fn get_num_entries(&self) -> usize {
        self.new_entries.len() + self.delayed_entries.len()
    }

    pub fn has_work(&self) -> bool {
        !self.new_entries.is_empty()
    }

    pub fn insert(
        &mut self,
        m: &AstManager,
        quantifier: Expr,
        bindings: Vec<EnodeId>,
        generation: u32,
    ) -> Result<(), SmtError> {
        let weight = m.get_quantifier(quantifier)?.weight;
        self.new_entries.push(Entry {
            quantifier,
            bindings,
            cost: if self.zero_cost {
                0.0
            } else {
                f64::from(weight) + f64::from(generation)
            },
            generation,
            is_instantiated: false,
        });
        Ok(())
    }

    pub fn push(&mut self) {
        self.scopes.push(self.delayed_entries.len());
        self.scopes.push(self.instantiated_trail.len());
        self.scopes.push(self.lemmas.len());
    }

    pub fn pop(&mut self, m: &mut AstManager, num_scopes: u32) -> Result<(), SmtError> {
        let offset = self.scopes.len() - num_scopes as usize * 3;
        let delayed_limit = self.scopes[offset];
        let trail_limit = self.scopes[offset + 1];
        for index in trail_limit..self.instantiated_trail.len() {
            let entry = self.instantiated_trail[index];
            self.delayed_entries[entry].is_instantiated = false;
        }
        self.instantiated_trail.truncate(trail_limit);
        self.delayed_entries.truncate(delayed_limit);
        self.lemmas.shrink(m, self.scopes[offset + 2])?;
        self.new_entries = Vec::new();
        self.scopes.truncate(offset);
        Ok(())
    }

    pub fn init_search_eh(&mut self, m: &mut AstManager) -> Result<(), SmtError> {
        for expr in mem::take(&mut self.instance_refs) {
            m.dec_ref(expr)?;
        }
        self.instance_starts = Vec::new();
        self.instance_next = Vec::new();
        self.instances.clear();
        self.new_entries = Vec::new();
        Ok(())
    }
}

impl Context {
    fn qi_queue_checker(
        &mut self,
        quantifier: Expr,
        bindings: &[EnodeId],
        is_sat: bool,
    ) -> Result<bool, SmtError> {
        let body = self.m.get_quantifier(quantifier)?.body;
        let mut checker = mem::take(&mut self.qmanager.qi_queue.checker);
        let result = if is_sat {
            checker.is_sat(self, body, bindings)
        } else {
            checker.is_unsat(self, body, bindings)
        };
        self.qmanager.qi_queue.checker = checker;
        result
    }

    pub fn qi_queue_instantiate(&mut self) -> Result<(), SmtError> {
        let entries = mem::take(&mut self.qmanager.qi_queue.new_entries);
        let mut since_last_check = 0;
        for entry in entries {
            if entry.cost <= EAGER_COST_THRESHOLD
                || self.qi_queue_checker(entry.quantifier, &entry.bindings, false)?
            {
                self.qi_queue_instantiate_entry(&entry)?;
            } else {
                self.qmanager.qi_queue.delayed_entries.push(entry);
            }
            let since = since_last_check;
            since_last_check += 1;
            if since > 100 {
                if self.check_canceled() {
                    break;
                }
                since_last_check = 0;
            }
        }
        Ok(())
    }

    fn qi_queue_instantiate_entry(&mut self, entry: &Entry) -> Result<(), SmtError> {
        if self.is_inconsistent() {
            return Ok(());
        }
        if self.qi_queue_checker(entry.quantifier, &entry.bindings, true)? {
            return Ok(());
        }
        let mut owners = mem::take(&mut self.qmanager.qi_queue.binding_owners);
        owners.clear();
        for binding in &entry.bindings {
            owners.push(self.node(*binding).owner);
        }
        let substituted =
            self.qmanager
                .qi_queue
                .get_instance(&mut self.m, entry.quantifier, &owners);
        self.qmanager.qi_queue.binding_owners = owners;
        let substituted = substituted?;
        self.m.inc_ref(substituted);
        let instance = self.rewriter.rewrite(&mut self.m, substituted)?;
        if instance != self.m.true_expr {
            let negated = self.m.mk_not(entry.quantifier)?;
            let mut disjuncts = vec![negated];
            if self.m.get_op(instance) == OP_OR {
                self.m.push_args(instance, &mut disjuncts);
            } else if instance != self.m.false_expr {
                disjuncts.push(instance);
            }
            let lemma = self.m.mk_or(&disjuncts)?;
            self.qmanager.qi_queue.lemmas.push(&mut self.m, lemma);
            self.qmanager.qi_queue.num_instances += 1;
            let new_generation = (entry.generation + 1).max(entry.cost as u32);
            self.internalize_assertion(lemma, new_generation)?;
        }
        self.m.dec_ref(instance)?;
        self.m.dec_ref(substituted)
    }

    pub fn qi_queue_final_check_eh(&mut self) -> Result<bool, SmtError> {
        let mut result = true;
        let mut index = 0;
        while index < self.qmanager.qi_queue.delayed_entries.len() {
            let entry = &self.qmanager.qi_queue.delayed_entries[index];
            if entry.is_instantiated || entry.cost > LAZY_COST_THRESHOLD {
                index += 1;
                continue;
            }
            let entry = entry.clone();
            result = false;
            self.qmanager.qi_queue.instantiated_trail.push(index);
            if !self.is_inconsistent() {
                self.qmanager.qi_queue.delayed_entries[index].is_instantiated = true;
            }
            self.qi_queue_instantiate_entry(&entry)?;
            if self.check_canceled() {
                break;
            }
            index += 1;
        }
        Ok(result)
    }
}
