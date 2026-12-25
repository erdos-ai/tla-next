//! Ported from Z3 (src/smt/theory_lra.cpp), MIT license, see z3-license.txt.

use std::collections::HashMap;

use prove_decide::IntSet;
use prove_num::Rational;

use crate::core::ast::{AstManager, Expr};
use crate::core::context::Context;
use crate::core::enode::EnodeId;
use crate::core::literal::{BoolVar, Literal};
use crate::core::ref_vector::RefVector;
use crate::lp::bound_propagator::BoundPropagator;
use crate::lp::explanation::Explanation;
use crate::lp::int_solver::IntSolver;
use crate::lp::lar_solver::{LarSolver, NULL_LPVAR};
use crate::lp::nla_core::NlaCore;

#[derive(Clone, Debug)]
pub struct ApiBound {
    pub bool_var: BoolVar,
    pub th_var: i32,
    pub column: usize,
    pub is_int: bool,
    pub value: Rational,
    pub is_lower: bool,
    pub constraint_true: usize,
    pub constraint_false: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct Scope {
    pub bounds_limit: usize,
    pub asserted_qhead: usize,
    pub asserted_atoms_limit: usize,
    pub num_vars: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct AssertedAtom {
    pub bool_var: BoolVar,
    pub is_true: bool,
}

#[derive(Clone, Debug)]
pub struct TermBound {
    pub constraint: usize,
    pub value: Rational,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TheoryClosure {
    PopUnsupportedTerm,
    PopUnderspecifiedTerm,
    DeleteValue2Var,
    DeleteProcessedEq { first: Expr, second: Expr },
    UnassignedBounds { th_var: usize, saved: i32 },
    PopDelayIneq,
    DelayIneqsQhead { saved: usize },
    TermBound { column: usize, is_lower: bool },
    IsModelInitialized { saved: bool },
    ShrinkAssumeEqCandidates { size: usize },
    AssumeEqHead { saved: usize },
}

pub struct TheoryLra {
    pub(crate) var_enodes: Vec<EnodeId>,
    pub(crate) solver: LarSolver<'static>,
    pub(crate) processed_eqs: IntSet<(Expr, Expr)>,
    pub(crate) restart_pairs: Vec<(EnodeId, EnodeId)>,
    pub(crate) one_var: usize,
    pub(crate) zero_var: usize,
    pub(crate) real_one_var: usize,
    pub(crate) real_zero_var: usize,
    pub(crate) constraint_sources: Vec<Option<Literal>>,
    pub(crate) api_bounds: Vec<ApiBound>,
    pub(crate) bounds: Vec<Vec<usize>>,
    pub(crate) unassigned_bounds: Vec<i32>,
    pub(crate) is_new_def: bool,
    pub(crate) internalize_states: Vec<RefVector>,
    pub(crate) internalize_head: usize,
    pub(crate) scopes: Vec<Scope>,
    pub(crate) value2var: HashMap<(bool, Rational), i32>,
    pub(crate) value2var_trail: Vec<(bool, Rational)>,
    pub(crate) unsupported_terms: Vec<Expr>,
    pub(crate) underspecified_terms: Vec<Expr>,
    pub(crate) nla: Option<NlaCore>,
    pub(crate) asserted_atoms: Vec<AssertedAtom>,
    pub(crate) bounds_trail: Vec<usize>,
    pub(crate) bool_var_to_bound: Vec<Option<usize>>,
    pub(crate) new_bounds: Vec<usize>,
    pub(crate) delay_ineqs: Vec<Expr>,
    pub(crate) bp: BoundPropagator,
    pub(crate) asserted_qhead: usize,
    pub(crate) delay_ineqs_qhead: usize,
    pub(crate) explanation: Explanation,
    pub(crate) core_literals: Vec<Literal>,
    pub(crate) num_conflicts: u32,
    pub(crate) lower_terms: Vec<Option<TermBound>>,
    pub(crate) upper_terms: Vec<Option<TermBound>>,
    pub(crate) term_bounds_trail: Vec<Option<TermBound>>,
    pub(crate) is_model_initialized: bool,
    pub(crate) assume_eq_candidates: Vec<(i32, i32)>,
    pub(crate) assume_eq_head: usize,
    pub(crate) lia: IntSolver,
}

impl TheoryLra {
    /// `new TheoryLra(context)`: the state, whose lp solver reads the context's resource limit.
    pub fn new(m: &mut AstManager) -> TheoryLra {
        let limit = m.limit.clone();
        let mut solver = LarSolver::new(Box::new(move || !limit.inc()));
        let bp = BoundPropagator::new();
        let lia = IntSolver::new(&mut solver);
        TheoryLra {
            var_enodes: Vec::new(),
            solver,
            processed_eqs: IntSet::default(),
            restart_pairs: Vec::new(),
            one_var: NULL_LPVAR,
            zero_var: NULL_LPVAR,
            real_one_var: NULL_LPVAR,
            real_zero_var: NULL_LPVAR,
            constraint_sources: Vec::new(),
            api_bounds: Vec::new(),
            bounds: Vec::new(),
            unassigned_bounds: Vec::new(),
            is_new_def: false,
            internalize_states: Vec::new(),
            internalize_head: 0,
            scopes: Vec::new(),
            value2var: HashMap::new(),
            value2var_trail: Vec::new(),
            unsupported_terms: Vec::new(),
            underspecified_terms: Vec::new(),
            nla: None,
            asserted_atoms: Vec::new(),
            bounds_trail: Vec::new(),
            bool_var_to_bound: Vec::new(),
            new_bounds: Vec::new(),
            delay_ineqs: Vec::new(),
            bp,
            asserted_qhead: 0,
            delay_ineqs_qhead: 0,
            explanation: Explanation::new(),
            core_literals: Vec::new(),
            num_conflicts: 0,
            lower_terms: Vec::new(),
            upper_terms: Vec::new(),
            term_bounds_trail: Vec::new(),
            is_model_initialized: false,
            assume_eq_candidates: Vec::new(),
            assume_eq_head: 0,
            lia,
        }
    }

    pub(crate) fn get_num_vars(&self) -> usize {
        self.var_enodes.len()
    }
}

pub(crate) fn get_lra(theory: &Option<TheoryLra>) -> &TheoryLra {
    match theory {
        Some(theory) => theory,
        None => unreachable!("the theory_* entry points check that setup_context made the theory"),
    }
}

pub(crate) fn get_lra_mut(theory: &mut Option<TheoryLra>) -> &mut TheoryLra {
    match theory {
        Some(theory) => theory,
        None => unreachable!("the theory_* entry points check that setup_context made the theory"),
    }
}

pub(crate) fn set_at<T: Clone>(values: &mut Vec<T>, index: usize, value: T, fill: T) {
    if index >= values.len() {
        values.resize(index + 1, fill);
    }
    values[index] = value;
}

impl Context {
    pub(crate) fn lra(&self) -> &TheoryLra {
        get_lra(&self.theory)
    }

    pub(crate) fn lra_mut(&mut self) -> &mut TheoryLra {
        get_lra_mut(&mut self.theory)
    }

    pub fn theory_get_enode(&self, th_var: i32) -> EnodeId {
        self.lra().var_enodes[th_var as usize]
    }

    pub(crate) fn lra_get_expr(&self, th_var: i32) -> Expr {
        self.node(self.theory_get_enode(th_var)).owner
    }

    pub(crate) fn lra_is_int_expr(&self, expr: Expr) -> bool {
        self.m.is_int(expr)
    }

    pub(crate) fn lra_is_int_var(&self, th_var: i32) -> bool {
        self.lra_is_int_expr(self.lra_get_expr(th_var))
    }

    pub(crate) fn lra_undo_closure(&mut self, closure: TheoryClosure) {
        let Some(theory) = self.theory.as_mut() else {
            return;
        };
        match closure {
            TheoryClosure::PopUnsupportedTerm => {
                theory.unsupported_terms.pop();
            }
            TheoryClosure::PopUnderspecifiedTerm => {
                theory.underspecified_terms.pop();
            }
            TheoryClosure::DeleteValue2Var => {
                if let Some(key) = theory.value2var_trail.pop() {
                    theory.value2var.remove(&key);
                }
            }
            TheoryClosure::DeleteProcessedEq { first, second } => {
                theory.processed_eqs.remove(&(first, second));
            }
            TheoryClosure::UnassignedBounds { th_var, saved } => {
                theory.unassigned_bounds[th_var] = saved;
            }
            TheoryClosure::PopDelayIneq => {
                theory.delay_ineqs.pop();
            }
            TheoryClosure::DelayIneqsQhead { saved } => theory.delay_ineqs_qhead = saved,
            TheoryClosure::TermBound { column, is_lower } => {
                let existing = theory.term_bounds_trail.pop().flatten();
                let terms = if is_lower {
                    &mut theory.lower_terms
                } else {
                    &mut theory.upper_terms
                };
                set_at(terms, column, existing, None);
            }
            TheoryClosure::IsModelInitialized { saved } => theory.is_model_initialized = saved,
            TheoryClosure::ShrinkAssumeEqCandidates { size } => {
                theory.assume_eq_candidates.truncate(size);
            }
            TheoryClosure::AssumeEqHead { saved } => theory.assume_eq_head = saved,
        }
    }
}
