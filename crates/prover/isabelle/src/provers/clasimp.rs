//! Ported from Isabelle2025's Provers/clasimp.ML and the prune_params_tac of Pure/tactic.ML.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use std::rc::Rc;

use crate::error::Res;
use crate::pure::conv::{Conversion, gconv_rule};
use crate::pure::drule::triv_forall_equality;
use crate::pure::goal::select_goal;
use crate::pure::raw_simplifier::{SimpContext, add_simps, empty_simpset};
use crate::pure::rewriter::{RewriteMode, rewrite_cterm, simple_prover};
use crate::pure::simplifier::{asm_full_simp_tac, safe_asm_full_simp_tac};
use crate::pure::tactical::{
    GoalTactic, Tactic, all_goals, all_tac, changed, determ, every, first_goal_tac, or_else_goal,
    primitive, repeat_determ, then_all_new, try_tac,
};
use crate::pure::thm::{Thm, nprems};

use super::classical::{
    ClassicalContext, add_safter, addbefore, clarify_tac, depth_tac, first_best_tac, safe_tac,
    with_claset,
};

/// Blast.depth_tac, the Blast argument of the Clasimp functor.
pub type BlastDepthTac = Rc<dyn Fn(&ClassicalContext, i32) -> Res<GoalTactic>>;

#[derive(Clone)]
pub struct ClasimpContext {
    pub classical: ClassicalContext,
    pub simp: SimpContext,
    pub blast_depth_tac: BlastDepthTac,
}

pub fn addss(context: &ClasimpContext) -> ClassicalContext {
    let simp = context.simp.clone();
    with_claset(
        &context.classical,
        addbefore(
            &context.classical.claset,
            "asm_full_simp_tac",
            Rc::new(move |index| changed(asm_full_simp_tac(&simp)(index))),
        ),
    )
}

fn add_sss(context: &ClasimpContext) -> ClassicalContext {
    let simp = context.simp.clone();
    with_claset(
        &context.classical,
        add_safter(
            &context.classical.claset,
            "safe_asm_full_simp_tac",
            Rc::new(move |index| changed(safe_asm_full_simp_tac(&simp)(index))),
        ),
    )
}

pub fn clarsimp_tac(context: &ClasimpContext) -> GoalTactic {
    then_all_new(
        safe_asm_full_simp_tac(&context.simp),
        clarify_tac(&add_sss(context)),
    )
}

fn prune_params_tac(simp: &SimpContext) -> Res<Tactic> {
    let empty = SimpContext {
        simpset: empty_simpset(),
        ..simp.clone()
    };
    let context = SimpContext {
        simpset: add_simps(&empty, &[triv_forall_equality()])?,
        ..empty
    };
    let convert: Conversion = Rc::new(move |term| {
        rewrite_cterm(
            RewriteMode {
                simprem: true,
                useprem: true,
                mutsimp: true,
            },
            Rc::new(simple_prover),
            &context,
            term,
        )
    });
    Ok(primitive(move |state: Thm| {
        (1..=nprems(&state) as i32).try_fold(state.clone(), |current, index| {
            gconv_rule(&convert, index, &current)
        })
    }))
}

pub fn mk_auto_tac(context: &ClasimpContext, depth: i32, nodup_depth: i32) -> Res<Tactic> {
    let nodup_context = context.clone();
    let main_tac = or_else_goal(
        (context.blast_depth_tac)(&context.classical, depth)?,
        Rc::new(move |index| changed(depth_tac(&addss(&nodup_context), nodup_depth, false)(index))),
    );
    Ok(every(vec![
        // PARALLEL_ALLGOALS simplifies each goal on its own only when no goal has schematic
        // variables, which gives the same result as simplifying them in turn.
        determ(all_goals(asm_full_simp_tac(&context.simp))),
        try_tac(safe_tac(&context.classical)),
        repeat_determ(first_goal_tac(main_tac)),
        try_tac(safe_tac(&add_sss(context))),
        prune_params_tac(&context.simp)?,
    ]))
}

pub fn auto_tac(context: &ClasimpContext) -> Res<Tactic> {
    mk_auto_tac(context, 4, 2)
}

/// force_tac: aims to solve the goal outright, with clarify, the simplifier and best-first search.
pub fn force_tac(context: &ClasimpContext, atomize_rules: &[Thm]) -> Res<GoalTactic> {
    let classical = addss(context);
    let simp = context.simp.clone();
    Ok(select_goal(every(vec![
        clarify_tac(&classical)(1),
        Rc::new(move |state: Thm| {
            if nprems(&state) == 0 {
                all_tac()(state)
            } else {
                asm_full_simp_tac(&simp)(1)(state)
            }
        }),
        all_goals(first_best_tac(&classical, atomize_rules)?),
    ])))
}
