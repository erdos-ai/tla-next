//! The structured proofs of tlapm's checking theories. After Isabelle2025's
//! Pure/Isar/proof.ML (proof, next_block, refine_goals, local_qed) and
//! Pure/assumption.ML (assume_export). Copyright (c) 1986-2025 University of
//! Cambridge, Technische Universitaet Muenchen, and contributors, see LICENSE.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::binds::BindContext;
use super::method::{
    ProofContext, ProofText, finish_proof, initial_proof, local_context, norm_hhf_tac, parse_by,
    parse_proof_text, resolve_fact, terminal_proof,
};
use super::proof::{init_prop, insert_tac};
use super::structured::{ClaimKind, FactRef, Proof, ProofBlock, Step, check_ml_command};
use crate::error::{Error, Res, error_exn};
use crate::pure::drule::{protect_d, protect_i, zero_var_indexes};
use crate::pure::goal::conclude;
use crate::pure::interrupt::check_stack;
use crate::pure::logic::{is_protected, strip_assums_concl};
use crate::pure::seq::{Seq, maps_seq, seq_head};
use crate::pure::simplifier::norm_hhf;
use crate::pure::tactic::{eresolve_tac, resolve_tac};
use crate::pure::tactical::{
    GoalTactic, all_tac, every, first_goal_tac, subgoal, then_goal, then_tac,
};
use crate::pure::term::{Name, Term, Typ, TypNode, aconv, fold_atyps, fold_types};
use crate::pure::thm::{
    ComposeFlags, ComposeRule, Thm, assume, bicompose, generalize_types_and_terms, implies_intr,
    incr_indexes_thm, nprems,
};

fn collect_term_tfrees(term: &Term, names: &mut HashSet<Name>) {
    fold_types(
        &mut |ty: &Typ, ()| {
            fold_atyps(
                &mut |atom, ()| {
                    if let TypNode::TFree { name, .. } = &**atom {
                        names.insert(name.clone());
                    }
                },
                ty,
                (),
            );
        },
        term,
        (),
    );
}

fn export_local_claim(outer_tfrees: &HashSet<Name>, assumptions: &[Term], shown: Thm) -> Res<Thm> {
    let shown = norm_hhf(&shown)?;
    let mut fixed = outer_tfrees.clone();
    for term in assumptions.iter().chain(shown.hyps.iter()) {
        collect_term_tfrees(term, &mut fixed);
    }
    let mut introduced = Vec::new();
    fold_types(
        &mut |ty: &Typ, ()| {
            fold_atyps(
                &mut |atom, ()| {
                    if let TypNode::TFree { name, .. } = &**atom
                        && !fixed.contains(name)
                        && !introduced.contains(name)
                    {
                        introduced.push(name.clone());
                    }
                },
                ty,
                (),
            );
        },
        &shown.prop,
        (),
    );
    if introduced.is_empty() {
        return Ok(shown);
    }
    zero_var_indexes(&generalize_types_and_terms(
        &introduced,
        &[],
        shown.maxidx + 1,
        &shown,
    )?)
}

fn result(states: &Seq<Thm>, message: &str) -> Res<Thm> {
    seq_head(states)?.ok_or_else(|| error_exn(message))
}

/// Proof.protect_prems and Assumption.export_goal. Each assumption of the case becomes a
/// protected premise, even if the local theorem did not use it.
fn export_goal(shown: &Thm, assumptions: &[Term]) -> Res<Thm> {
    let normalized = norm_hhf(shown)?;
    let mut rule = assumptions
        .iter()
        .rev()
        .try_fold(normalized, |rule, premise| implies_intr(premise, &rule))?;
    for i in (1..=nprems(&rule) as i32).rev() {
        let states = bicompose(
            ComposeFlags {
                flatten: false,
                is_match: false,
                incremented: true,
            },
            ComposeRule {
                is_elim: false,
                rule: incr_indexes_thm(rule.maxidx + 1, &protect_d())?,
                subgoals: 1,
            },
            i,
            &rule,
        )?;
        rule = result(&states, "Failed to protect premise")?;
    }
    Ok(rule)
}

/// Proof.finish_tac discharges protected premises against the selected goal's own assumptions.
fn finish_rule(count: usize, normalize: &GoalTactic) -> GoalTactic {
    if count == 0 {
        return Rc::new(|_| all_tac());
    }
    let rest = finish_rule(count - 1, normalize);
    then_goal(
        normalize.clone(),
        subgoal(move |goal, index| {
            Ok(if is_protected(strip_assums_concl(goal)) {
                then_tac(eresolve_tac(&[protect_i()])(index), rest(index))
            } else {
                rest(index + 1)
            })
        }),
    )
}

fn refine(state: Thm, shown: &Thm, assumptions: &[Term]) -> Res<Thm> {
    let rule = export_goal(shown, assumptions)?;
    let normalize = norm_hhf_tac()?;
    let finish = finish_rule(nprems(&rule), &normalize);
    let tactic = then_goal(then_goal(normalize, resolve_tac(&[rule])), finish);
    result(
        &first_goal_tac(tactic)(state)?,
        "Failed to refine any pending goal",
    )
}

#[derive(Clone)]
struct Context {
    base: Rc<ProofContext>,
    binds: BindContext,
    named: HashMap<String, Vec<Thm>>,
    local_facts: Vec<Thm>,
}

impl Context {
    fn new(
        base: &Rc<ProofContext>,
        binds: &BindContext,
        named: &HashMap<String, Vec<Thm>>,
    ) -> Self {
        Context {
            base: base.clone(),
            binds: binds.clone(),
            named: named.clone(),
            local_facts: named.get("assms").cloned().unwrap_or_default(),
        }
    }

    fn note(&mut self, name: &Option<String>, facts: Vec<Thm>) {
        if let Some(name) = name {
            self.named.insert(name.clone(), facts.clone());
        }
        self.local_facts.extend_from_slice(&facts);
        self.named.insert("this".into(), facts);
    }

    fn enter_goal(
        &mut self,
        prop: &Term,
        chained: &[Thm],
        using: &[FactRef],
    ) -> Res<(Rc<ProofContext>, Vec<Thm>, Thm)> {
        self.named.remove("this");
        self.binds.bind_goal(prop)?;
        let context = local_context(&self.base, &self.binds, &self.named, &self.local_facts);
        let mut facts = chained.to_vec();
        for fact in using {
            facts.extend(resolve_fact(&context, fact)?);
        }
        Ok((context, facts, init_prop(prop)?))
    }

    fn claim(&self, prop: &Term, proof: &Proof, chained: &[Thm], using: &[FactRef]) -> Res<Thm> {
        let _depth = check_stack()?;
        let mut inner = self.clone();
        let (context, facts, goal) = inner.enter_goal(prop, chained, using)?;
        let state = match proof {
            Proof::By { initial, terminal } => {
                let text = parse_by(initial, terminal.as_deref())?;
                result(
                    &terminal_proof(&context, &text, &facts, goal)?,
                    "Failed to finish proof",
                )?
            }
            Proof::Immediate => {
                let this = every(
                    facts
                        .iter()
                        .map(|fact| resolve_tac(std::slice::from_ref(fact))(1))
                        .collect(),
                );
                result(
                    &maps_seq(finish_proof, this(goal)?),
                    "Failed to finish proof",
                )?
            }
            Proof::Block(block) => inner.block(&context, block, &facts, goal)?,
            Proof::Sorry => return Err(error_exn("Cheating requires quick_and_dirty mode!")),
        };
        let theorem = conclude(&state)?;
        if !theorem.tpairs.is_empty() || !aconv(&theorem.prop, prop) {
            return Err(error_exn("Lost goal structure"));
        }
        Ok(theorem)
    }

    fn block(
        &self,
        context: &Rc<ProofContext>,
        block: &ProofBlock,
        facts: &[Thm],
        goal: Thm,
    ) -> Res<Thm> {
        let states = match &block.initial {
            Some(tokens) => {
                initial_proof(context, &parse_proof_text(tokens)?.initial, facts, goal)?
            }
            None => insert_tac(facts, 1)?(goal)?,
        };
        let mut state = result(&states, "Failed to apply initial proof method")?;
        for case in &block.cases {
            let mut inner = self.clone();
            let mut assumptions = Vec::new();
            for step in case {
                match step {
                    Step::MlCommand(command) => check_ml_command(command)?,
                    Step::Sorry => {
                        return Err(error_exn(
                            "Illegal application of proof command in \"state\" mode",
                        ));
                    }
                    Step::Let { pattern, term } => {
                        let bound = inner.binds.let_bind(pattern, term)?;
                        inner.binds.declare_term(&bound);
                        inner.named.remove("this");
                    }
                    Step::Assume { name, props } => {
                        let (props, explicit) = inner.binds.read_stated_props(props)?;
                        let facts = props
                            .iter()
                            .map(|p| norm_hhf(&assume(p.clone())?))
                            .collect::<Res<_>>()?;
                        for prop in &props {
                            inner.binds.declare_term(prop);
                        }
                        if let Some(last) = props.last() {
                            inner.binds.bind_fact(last, &explicit)?;
                        }
                        assumptions.extend(props);
                        inner.note(name, facts);
                    }
                    Step::Claim {
                        kind,
                        name,
                        props,
                        using,
                        proof,
                    } => {
                        let outer_tfrees = inner.binds.fixed_tfrees();
                        let (props, explicit) = inner.binds.read_stated_props(props)?;
                        let [prop] = props.as_slice() else {
                            return Err(Error::Unsupported(
                                "Isabelle's simultaneous local goals".into(),
                            ));
                        };
                        inner.binds.declare_term(prop);
                        let facts = match kind {
                            ClaimKind::Thus => inner
                                .named
                                .get("this")
                                .ok_or_else(|| error_exn("No current facts"))?
                                .clone(),
                            _ => Vec::new(),
                        };
                        let shown = inner.claim(prop, proof, &facts, using)?;
                        let shown = export_local_claim(&outer_tfrees, &assumptions, shown)?;
                        if *kind != ClaimKind::Have {
                            state = refine(state, &shown, &assumptions)?;
                        }
                        inner.binds.bind_fact(prop, &explicit)?;
                        inner.note(name, vec![shown]);
                    }
                }
            }
        }
        result(&finish_proof(state)?, "Failed to finish proof")
    }
}

/// The proved statement, with the hypotheses it depends on.
pub fn prove(
    context: &Rc<ProofContext>,
    binds: &BindContext,
    named: &HashMap<String, Vec<Thm>>,
    prop: &Term,
    proof: &Proof,
) -> Res<Thm> {
    Context::new(context, binds, named).claim(prop, proof, &[], &[])
}

pub(crate) fn terminal_goal(
    context: &Rc<ProofContext>,
    binds: &BindContext,
    named: &HashMap<String, Vec<Thm>>,
    prop: &Term,
    using: &[FactRef],
    text: &ProofText,
) -> Res<Option<Thm>> {
    let (methods, facts, goal) =
        Context::new(context, binds, named).enter_goal(prop, &[], using)?;
    seq_head(&terminal_proof(&methods, text, &facts, goal)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::statement::{read_checking_statement, theory_scope};
    use crate::isar::structured::parse_checking_theory;
    use crate::tla::{context::load_proof_context, logic::load_logic};

    #[test]
    fn scopes_facts_and_refines_only_matching_goals() {
        let context = load_proof_context().unwrap();
        let scope = Rc::new(theory_scope(&load_logic(), "Steps", &[]).unwrap());
        for (body, succeeds) in [
            ("have p: \"P\" using h . thus \"P\" .", true),
            ("next show \"?thesis\" using h .", true),
            ("show \"?this\" using h .", true),
            (
                "have \"P\" (is \"PROP ?this\") using h . show \"PROP ?this\" using h .",
                true,
            ),
            (
                "have \"P\" (is \"PROP ?this\") using h . have \"P\" using h . show \"PROP ?this\" using h .",
                false,
            ),
            (
                "let ?dddot = \"P\" have \"TRUE\" by auto show \"?dddot\" using h .",
                false,
            ),
            ("have \"P = P\" by auto show \"?dddot\" using h .", true),
            (
                "have \"v=v\" by auto have \"v(x)=v(x)\" by auto show \"P\" using h .",
                false,
            ),
            ("assume unused: \"FALSE\" show \"P\" using h .", false),
            ("have p: \"P\" using h . next show \"P\" using p .", false),
            ("have \"P\" using h . show \"P\" using this .", false),
            ("have \"P\" using h .", false),
            ("show \"P\" using h . show \"P\" using h .", false),
            ("show \"P\" sorry", false),
            ("sorry", false),
        ] {
            let theory = parse_checking_theory(&format!(
                "theory Steps imports Constant Zenon begin
                 lemma g: fixes P assumes h: \"P\" shows \"P\" proof - {body} qed end"
            ))
            .unwrap();
            let lemma = &theory.lemmas[0];
            let (statement, binds, named) = read_checking_statement(scope.clone(), lemma).unwrap();
            let result = prove(
                &context,
                &binds,
                &named,
                &statement.conclusion,
                &lemma.proof,
            );
            match result {
                Ok(thm) => {
                    assert!(succeeds, "{body}");
                    assert!(aconv(&thm.prop, &statement.conclusion));
                    assert!(thm.hyps.iter().all(|h| aconv(h, &statement.assumptions[0])));
                }
                Err(Error::Isabelle(_, _)) => assert!(!succeeds, "{body}"),
                Err(other) => panic!("{body}: {other:?}"),
            }
        }
    }
}
