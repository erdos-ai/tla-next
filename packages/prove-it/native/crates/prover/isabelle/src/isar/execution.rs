//! The structured proofs of tlapm's checking theories. After Isabelle2025's
//! Pure/Isar/proof.ML (proof, next_block, refine_goals, local_qed) and
//! Pure/assumption.ML (assume_export). Copyright (c) 1986-2025 University of
//! Cambridge, Technische Universitaet Muenchen, and contributors, see LICENSE.

mod cases;
mod obtain;

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::binds::BindContext;
use super::method::{
    ProofContext, ProofText, finish_proof, get_facts, initial_proof, local_context, norm_hhf_tac,
    parse_by, parse_proof_text, terminal_proof,
};
use super::proof::{init_prop, insert_tac};
use super::structured::{
    Calculation, ChainKind, ClaimKind, FactRef, Proof, ProofBlock, Step, check_ml_command,
};
use crate::error::{Res, error_exn};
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

enum Export {
    Assume(Term),
    Fix(Name),
    Obtain(obtain::Obtained),
    Define(super::local_defs::Definition),
}

fn protect_premise(rule: &Thm, index: i32) -> Res<Thm> {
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
        index,
        rule,
    )?;
    result(&states, "Failed to protect premise")
}

fn export_goal(shown: &Thm, exports: &[Export]) -> Res<Thm> {
    let mut rule = norm_hhf(shown)?;
    for index in (1..=nprems(&rule) as i32).rev() {
        rule = protect_premise(&rule, index)?;
    }
    for export in exports.iter().rev() {
        rule = match export {
            Export::Assume(prop) => protect_premise(&implies_intr(prop, &rule)?, 1)?,
            Export::Fix(name) => {
                crate::pure::thm::generalize(std::slice::from_ref(name), rule.maxidx + 1, &rule)?
            }
            Export::Obtain(obtained) => obtained.export(&rule)?,
            Export::Define(definition) => definition.export(&rule)?,
        };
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

fn refine(state: Thm, shown: &Thm, exports: &[Export]) -> Res<Thm> {
    let rule = export_goal(shown, exports)?;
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
    considered: Vec<(Thm, Vec<String>)>,
    cases: Vec<(String, Term)>,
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
            considered: Vec::new(),
            cases: Vec::new(),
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

    fn note_groups(&mut self, groups: &[(Option<String>, usize)], facts: Vec<Thm>) -> Res<()> {
        let mut rest = facts.as_slice();
        for (name, count) in groups {
            let (group, next) = rest
                .split_at_checked(*count)
                .ok_or_else(|| error_exn("Missing local fact"))?;
            if let Some(name) = name {
                self.named.insert(name.clone(), group.to_vec());
            }
            rest = next;
        }
        if !rest.is_empty() {
            return Err(error_exn("Missing local fact group"));
        }
        self.note(&None, facts);
        Ok(())
    }

    fn current_facts(&self) -> Res<Vec<Thm>> {
        self.named
            .get("this")
            .cloned()
            .ok_or_else(|| error_exn("No current facts available"))
    }

    fn facts(&self, refs: &[FactRef]) -> Res<Vec<Thm>> {
        let context = local_context(&self.base, &self.binds, &self.named, &self.local_facts);
        get_facts(&context, refs)
    }

    fn enter_goal(
        &mut self,
        prop: &Term,
        joint: bool,
        chained: &[Thm],
        using: &[FactRef],
    ) -> Res<(Rc<ProofContext>, Vec<Thm>, Thm)> {
        self.named.remove("this");
        if joint {
            self.binds.binds.remove(&("thesis".into(), 0));
        } else {
            self.binds.bind_goal(prop)?;
        }
        let context = local_context(&self.base, &self.binds, &self.named, &self.local_facts);
        let mut facts = chained.to_vec();
        facts.extend(get_facts(&context, using)?);
        let goal = init_prop(prop)?;
        Ok((
            context,
            facts,
            if joint {
                super::conjunction::prepare(goal, prop)?
            } else {
                goal
            },
        ))
    }

    fn claim(&self, prop: &Term, proof: &Proof, chained: &[Thm], using: &[FactRef]) -> Res<Thm> {
        self.claim_with_insert(prop, proof, chained, using, &[], false)
    }

    fn claim_with_insert(
        &self,
        prop: &Term,
        proof: &Proof,
        chained: &[Thm],
        using: &[FactRef],
        inserted: &[Thm],
        joint: bool,
    ) -> Res<Thm> {
        let _depth = check_stack()?;
        let mut inner = self.clone();
        let (context, facts, goal) = inner.enter_goal(prop, joint, chained, using)?;
        let goal = if inserted.is_empty() {
            goal
        } else {
            result(
                &insert_tac(inserted, 1)?(goal)?,
                "Failed to insert elimination premises",
            )?
        };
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
        let initial = block.initial.as_deref().map(parse_proof_text).transpose()?;
        let states = match &initial {
            Some(text) => initial_proof(context, &text.initial, facts, goal)?,
            None => {
                let insert = (1..=nprems(&goal) as i32)
                    .rev()
                    .map(|i| insert_tac(facts, i))
                    .collect::<Res<Vec<_>>>()?;
                every(insert)(goal)?
            }
        };
        let mut state = result(&states, "Failed to apply initial proof method")?;
        let cases =
            self.method_cases(context, initial.as_ref().map(|text| &text.initial), facts)?;
        for case in &block.cases {
            let mut inner = self.clone();
            inner.cases.extend_from_slice(&cases);
            let mut assumptions = Vec::new();
            let mut exports = Vec::new();
            let mut chain = false;
            let mut calculation: Option<Vec<Thm>> = None;
            for step in case {
                let chained = if chain {
                    match step {
                        Step::Claim {
                            kind: ClaimKind::Have | ClaimKind::Show,
                            ..
                        }
                        | Step::Consider { .. }
                        | Step::Obtain { .. } => {
                            chain = false;
                            inner.current_facts()?
                        }
                        Step::Calculate(Calculation::Also | Calculation::Moreover, _)
                        | Step::MlCommand(_) => Vec::new(),
                        _ => {
                            return Err(error_exn(
                                "Illegal application of proof command in chain mode",
                            ));
                        }
                    }
                } else if matches!(
                    step,
                    Step::Claim {
                        kind: ClaimKind::Hence | ClaimKind::Thus,
                        ..
                    }
                ) {
                    inner.current_facts()?
                } else {
                    Vec::new()
                };
                match step {
                    Step::Case {
                        name,
                        binding,
                        parameters,
                    } => {
                        inner.open_case(
                            name,
                            binding.as_deref(),
                            parameters,
                            &mut assumptions,
                            &mut exports,
                        )?;
                    }
                    Step::Fix(fixes) => {
                        inner.binds.add_fixes(fixes)?;
                        exports.extend(
                            fixes
                                .iter()
                                .map(|(name, _)| Export::Fix(name.as_str().into())),
                        );
                        inner.named.remove("this");
                    }
                    Step::Obtain {
                        clause,
                        using,
                        proof,
                    } => {
                        exports.push(Export::Obtain(
                            inner.obtain(clause, &chained, using, proof)?,
                        ));
                    }
                    Step::Consider {
                        clauses,
                        using,
                        proof,
                    } => {
                        inner.consider(clauses, &chained, using, proof)?;
                    }
                    Step::MlCommand(command) => check_ml_command(command)?,
                    Step::Sorry => {
                        return Err(error_exn(
                            "Illegal application of proof command in \"state\" mode",
                        ));
                    }
                    Step::Chain(kind, refs) => {
                        let mut facts = inner.facts(refs)?;
                        if *kind != ChainKind::From {
                            facts.extend(inner.current_facts()?);
                        }
                        inner.named.insert("this".into(), facts);
                        chain = true;
                    }
                    Step::Note(groups) => {
                        let groups = groups
                            .iter()
                            .map(|(name, refs)| Ok((name, inner.facts(refs)?)))
                            .collect::<Res<Vec<_>>>()?;
                        let mut all = Vec::new();
                        for (name, facts) in groups {
                            if let Some(name) = name {
                                inner.named.insert(name.clone(), facts.clone());
                            }
                            all.extend(facts);
                        }
                        inner.note(&None, all);
                    }
                    Step::Calculate(kind, refs) => {
                        let facts = inner.current_facts()?;
                        let final_step =
                            matches!(kind, Calculation::Finally | Calculation::Ultimately);
                        let accumulated = match calculation.take() {
                            Some(mut previous) => {
                                previous.extend(facts);
                                if matches!(kind, Calculation::Also | Calculation::Finally) {
                                    super::calculation::combine(
                                        &previous,
                                        if refs.is_empty() {
                                            None
                                        } else {
                                            Some(inner.facts(refs)?)
                                        },
                                    )?
                                } else {
                                    previous
                                }
                            }
                            None if final_step => return Err(error_exn("No calculation yet")),
                            None if !refs.is_empty() => {
                                return Err(error_exn(
                                    "Initial calculation -- no rules to be given",
                                ));
                            }
                            None => facts,
                        };
                        if final_step {
                            inner.named.remove("calculation");
                            inner.named.insert("this".into(), accumulated);
                            chain = true;
                        } else {
                            inner
                                .named
                                .insert("calculation".into(), accumulated.clone());
                            calculation = Some(accumulated);
                        }
                    }
                    Step::Define {
                        variable,
                        name,
                        equation,
                    } => {
                        let (def, fact) = super::local_defs::Definition::read(
                            &mut inner.binds,
                            variable,
                            equation,
                        )?;
                        inner.note(
                            &Some(name.clone().unwrap_or_else(|| format!("{variable}_def"))),
                            vec![fact],
                        );
                        exports.push(Export::Define(def));
                    }
                    Step::Let { pattern, term } => {
                        let bound = inner.binds.let_bind(pattern, term)?;
                        inner.binds.declare_term(&bound);
                        inner.named.remove("this");
                    }
                    Step::Assume { groups, props } => {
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
                        exports.extend(props.iter().cloned().map(Export::Assume));
                        assumptions.extend(props);
                        inner.note_groups(groups, facts)?;
                    }
                    Step::Claim {
                        kind,
                        groups,
                        props,
                        using,
                        proof,
                    } => {
                        let outer_tfrees = inner.binds.fixed_tfrees();
                        let (props, explicit) = inner.binds.read_stated_props(props)?;
                        for prop in &props {
                            inner.binds.declare_term(prop);
                        }
                        let joint = props.len() > 1;
                        let claim = super::conjunction::statement(groups, &props)?;
                        let shown =
                            inner.claim_with_insert(&claim, proof, &chained, using, &[], joint)?;
                        let shown = if joint {
                            super::conjunction::results(shown, groups)?
                        } else {
                            vec![shown]
                        };
                        let mut results = Vec::new();
                        for fact in shown {
                            let fact = export_local_claim(&outer_tfrees, &assumptions, fact)?;
                            if matches!(kind, ClaimKind::Show | ClaimKind::Thus) {
                                state = refine(state, &fact, &exports)?;
                            }
                            results.push(fact);
                        }
                        if let Some(last) = props.last() {
                            inner.binds.bind_fact(last, &explicit)?;
                        }
                        inner.note_groups(groups, results)?;
                    }
                }
            }
            if chain {
                return Err(error_exn("Illegal end of proof block in chain mode"));
            }
        }
        let states = match &block.terminal {
            Some(method) => terminal_proof(context, &parse_proof_text(method)?, &[], state)?,
            None => finish_proof(state)?,
        };
        result(&states, "Failed to finish proof")
    }
}

/// The proved statement, with the hypotheses it depends on.
pub fn prove(
    context: &Rc<ProofContext>,
    binds: &BindContext,
    named: &HashMap<String, Vec<Thm>>,
    prop: &Term,
    using: &[FactRef],
    proof: &Proof,
) -> Res<Thm> {
    Context::new(context, binds, named).claim(prop, proof, &[], using)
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
        Context::new(context, binds, named).enter_goal(prop, false, &[], using)?;
    seq_head(&terminal_proof(&methods, text, &facts, goal)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::statement::{read_checking_statement, theory_scope};
    use crate::isar::structured::parse_checking_theory;
    use crate::tla::{context::load_proof_context, logic::load_logic};

    #[test]
    fn retrieves_literal_facts_only_when_the_proposition_is_unambiguous() {
        use prove_decide::{Limits, Verdict};
        for (body, expected) in [
            (
                r#"note h = \<open>x = y\<close>[symmetric] show ?thesis using h ."#,
                Verdict::Unsat,
            ),
            (
                r#"show ?thesis by (rule \<open>x = y\<close>[symmetric])"#,
                Verdict::Unsat,
            ),
            (
                r#"from \<open>_ = y\<close> show ?thesis by (rule sym)"#,
                Verdict::Unsat,
            ),
            (
                r#"from \<open>x = _\<close> show ?thesis by (rule sym)"#,
                Verdict::Unknown,
            ),
            (
                r#"from \<open>z = y\<close> show ?thesis by (rule sym)"#,
                Verdict::Unknown,
            ),
        ] {
            let theory = format!(
                r#"theory Literal imports Constant Zenon begin
                lemma l: fixes x y z assumes a: "x = y" assumes b: "x = z" shows "y = x"
                proof - {body} qed end"#
            );
            let result = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, expected, "{body}");
        }
    }

    #[test]
    fn qed_uses_its_method_on_the_remaining_goals() {
        use prove_decide::{Limits, Verdict};
        for (method, expected) in [
            ("(rule refl)", Verdict::Unsat),
            ("(rule conjI)", Verdict::Unknown),
            ("(rule local)", Verdict::Unknown),
        ] {
            let theory = format!(
                r#"theory Qed imports Constant Zenon begin
                lemma test: "TRUE & (x = x)" proof (rule conjI)
                    have local: "x = x" by (rule refl)
                    show "TRUE" by simp
                qed {method} end"#
            );
            let result = crate::decide(&theory, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(result.verdict, expected, "{method}");
        }
    }

    fn check_steps(statement: &str, proof: &str) -> Res<Thm> {
        let theory = parse_checking_theory(&format!(
            "theory Steps imports Constant Zenon begin lemma g: {statement} {proof} end"
        ))?;
        let [crate::isar::structured::TheoryCommand::Lemma(lemma)] = &theory.commands[..] else {
            panic!("one lemma");
        };
        let scope = Rc::new(theory_scope(&load_logic(), "Steps", &[])?);
        let (statement, binds, named) = read_checking_statement(scope, lemma)?;
        let result = prove(
            &load_proof_context()?,
            &binds,
            &named,
            &statement.conclusion,
            &lemma.using,
            &lemma.proof,
        )?;
        assert!(aconv(&result.prop, &statement.conclusion));
        assert!(result.tpairs.is_empty());
        assert!(
            result
                .hyps
                .iter()
                .all(|h| statement.assumptions.iter().any(|p| aconv(h, p)))
        );
        Ok(result)
    }

    #[test]
    fn executes_chains_and_grouped_facts() {
        let goal = r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q""#;
        for proof in [
            r#"proof - note u = p and v = q from u have P . hence P . with v have "P & Q" by auto then show ?thesis . qed"#,
            r#"proof - note q with p show ?thesis by (rule conjI) qed"#,
            r#"proof - note p moreover note q ultimately show ?thesis by (rule conjI) qed"#,
            r#"proof - have a: P and b: Q using p q by auto from a b show ?thesis by (rule conjI) qed"#,
            r#"proof - have a: P "Q" and b: "Q" proof - show P using p . show Q using q . show Q using q . qed from a show ?thesis by (rule conjI) qed"#,
            r#"proof show P using p . show Q using q . qed"#,
        ] {
            check_steps(goal, proof).unwrap_or_else(|e| panic!("{proof}: {e:?}"));
        }
        check_steps(
            r#"assumes hyp: "isBool(x)" shows "(x = TRUE) \<or> (x = FALSE)""#,
            r#"proof -
                 from hyp have "boolify(x) = x" by (unfold isBool_def)
                 hence bx: "boolify(x) \<equiv> x" by (rule eq_reflection)
                 from boolifyTrueFalse[of x] show ?thesis by (unfold bx)
               qed"#,
        )
        .unwrap();
        for proof in [
            r#"proof - hence P . show ?thesis by auto qed"#,
            r#"proof - from p thus P . show ?thesis by auto qed"#,
            r#"proof - note p ultimately show ?thesis by auto qed"#,
            r#"proof - note p moreover next note q ultimately show ?thesis by auto qed"#,
            r#"proof - have a: P and b: FALSE using p q by auto show ?thesis by auto qed"#,
            r#"proof - note hidden = p next from hidden q show ?thesis by auto qed"#,
        ] {
            assert!(check_steps(goal, proof).is_err(), "{proof}");
        }
    }

    #[test]
    fn composes_calculations_and_rejects_vacuous_steps() {
        let goal =
            r#"fixes a b c d assumes ab: "a = b" and bc: "b = c" and cd: "c = d" shows "a = d""#;
        for proof in [
            r#"proof - from ab have "a = b" . also from bc have "... = c" . also (trans) from cd have "\<dots> = d" . finally show ?thesis . qed"#,
            r#"proof - note ab also from bc have "b = c" . also from cd have "c = d" . finally (trans) show ?thesis . qed"#,
        ] {
            check_steps(goal, proof).unwrap_or_else(|e| panic!("{proof}: {e:?}"));
        }
        check_steps(
            r#"fixes a b assumes h: "a = b = FALSE" and l: "a <= b" shows "a < b""#,
            "proof - note h also note l finally show ?thesis . qed",
        )
        .unwrap();
        for proof in [
            r#"proof - note ab finally show ?thesis . qed"#,
            r#"proof - note ab also (trans) note cd finally show ?thesis . qed"#,
            r#"proof - note ab also note cd finally show ?thesis . qed"#,
            r#"proof - note ab also have "b = b" .. finally have "a = b" . show ?thesis using ab bc cd by auto qed"#,
        ] {
            assert!(check_steps(goal, proof).is_err(), "{proof}");
        }
    }

    #[test]
    fn discharges_local_definitions_on_export() {
        let goal = r#"fixes P assumes p: "P" shows "P""#;
        check_steps(
            goal,
            r#"proof -
          define q where "q \<equiv> P" (is "_ \<equiv> ?v")
          define r where e: "r = q"
          let "?x" = ?v
          have "?x" using p .
          hence r by (simp add: q_def e)
          thus r .
        qed"#,
        )
        .unwrap();
        for proof in [
            r#"proof - define q where "q == ~q" show P using p . qed"#,
            r#"proof - define q where "P == TRUE" show P using p . qed"#,
            r#"proof - define P where "P == FALSE" show P using p . qed"#,
            r#"proof - define q where "q == FALSE" next show P using q_def . qed"#,
        ] {
            assert!(check_steps(goal, proof).is_err(), "{proof}");
        }
        assert!(
            check_steps(
                r#"fixes P shows "P""#,
                r#"proof - define q where "q == TRUE" show q by (simp add: q_def) qed"#
            )
            .is_err()
        );
        check_steps(r#"fixes x shows "x = x""#, "..").unwrap();
        assert!(check_steps("shows FALSE", "proof show FALSE by auto qed").is_err());
    }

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
            let [crate::isar::structured::TheoryCommand::Lemma(lemma)] = &theory.commands[..]
            else {
                panic!("one lemma");
            };
            let (statement, binds, named) = read_checking_statement(scope.clone(), lemma).unwrap();
            let result = prove(
                &context,
                &binds,
                &named,
                &statement.conclusion,
                &lemma.using,
                &lemma.proof,
            );
            match result {
                Ok(thm) => {
                    assert!(succeeds, "{body}");
                    assert!(aconv(&thm.prop, &statement.conclusion));
                    assert!(thm.hyps.iter().all(|h| aconv(h, &statement.assumptions[0])));
                }
                Err(crate::error::Error::Isabelle(_, _)) => assert!(!succeeds, "{body}"),
                Err(other) => panic!("{body}: {other:?}"),
            }
        }
    }
}
