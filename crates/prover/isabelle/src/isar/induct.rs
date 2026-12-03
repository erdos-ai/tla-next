//! Case analysis and set induction from Isabelle's Tools/induct.ML and the rules of Isabelle/TLA+.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use std::rc::Rc;

use super::attributes::instantiate_terms;
use super::inner_syntax::parse_term;
use super::local_defs::{Definition, init_simpset};
use super::method::{ProofContext, norm_hhf_tac, resolve_fact};
use super::proof::insert_tac;
use super::structured::FactRef;
use super::type_check::{CheckMode, PropToCheck, check_terms};
use crate::error::{Res, error_exn};
use crate::pure::conv::{
    Conversion, concl_conv, fconv_rule, gconv_rule, imp_cong_rule, params_conv, prems_conv,
};
use crate::pure::drule::{asm_rl, comp_incr, multi_resolves, swap_prems_eq};
use crate::pure::envir::{empty_envir, empty_tenv};
use crate::pure::goal::select_goal;
use crate::pure::logic::{dest_equals, dest_implies, is_implies, strip_assums_concl, strip_params};
use crate::pure::name::bump_string;
use crate::pure::pattern::matches;
use crate::pure::rewriter::{RewriteMode, instantiate_abc, rewrite_conv};
use crate::pure::seq::{map_seq, maps_seq, single_seq};
use crate::pure::tactic::{match_tac, resolve_tac};
use crate::pure::tactical::{
    GoalTactic, Tactic, determ, first, primitive, then_all_new, then_goal, then_tac, try_tac,
};
use crate::pure::term::{Term, TermNode, aconv, exists_subterm, fastype_of, fold_vars, mk_free};
use crate::pure::thm::{
    Thm, adjust_maxidx, concl_of, incr_indexes_thm, instantiate_envir, major_prem_of, nprems,
    permute_prems, prem_of, prems_of, reflexive, transitive,
};
use crate::pure::types::empty_ty_env;
mod arbitrary;
mod mutual;
use crate::pure::unify::smash_unifiers;
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;
use arbitrary::arbitrary_tac;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Cases,
    Induct,
    Coinduct,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductionTerm {
    pub text: String,
    pub definition: Option<String>,
    pub direct: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuleSpec {
    Facts(Vec<FactRef>),
    Named { key: String, name: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arguments {
    pub kind: Kind,
    pub no_simp: bool,
    pub insts: Vec<Vec<InductionTerm>>,
    pub arbitrary: Vec<Vec<String>>,
    pub taking: Vec<String>,
    pub rule: Option<RuleSpec>,
}

impl Arguments {
    pub(super) fn new(kind: Kind) -> Self {
        Self {
            kind,
            no_simp: false,
            insts: Vec::new(),
            arbitrary: Vec::new(),
            taking: Vec::new(),
            rule: None,
        }
    }

    pub(super) fn explicit_rule(&self, context: &ProofContext) -> Res<Option<(Thm, Vec<usize>)>> {
        let Some(reference) = &self.rule else {
            return Ok(None);
        };
        let rule = match reference {
            RuleSpec::Facts(refs) => {
                let mut rules = Vec::new();
                for reference in refs {
                    rules.extend(resolve_fact(context, reference)?);
                }
                match rules.as_slice() {
                    [rule] => (rule.clone(), vec![0]),
                    [] => return Err(error_exn("Expected a rule")),
                    _ if self.kind == Kind::Induct => {
                        (mutual::rule(&rules)?, vec![rules[0].consumes; rules.len()])
                    }
                    _ => return Err(error_exn("Expected a single rule")),
                }
            }
            RuleSpec::Named { key, name } => {
                let scope = &context.bind_context.scope;
                let canonical = scope
                    .const_names
                    .get(name.as_str())
                    .map_or(name.as_str(), |n| n.as_ref());
                let rule = ["Tuples.Seq", "Integers.Int", "Integers.Nat"]
                    .iter()
                    .zip(self.kind.registered())
                    .find(|(n, _)| key != "type" && **n == canonical)
                    .ok_or_else(|| error_exn(format!("No rule for {key} {name}")))?
                    .1;
                (get_fact(&load_logic(), rule)?, vec![0])
            }
        };
        Ok(Some(rule))
    }
}

impl Kind {
    fn registered(self) -> &'static [&'static str] {
        match self {
            Self::Cases => &["Tuples.seqCases", "Integers.intCases", "Integers.natCases"],
            Self::Induct => &[
                "Tuples.seqInduct",
                "Integers.intInductE",
                "Integers.natInductE",
            ],
            Self::Coinduct => &[],
        }
    }
}

fn variables(term: &Term, count: usize, right: bool) -> Res<Vec<Term>> {
    let mut vars = fold_vars(
        &mut |var, mut vars: Vec<Term>| {
            vars.retain(|prev| !aconv(var, prev));
            vars.push(var.clone());
            vars
        },
        term,
        Vec::new(),
    );
    let skip = vars
        .len()
        .checked_sub(count)
        .ok_or_else(|| error_exn("Rule has fewer variables than instantiations given"))?;
    if right {
        Ok(vars.split_off(skip))
    } else {
        vars.truncate(count);
        Ok(vars)
    }
}

fn elim_rule(rule: &Thm) -> bool {
    let concl = concl_of(rule);
    let body = concl
        .dest_app()
        .filter(|(head, _)| head.is_const_named("PredicateLogic.Trueprop"))
        .map_or(concl, |(_, body)| body);
    body.is_var()
        && prems_of(rule)
            .iter()
            .any(|prem| aconv(concl, strip_assums_concl(prem)))
}

fn rewrite(rules: &[Thm]) -> Res<Conversion> {
    Ok(rewrite_conv(
        RewriteMode {
            simprem: true,
            useprem: false,
            mutsimp: false,
        },
        Rc::new(|_, _| Ok(None)),
        init_simpset(rules)?,
    ))
}

fn rules_conversion(names: &[&str]) -> Res<Conversion> {
    let logic = load_logic();
    let mut rules = Vec::new();
    for name in names {
        rules.extend(
            logic
                .facts
                .get(*name)
                .ok_or_else(|| error_exn(format!("Undefined fact: {name}")))?
                .iter()
                .cloned(),
        );
    }
    rewrite(&rules)
}

fn goal_conv(convert: Conversion) -> GoalTactic {
    Rc::new(move |index| {
        let convert = convert.clone();
        primitive(move |state| gconv_rule(&convert, index, &state))
    })
}

fn move_last_premise(term: &Term) -> Res<Thm> {
    let (prem, rest) = dest_implies(term)?;
    if !is_implies(&rest) {
        return reflexive(term);
    }
    let inner = move_last_premise(&rest)?;
    let (last, tail) = dest_implies(&dest_equals(&inner.prop)?.1)?;
    transitive(
        &imp_cong_rule(&reflexive(&prem)?, &inner)?,
        &instantiate_abc(&swap_prems_eq(), &prem, &last, &tail)?,
    )
}

fn unfold_prems(count: usize, conv: &Conversion, term: &Term) -> Res<Thm> {
    if count == 0 || !is_implies(term) {
        return reflexive(term);
    }
    let (prem, rest) = dest_implies(term)?;
    imp_cong_rule(&conv(&prem)?, &unfold_prems(count - 1, conv, &rest)?)
}

struct Instance {
    rule: Thm,
    definitions: Vec<Vec<(Definition, Thm)>>,
}

fn guess_instance(rule: &Thm, goal: &Term, maxidx: i32) -> Res<crate::pure::seq::Seq<Thm>> {
    if !strip_params(goal).is_empty() {
        return Ok(single_seq(rule.clone()));
    }
    let rule = incr_indexes_thm(maxidx + 1, rule)?;
    let pair = (concl_of(&rule).clone(), strip_assums_concl(goal).clone());
    let envs = smash_unifiers(&[pair], &empty_envir(rule.maxidx))?;
    Ok(map_seq(
        move |env| {
            Ok(adjust_maxidx(&comp_incr(
                &instantiate_envir(&env, &rule)?,
                &asm_rl(),
            )?))
        },
        envs,
    ))
}

fn take(context: &ProofContext, rule: Thm, taking: &[String]) -> Res<Thm> {
    if taking.is_empty() {
        return Ok(rule);
    }
    let insts = variables(&rule.prop, taking.len(), false)?
        .into_iter()
        .zip(taking.iter().cloned())
        .filter(|(_, text)| text != "_")
        .collect();
    instantiate_terms(context, &rule, insts)
}

fn rulify() -> Res<GoalTactic> {
    Ok(then_goal(
        goal_conv(rules_conversion(&[
            "PredicateLogic.cases_rulify'",
            "Pure.all_conjunction",
            "Pure.imp_conjunction",
        ])?),
        then_goal(
            goal_conv(rules_conversion(&["PredicateLogic.cases_rulify_fallback"])?),
            then_all_new(
                select_goal(super::conjunction::preparation()),
                then_goal(
                    goal_conv(rules_conversion(&["Pure.conjunction_imp"])?),
                    norm_hhf_tac()?,
                ),
            ),
        ),
    ))
}

fn induction_simplifier() -> Res<Conversion> {
    let mut simpset = crate::pure::raw_simplifier::empty_simpset();
    simpset.rules = crate::pure::raw_simplifier::rules_from_entries(&load_logic().induct_simps)?;
    Ok(rewrite_conv(
        RewriteMode {
            simprem: true,
            useprem: false,
            mutsimp: false,
        },
        Rc::new(|_, _| Ok(None)),
        crate::pure::raw_simplifier::SimpContext { simpset, bounds: 0 },
    ))
}

fn simplify_definitions() -> Res<GoalTactic> {
    let simplify = induction_simplifier()?;
    let rulify = rules_conversion(&["PredicateLogic.cases_rulify'"])?;
    Ok(goal_conv(Rc::new(move |goal| {
        if !exists_subterm(
            &mut |t| t.is_const_named("PredicateLogic.cases_equal"),
            goal,
        ) {
            return reflexive(goal);
        }
        let meta = rulify(goal)?;
        let (_, rhs) = dest_equals(&meta.prop)?;
        transitive(&meta, &simplify(&rhs)?)
    })))
}

fn apply_rule(
    context: &ProofContext,
    args: &Arguments,
    instance: Instance,
    facts: &[Thm],
    consumes: usize,
    contexts: &[usize],
) -> Res<Tactic> {
    let used = facts.len().min(consumes);
    let missing = consumes - used;
    let inserted = &facts[used..];
    let mut rule = instance.rule;
    let mut before = crate::pure::tactical::all_tac();
    let mut after = None;
    let mut atomize = None;
    let mut defs = Vec::new();
    if args.kind == Kind::Induct {
        let convert = rules_conversion(&["PredicateLogic.cases_atomize"])?;
        let mut prepared = Vec::new();
        let mut equalities = Vec::new();
        let mut groups = instance.definitions.into_iter();
        for (index, prefix) in contexts.iter().enumerate() {
            let mut group_facts = inserted.to_vec();
            let group = groups.next().unwrap_or_default();
            let count = group.len();
            for (def, eq) in group {
                group_facts.push(fconv_rule(&convert, &eq)?);
                equalities.push(eq);
                defs.push(def);
            }
            let keep = prefix + missing;
            let mut prep = insert_tac(&group_facts, 1)?;
            if !args.no_simp {
                for _ in 0..count {
                    let rotate = params_conv(concl_conv(keep, Rc::new(move_last_premise)));
                    prep = then_tac(prep, goal_conv(rotate)(1));
                }
            }
            prep = then_tac(
                prep,
                arbitrary_tac(
                    context,
                    keep,
                    args.arbitrary.get(index).map_or(&[], Vec::as_slice),
                )?,
            );
            prepared.push(then_tac(prep, goal_conv(convert.clone())(1)));
        }
        if !equalities.is_empty() {
            let unfold = rewrite(&equalities)?;
            let conv: Conversion = Rc::new(move |term| unfold_prems(consumes, &unfold, term));
            rule = fconv_rule(&conv, &rule)?;
        }
        before = then_tac(mutual::prepare(prepared), goal_conv(convert.clone())(1));
        atomize = Some(convert);
        let rulify = rulify()?;
        after = Some(if args.no_simp {
            rulify
        } else {
            let trivial = match_tac(&[get_fact(&load_logic(), "PredicateLogic.cases_trueI")?]);
            then_all_new(
                then_all_new(
                    simplify_definitions()?,
                    Rc::new(move |i| try_tac(trivial(i))),
                ),
                rulify,
            )
        });
    }
    let rules = multi_resolves(&facts[..used], &[rule]);
    let rules = if let Some(atomize) = atomize {
        map_seq(
            move |rule| {
                let rotated = permute_prems(0, missing as i32, &rule)?;
                fconv_rule(
                    &concl_conv(nprems(&rule) - missing, atomize.clone()),
                    &rotated,
                )
            },
            rules,
        )
    } else {
        rules
    };
    let rules = if args.kind == Kind::Cases && !args.no_simp {
        let simplify = prems_conv(induction_simplifier()?);
        let unmark = rules_conversion(&["PredicateLogic.cases_equal_def"])?;
        map_seq(
            move |rule| fconv_rule(&unmark, &fconv_rule(&simplify, &rule)?),
            rules,
        )
    } else {
        rules
    };
    let insert = insert_tac(inserted, 1)?;
    let kind = args.kind;
    let taking = args.taking.clone();
    let context = context.clone();
    let export = primitive(move |state| {
        defs.iter()
            .rev()
            .try_fold(state, |state, def| def.export(&state))
    });
    Ok(then_tac(
        before,
        Rc::new(move |state| {
            let taking = taking.clone();
            let context = context.clone();
            let after = after.clone();
            let insert = insert.clone();
            let export = export.clone();
            let goal = prem_of(&state, 1)?;
            let maxidx = state.maxidx;
            let guessed = maps_seq(
                move |rule| match kind {
                    Kind::Cases => Ok(single_seq(rule)),
                    _ => guess_instance(&rule, &goal, maxidx),
                },
                rules.clone(),
            );
            Ok(maps_seq(
                move |rule| {
                    let rule = take(&context, rule, &taking)?;
                    let resolve = resolve_tac(&[rule]);
                    if let Some(after) = &after {
                        let export = export.clone();
                        then_all_new(
                            then_goal(resolve, Rc::new(move |_| export.clone())),
                            after.clone(),
                        )(1)(state.clone())
                    } else {
                        then_tac(insert.clone(), resolve(1))(state.clone())
                    }
                },
                guessed,
            ))
        }),
    ))
}

pub(super) enum CaseRule<'a> {
    Custom(&'a Thm),
    Registered,
    Default,
}

pub(super) fn select_case_rule(facts: &[Thm]) -> Res<CaseRule<'_>> {
    if let Some(first) = facts.first() {
        if elim_rule(first) {
            return Ok(CaseRule::Custom(first));
        }
        let logic = load_logic();
        for name in Kind::Cases.registered() {
            let rule = get_fact(&logic, name)?;
            if matches(
                &major_prem_of(&rule)?,
                concl_of(first),
                &empty_ty_env(),
                &empty_tenv(),
            )? {
                return Ok(CaseRule::Registered);
            }
        }
    }
    Ok(CaseRule::Default)
}

fn read_term(context: &ProofContext, text: &str) -> Res<Term> {
    let binds = &context.bind_context;
    Ok(check_terms(
        &binds.scope,
        &[PropToCheck {
            ast: parse_term(text)?,
            fixed: binds.fixed.clone(),
        }],
        None,
        CheckMode {
            pattern: false,
            binds: &binds.binds,
            fixed_types: &binds.fixed_types,
        },
    )?
    .remove(0))
}

fn local_inst(
    context: &mut ProofContext,
    inst: &InductionTerm,
    definitions: &mut Vec<(Definition, Thm)>,
) -> Res<String> {
    let term = read_term(context, &inst.text)?;
    if inst.definition.is_none() && matches!(&*term, TermNode::Free { .. }) {
        return Ok(inst.text.clone());
    }
    let binds = Rc::make_mut(&mut context.bind_context);
    binds.declare_term(&term);
    let name = if let Some(name) = &inst.definition {
        name.clone()
    } else {
        let mut name = "x".to_string();
        while binds.fixed.contains(name.as_str()) || binds.fixed_types.contains_key(name.as_str()) {
            name = bump_string(&name);
        }
        name
    };
    let lhs = mk_free(name.as_str(), fastype_of(&term)?);
    binds.add_fixes(&[(name.clone(), None)])?;
    binds.declare_term(&lhs);
    definitions.push(Definition::fixed(lhs, term)?);
    Ok(name)
}

pub(super) fn default_case_rule(context: &ProofContext, args: &Arguments) -> Res<Thm> {
    Ok(instantiate_rule(
        context,
        args,
        get_fact(&load_logic(), "PredicateLogic.case_split")?,
    )?
    .rule)
}

fn instantiate_rule(context: &ProofContext, args: &Arguments, rule: Thm) -> Res<Instance> {
    let mut definitions = Vec::new();
    if args.insts.is_empty() {
        return Ok(Instance { rule, definitions });
    }
    let props = match args.kind {
        Kind::Cases => prems_of(&rule),
        Kind::Coinduct if rule.consumes > 0 => vec![major_prem_of(&rule)?],
        Kind::Induct => mutual::conclusions(concl_of(&rule)),
        _ => vec![concl_of(&rule).clone()],
    };
    if args.insts.len() > props.len() {
        return Err(error_exn(
            "Rule has fewer premises or conclusions than arguments given",
        ));
    }
    let mut context = context.clone();
    let mut terms = Vec::new();
    for (insts, prop) in args.insts.iter().zip(props) {
        let mut defs = Vec::new();
        for (var, inst) in variables(&prop, insts.len(), args.kind != Kind::Cases)?
            .into_iter()
            .zip(insts)
        {
            if inst.text != "_" {
                let value = if args.kind == Kind::Induct && !inst.direct {
                    local_inst(&mut context, inst, &mut defs)?
                } else {
                    inst.text.clone()
                };
                terms.push((var, value));
            }
        }
        definitions.push(defs);
    }
    Ok(Instance {
        rule: instantiate_terms(&context, &rule, terms)?,
        definitions,
    })
}

pub(super) fn method(context: &ProofContext, args: &Arguments, facts: &[Thm]) -> Res<Tactic> {
    let logic = load_logic();
    let mut candidates = Vec::new();
    if let Some((rule, contexts)) = args.explicit_rule(context)? {
        candidates.push((rule, facts, contexts));
    } else if args.kind == Kind::Cases && facts.first().is_some_and(elim_rule) {
        candidates.push((facts[0].clone(), &facts[1..], vec![0]));
    } else {
        if let Some(major) = facts.first() {
            for name in args.kind.registered() {
                let rule = get_fact(&logic, name)?;
                if matches(
                    &major_prem_of(&rule)?,
                    concl_of(major),
                    &empty_ty_env(),
                    &empty_tenv(),
                )? {
                    candidates.push((rule, facts, vec![0]));
                }
            }
        }
        if args.kind == Kind::Cases {
            candidates.push((
                get_fact(&logic, "PredicateLogic.case_split")?,
                facts,
                vec![0],
            ));
        }
    }
    let mut tactics = Vec::new();
    for (rule, facts, contexts) in candidates {
        let consumes = rule.consumes;
        let inst = match instantiate_rule(context, args, rule) {
            Err(crate::error::Error::Isabelle(crate::error::Exception::Error, _))
                if args.rule.is_none() =>
            {
                continue;
            }
            result => result?,
        };
        tactics.push(apply_rule(context, args, inst, facts, consumes, &contexts)?);
    }
    Ok(determ(first(tactics)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::statement::{read_checking_statement, theory_scope};
    use crate::isar::structured::{TheoryCommand, parse_checking_theory};

    #[test]
    fn simplifies_defined_induction_terms_unless_no_simp_is_requested() {
        let text = r#"theory Locals imports Constant Zenon begin
            lemma t: fixes n assumes h: "0 \<in> Nat" shows "n=n" by auto end"#;
        let theory = parse_checking_theory(text).unwrap();
        let [TheoryCommand::Lemma(lemma)] = &theory.commands[..] else {
            panic!("one lemma")
        };
        let scope = theory_scope(&load_logic(), &theory.name, &[]).unwrap();
        let (statement, binds, named) = read_checking_statement(Rc::new(scope), lemma).unwrap();
        let state = crate::isar::proof::init_prop(&statement.conclusion).unwrap();
        let context = crate::isar::method::local_context(
            &crate::tla::context::load_proof_context().unwrap(),
            &binds,
            &named,
            &[],
        );
        for (text, expected) in [
            ("(induct 0)", "n=n"),
            ("(induct (no_simp) 0)", "0=0 ==> n=n"),
        ] {
            let parsed = crate::isar::method::parse_proof_text(
                &crate::isar::theory::tokenize(text).unwrap(),
            )
            .unwrap();
            let super::super::method::MethodText::Induct(args) = parsed.initial else {
                panic!("induct")
            };
            let tactic = method(&context, &args, &named["h"]).unwrap();
            let (result, _) = tactic(state.clone()).unwrap().pull().unwrap().unwrap();
            assert_eq!(nprems(&result), 2);
            assert!(
                aconv(
                    &prem_of(&result, 1).unwrap(),
                    &binds.read_literal(expected).unwrap()
                ),
                "{text}"
            );
        }
    }

    #[test]
    fn splits_and_inducts_with_chained_facts_and_instantiations() {
        for (statement, proved) in [
            (
                r#"fixes n assumes h: "n \<in> Int" shows "n = 0 \<or> (\<exists>m \<in> Nat : n=succ[m]) \<or> (\<exists>m \<in> Nat : n = -succ[m])" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Int" shows "n=n" using h by (induct, auto)"#,
                true,
            ),
            (
                r#"fixes s S assumes h: "s \<in> Seq(S)" shows "s=s" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes s S assumes h: "s \<in> Seq(S)" shows "s=s" using h by (induct s, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" and p: "n=0" shows "n=0" using h p by (induct, auto)"#,
                true,
            ),
            (
                r#"fixes A shows "A \<or> \<not>A" by (cases A, auto)"#,
                true,
            ),
            (r#"fixes A shows "A" by (cases A, auto)"#, false),
            (
                r#"fixes A shows "A \<or> \<not>A" by (cases A rule: case_split; auto)"#,
                true,
            ),
            (
                r#"fixes A shows "A" by (cases A rule: case_split; auto)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0 \<or> (\<exists>m \<in> Nat : n=succ[m])" using h by (cases, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0 \<or> (\<exists>m \<in> Nat : n=succ[m])" using h by (induct n, auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct n rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=0" using h by (induct, auto)"#,
                false,
            ),
            (r#"fixes n shows "n=n" by (induct n, auto)"#, false),
            (
                r#"fixes P A B assumes r1: "P ==> A" and r2: "P ==> B" and p: P shows A and B by (induct rule: r1 r2, rule p)"#,
                true,
            ),
            (
                r#"fixes P A B assumes r1: "P ==> A" and r2: "P ==> B" and p: P shows "A &&& B" by (induct rule: r1 r2, rule p)"#,
                true,
            ),
            (
                r#"fixes P A B assumes r1: "P ==> A" and r2: "P ==> B" and p: P shows A by (induct rule: r1 r2, rule p)"#,
                false,
            ),
            (
                r#"fixes P Q A B assumes r1: "P ==> A" and r2: "Q ==> B" and p: P shows A and B by (induct rule: r1 r2, rule p)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct rule: natInductE[where n=n]; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (cases rule: natCases[of n]; auto)"#,
                true,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q using h by (cases rule: r[consumes 1])"#,
                true,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q using h by (induct rule: r[consumes 1])"#,
                true,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows "P \<Longrightarrow> Q" by (induct rule: r[consumes 1])"#,
                true,
            ),
            (
                r#"fixes P Q R assumes r: "P \<Longrightarrow> Q" and h: R shows Q using h by (cases rule: r[consumes 1]; auto)"#,
                false,
            ),
            (
                r#"fixes n m assumes h: "n \<in> Nat" shows "n=n & m=m" using h by (induct n arbitrary: m; auto)"#,
                true,
            ),
            (
                r#"fixes n m assumes h: "n \<in> Nat" shows "n=m" using h by (induct n arbitrary: m; auto)"#,
                false,
            ),
            (
                r#"fixes n m shows "n \<in> Nat \<Longrightarrow> m=m" by (induct n arbitrary: m rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct (no_simp) n set: Nat; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (cases n pred: Nat; auto)"#,
                true,
            ),
            (
                r#"fixes s S assumes h: "s \<in> Seq(S)" shows "s=s" using h by (cases s S set: Seq; auto)"#,
                true,
            ),
            (
                r#"fixes A shows "A | ~A" by (cases A _ and _ rule: case_split; auto)"#,
                true,
            ),
            (
                r#"fixes P Q assumes h: P and h': Q shows "P & Q" by (coinduct rule: conjI; (rule h | rule h'))"#,
                true,
            ),
            (
                r#"fixes P Q assumes h: P shows "P & Q" by (coinduct rule: conjI; rule h)"#,
                false,
            ),
            (r#"fixes P shows "P = P" by coinduct"#, false),
            (r#"fixes P shows "P = P" by induction"#, false),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q using h by (coinduct rule: r; assumption)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct _ n rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "n \<in> Nat" shows "n=n" using h by (induct n taking: _ rule: natInductE; auto)"#,
                false,
            ),
            (
                r#"fixes P Q assumes p: P and r: "P => Q" shows Q by (coinduct taking: P rule: rev_mp; (rule p | rule r))"#,
                true,
            ),
            (
                r#"fixes P Q assumes p: P and r: "P => Q" shows Q by (induct taking: P rule: rev_mp; (rule p | rule r))"#,
                true,
            ),
            (
                r#"fixes a b A B assumes a: "a \<in> A" and b: "b \<in> B" shows "\<exists>p \<in> A \<times> B : p[1] = a" using a b by (cases rule: inProdI'; blast)"#,
                true,
            ),
            (
                r#"fixes a A assumes a: "a \<in> A" and b: FALSE shows TRUE using a b by (cases rule: inProdI'; auto)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "0 \<in> Nat" shows "n=n" using h by (induct k == 0 rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "0 \<in> Nat" shows "n=n" using h by (induct k \<equiv> 0 rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n shows "n \<in> Nat \<Longrightarrow> n=n" by (induct n rule: natInductE; rule refl)"#,
                true,
            ),
            (
                r#"fixes n shows "n=n" by (induct n rule: natInductE; auto)"#,
                false,
            ),
            (
                r#"fixes n shows "n \<in> Nat \<Longrightarrow> n=0" by (induct n rule: natInductE; auto)"#,
                false,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q by (induct rule: r; rule h)"#,
                true,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q using h by (induct rule: r; assumption)"#,
                false,
            ),
            (
                r#"fixes P Q assumes r: "P \<Longrightarrow> Q" and h: P shows Q using h by (cases rule: r; assumption)"#,
                true,
            ),
            (
                r#"fixes P Q R assumes r: "P \<Longrightarrow> Q" and h: R shows Q using h by (cases rule: r; assumption)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "succ[n] \<in> Nat" shows "succ[n]=succ[n]" using h by (induct "succ[n]" rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "succ[n] \<in> Nat" and p: "succ[n]=0" shows "succ[n]=0" using h p by (induct "succ[n]"; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "succ[n] \<in> Nat" shows "n=0" using h by (induct "succ[n]"; assumption)"#,
                false,
            ),
            (
                r#"fixes n assumes h: "succ[n] \<in> Nat" shows "succ[n]=succ[n]" using h by (induct k == "succ[n]" rule: natInductE; auto)"#,
                true,
            ),
            (
                r#"fixes n assumes h: "succ[n] \<in> Nat" shows "succ[n]=succ[n]" using h by (induct ("succ[n]") rule: natInductE; auto)"#,
                true,
            ),
        ] {
            let text =
                format!("theory Rules imports Constant Zenon begin lemma t: {statement} end");
            let theory = parse_checking_theory(&text).unwrap();
            let [TheoryCommand::Lemma(lemma)] = &theory.commands[..] else {
                panic!("one lemma")
            };
            let scope = theory_scope(&load_logic(), &theory.name, &[]).unwrap();
            let (goal, binds, named) = read_checking_statement(Rc::new(scope), lemma).unwrap();
            let result = crate::isar::execution::prove(
                &crate::tla::context::load_proof_context().unwrap(),
                &binds,
                &named,
                &goal.conclusion,
                lemma,
            );
            match result {
                Ok(thm) => {
                    assert!(proved, "{statement}");
                    assert!(aconv(&thm.prop, &goal.conclusion));
                    assert!(
                        thm.hyps
                            .iter()
                            .all(|h| goal.assumptions.iter().any(|a| aconv(a, h)))
                    );
                }
                Err(error) => assert!(
                    !proved && !matches!(error, crate::error::Error::Unsupported(_)),
                    "{statement}: {error:?}"
                ),
            }
        }
    }
}
