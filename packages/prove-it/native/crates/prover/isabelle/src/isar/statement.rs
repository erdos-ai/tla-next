//! Ported from the statement handling of Isabelle2025's Pure/Isar/expression.ML
//! (prep_full_context_statement). Copyright (c) 1986-2025 University of Cambridge, Technische
//! Universitaet Muenchen, and contributors, see LICENSE.
//!
//! Reads a lemma's fixes, assumes and shows: each proposition is parsed with the variables fixed
//! before it, and all of them are type checked together.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::error::{Res, error_exn};
use crate::isar::binds::{BindContext, TermBinds};
use crate::isar::inner_syntax::{parse_context_type, parse_prop, parse_type};
use crate::isar::proof::get_facts;
use crate::isar::structured::CheckingLemma;
use crate::isar::theory::{StatementElement, TheoryConst, TheoryText};
use crate::isar::type_check::{CheckMode, NameScope, PropToCheck, check_terms};
use crate::pure::consts::typargs_of;
use crate::pure::name::bump_string;
use crate::pure::term::{
    Name, Term, Typ, TypNode, empty_sort, fold_atyps, fold_types, mk_tfree, prop_t,
};
use crate::pure::thm::Thm;
use crate::tla::logic::{ConstInfo, TlaLogic};

pub struct Statement {
    pub assumptions: Vec<Term>,
    pub conclusion: Term,
}

pub fn theory_scope(
    logic: &TlaLogic,
    theory_name: &str,
    constants: &[TheoryConst],
) -> Res<NameScope> {
    let mut scope = NameScope {
        consts: logic.consts.clone(),
        const_names: logic.const_names.clone(),
    };
    declare_constants(&mut scope, theory_name, constants)?;
    Ok(scope)
}

pub(crate) fn declare_constants(
    scope: &mut NameScope,
    theory_name: &str,
    constants: &[TheoryConst],
) -> Res<()> {
    for constant in constants {
        let name = Name::from(format!("{theory_name}.{}", constant.name));
        if scope.consts.contains_key(&name) {
            return Err(error_exn(format!("Duplicate constant declaration: {name}")));
        }
        let ty = parse_type(&constant.ty)?;
        let info = ConstInfo {
            typargs: typargs_of(&ty).into(),
            ty,
            abbreviation: None,
        };
        scope.consts.insert(name.clone(), info);
        scope
            .const_names
            .insert(constant.name.as_str().into(), name);
    }
    Ok(())
}

pub fn read_elements(
    scope: &NameScope,
    elements: &[StatementElement],
    shows: &str,
) -> Res<(Statement, Rc<HashSet<Name>>)> {
    let (assumptions, mut conclusions, fixed, _) = prepare_elements(scope, elements, [shows])?;
    Ok((
        Statement {
            assumptions,
            conclusion: conclusions.remove(0),
        },
        fixed,
    ))
}

fn prepare_elements<'a>(
    scope: &NameScope,
    elements: &[StatementElement],
    shows: impl IntoIterator<Item = &'a str>,
) -> Res<(Vec<Term>, Vec<Term>, Rc<HashSet<Name>>, HashMap<Name, Typ>)> {
    let mut fixed = Rc::new(HashSet::new());
    let mut fixed_types = HashMap::new();
    let mut props = Vec::new();
    for element in elements {
        match element {
            StatementElement::Fixes { names, ty } => {
                let ty = ty.as_deref().map(parse_context_type).transpose()?;
                let extended = Rc::make_mut(&mut fixed);
                for name in names {
                    if let Some(ty) = &ty {
                        fixed_types.insert(Name::from(name.as_str()), ty.clone());
                    }
                    if !extended.insert(Name::from(name.as_str())) {
                        return Err(error_exn(format!("Duplicate fixed variable: {name}")));
                    }
                }
            }
            StatementElement::Assumes { props: group, .. } => {
                for prop in group {
                    props.push(PropToCheck {
                        ast: parse_prop(prop)?,
                        fixed: fixed.clone(),
                    });
                }
            }
        }
    }
    let num_assumptions = props.len();
    for prop in shows {
        props.push(PropToCheck {
            ast: parse_prop(prop)?,
            fixed: fixed.clone(),
        });
    }
    let mut checked = check_terms(
        scope,
        &props,
        Some(&prop_t()),
        CheckMode {
            pattern: false,
            binds: &TermBinds::new(),
            fixed_types: &fixed_types,
        },
    )?;
    let conclusions = checked.split_off(num_assumptions);
    Ok((checked, conclusions, fixed, fixed_types))
}

pub fn read_statement(logic: &TlaLogic, theory: &TheoryText) -> Res<Statement> {
    let scope = theory_scope(logic, &theory.name, &theory.consts)?;
    Ok(read_elements(&scope, &theory.elements, &theory.shows)?.0)
}

pub fn read_checking_statement(
    scope: Rc<NameScope>,
    lemma: &CheckingLemma,
) -> Res<(Statement, BindContext, HashMap<String, Vec<Thm>>)> {
    let (assumptions, conclusions, fixed, fixed_types) = prepare_elements(
        &scope,
        &lemma.elements,
        lemma.shows.iter().map(|p| p.prop.as_str()),
    )?;
    let statement = Statement {
        assumptions,
        conclusion: super::conjunction::statement(&lemma.groups, &conclusions)?,
    };
    let mut binds = BindContext::new(scope, fixed).with_fixed_types(fixed_types);
    let mut type_names = binds.fixed_tfrees();
    for prop in statement.assumptions.iter().chain([&statement.conclusion]) {
        binds.declare_term(prop);
        fold_types(
            &mut |ty, ()| {
                fold_atyps(
                    &mut |ty, ()| {
                        if let TypNode::TFree { name, .. } = &**ty {
                            type_names.insert(name.clone());
                        }
                    },
                    ty,
                    (),
                )
            },
            prop,
            (),
        );
    }
    // Proof_Context.inferred_param gives unused fixes their own fresh, fixed types as well.
    let fixed_types = Rc::make_mut(&mut binds.fixed_types);
    let mut next = "'a".to_string();
    let mut named = HashMap::new();
    let facts = get_facts(&statement)?;
    let mut assumptions = facts.as_slice();
    for element in &lemma.elements {
        match element {
            StatementElement::Fixes { names, .. } => {
                for name in names {
                    fixed_types.entry(name.as_str().into()).or_insert_with(|| {
                        while type_names.contains(next.as_str()) {
                            next = bump_string(&next);
                        }
                        let ty = mk_tfree(next.as_str(), empty_sort());
                        next = bump_string(&next);
                        ty
                    });
                }
            }
            StatementElement::Assumes { name, props } => {
                let (group, rest) = assumptions.split_at(props.len());
                if !name.is_empty() {
                    named.insert(name.clone(), group.to_vec());
                }
                assumptions = rest;
            }
        }
    }
    if !facts.is_empty() {
        named.insert("assms".to_string(), facts);
    }
    if let Some(last) = statement.assumptions.last() {
        binds.bind_fact(last, &[])?;
    }
    binds.bind_prop_patterns(&conclusions, &lemma.shows)?;
    Ok((statement, binds, named))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
    use crate::error::Error;
    use crate::isar::theory::parse_theory;
    use crate::isar::type_check::check_props;
    use crate::pure::logic::tests::show;
    use crate::pure::term::{empty_sort, mk_tfree, mk_type};
    use crate::tla::logic::load_logic;

    macro_rules! fixtures {
        ($($name:literal),* $(,)?) => {
            [$((
                $name,
                include_str!(concat!("../../../../../../tests/fixtures/isabelle/", $name, ".thy")),
                include_str!(concat!("../../testdata/statement/", $name, ".txt")),
            )),*]
        };
    }

    fn unescape(text: &str) -> String {
        let mut result = String::new();
        let mut chars = text.chars();
        while let Some(char) = chars.next() {
            result.push(if char == '\\' {
                match chars.next() {
                    Some('n') => '\n',
                    Some('t') => '\t',
                    Some('r') => '\r',
                    Some(other) => other,
                    None => panic!("escape at end of {text}"),
                }
            } else {
                char
            });
        }
        result
    }

    fn outcome(result: Res<Vec<String>>) -> Vec<String> {
        result.unwrap_or_else(|error| match error {
            Error::Isabelle(exception, message) => vec![format!("{}: {message}", exception.name())],
            other => panic!("not an Isabelle error: {other:?}"),
        })
    }

    fn render(text: &str) -> Vec<String> {
        outcome((|| {
            let theory = parse_theory(text)?;
            let statement = read_statement(&load_logic(), &theory)?;
            let assumes: Vec<_> = theory
                .elements
                .iter()
                .filter_map(|element| match element {
                    StatementElement::Assumes { name, .. } => Some(name),
                    StatementElement::Fixes { .. } => None,
                })
                .collect();
            let elements = theory.elements.iter().map(|element| match element {
                StatementElement::Fixes { names, .. } => format!("fixes {}", names.join(" ")),
                StatementElement::Assumes { name, .. } => format!("assumes {name}"),
            });
            let assumptions = statement
                .assumptions
                .iter()
                .zip(&assumes)
                .map(|(term, name)| format!("assumption {name}: {}", show(term)));
            Ok(elements
                .chain(assumptions)
                .chain([format!("conclusion: {}", show(&statement.conclusion))])
                .collect())
        })())
    }

    #[test]
    fn reads_the_fixture_statements() {
        for (name, theory, expected) in fixtures!(
            "AllocatorImplementation_proof-127",
            "AllocatorImplementation_proof-33",
            "AtomicBakeryWithoutSMT-465",
            "AtomicBakeryWithoutSMT-6",
            "FiniteSetTheorems_proofs-453",
            "Level_test-1",
            "NaturalsInduction_proofs-1",
            "Paxos-109",
            "Sets-183",
            "TLAPS-2",
            "constantfcn_test-1",
            "function_except_tuple_soundness_gh201_test-1",
        ) {
            assert_eq!(
                render(theory),
                expected.lines().collect::<Vec<_>>(),
                "statement of {name}"
            );
        }
    }

    #[test]
    fn checking_lemma_binds_its_typed_goal_and_assumptions() {
        use crate::isar::structured::{StatedProp, parse_checking_theory};
        use crate::pure::term::aconv;

        let theory = parse_checking_theory(
            r#"theory T imports Constant Zenon begin
                 lemma L: fixes f x spare
                 assumes h: "FALSE" assumes assms: "f(x)" assumes h: "TRUE"
                 shows "f(x)" (is "PROP ?goal") by (rule assms)
               end"#,
        )
        .unwrap();
        let [crate::isar::structured::TheoryCommand::Lemma(lemma)] = &theory.commands[..] else {
            panic!("one lemma");
        };
        let scope = Rc::new(theory_scope(&load_logic(), &theory.name, &[]).unwrap());
        let (statement, mut binds, named) = read_checking_statement(scope, lemma).unwrap();
        assert!(aconv(&named["h"][0].prop, &statement.assumptions[2]));
        assert_eq!(named["assms"].len(), 3);
        assert!(aconv(&named["assms"][1].prop, &statement.conclusion));
        let read = |binds: &mut BindContext, prop: &str| {
            binds.read_propp(&[StatedProp {
                prop: prop.into(),
                patterns: Vec::new(),
            }])
        };
        assert!(aconv(
            &read(&mut binds, "PROP ?goal").unwrap()[0],
            &statement.conclusion
        ));
        assert!(read(&mut binds, "f = f").is_err());
        assert!(read(&mut binds, "spare = spare").is_err());
    }

    fn check_scope() -> NameScope {
        let trueprop = load_logic().consts["PredicateLogic.Trueprop"].clone();
        let a = mk_tfree("'a", empty_sort());
        let g = ConstInfo {
            ty: mk_type("fun", vec![a.clone(), a]),
            typargs: Rc::new([]),
            abbreviation: None,
        };
        NameScope {
            consts: HashMap::from([
                ("PredicateLogic.Trueprop".into(), trueprop),
                ("T.g".into(), g),
            ]),
            const_names: HashMap::from([("f".into(), "T.f".into()), ("g".into(), "T.g".into())]),
        }
    }

    #[test]
    fn reads_and_checks_the_cases() {
        let mut cases: Vec<(&str, String, Vec<&str>)> = Vec::new();
        for line in include_str!("../../testdata/statement/cases.txt").lines() {
            match line.split_once('\t') {
                Some((kind, text)) => cases.push((kind, unescape(text), Vec::new())),
                None => cases.last_mut().expect("a case first").2.push(line),
            }
        }
        assert!(cases.len() > 20);
        for (kind, text, expected) in cases {
            let actual = match kind {
                "theory" => render(&text),
                "check" => outcome((|| {
                    let props = [PropToCheck {
                        ast: parse_prop(&text)?,
                        fixed: Rc::new(HashSet::new()),
                    }];
                    Ok(check_props(&check_scope(), &props)?
                        .iter()
                        .map(show)
                        .collect())
                })()),
                _ => panic!("unknown case kind {kind}"),
            };
            assert_eq!(actual, expected, "{kind} {text}");
        }
    }
}
