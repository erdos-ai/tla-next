//! The theorem attributes of Zenon's Isar proofs, from Isabelle2025's Pure/Tools/rule_insts.ML
//! (of_rule and where_rule) and Pure/drule.ML (OF). Copyright (c) 1986-2025 University of
//! Cambridge, Technische Universitaet Muenchen, and contributors, see LICENSE.

use super::inner_syntax::{Ast, parse_prop, parse_term, var_text};
use super::method::{ProofContext, resolve_fact, syntax_error};
use super::structured::FactRef;
use super::theory::{OuterToken, OuterTokenKind};
use super::type_check::{CheckMode, PropToCheck, check_inst_terms};
use crate::error::{Error, Res, error_exn, thm_exn};
use crate::pure::drule::{asm_rl, comp_incr, multi_resolves, theorem_variables};
use crate::pure::seq::chop_seq;
use crate::pure::term::{Term, Typ, add_vars, eq_typ, fastype_of, mk_var, prop_t};
use crate::pure::thm::{
    Instantiation, Thm, adjust_maxidx, concl_of, generalize, instantiate, instantiate_types,
};
use crate::pure::types::{empty_ty_env, match_types};

impl From<&str> for FactRef {
    fn from(name: &str) -> Self {
        Self {
            name: name.into(),
            attributes: Vec::new(),
        }
    }
}

fn is_symbol(token: Option<&OuterToken>, symbol: &str) -> bool {
    token.is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
}

pub(super) fn read_fact_ref(tokens: &[OuterToken], position: &mut usize) -> Res<FactRef> {
    let name = tokens
        .get(*position)
        .filter(|token| token.kind == OuterTokenKind::Word)
        .ok_or_else(|| syntax_error(tokens.get(*position)))?
        .text
        .clone();
    *position += 1;
    let mut attributes = Vec::new();
    if is_symbol(tokens.get(*position), "[") {
        *position += 1;
        let start = *position;
        let mut depth = 1;
        loop {
            let token = tokens.get(*position).ok_or_else(|| syntax_error(None))?;
            *position += 1;
            if is_symbol(Some(token), "[") {
                depth += 1;
            } else if is_symbol(Some(token), "]") {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
        }
        attributes.extend_from_slice(&tokens[start..*position - 1]);
    }
    Ok(FactRef { name, attributes })
}

struct Args<'a> {
    tokens: &'a [OuterToken],
    position: usize,
}

impl Args<'_> {
    fn peek(&self) -> Option<&OuterToken> {
        self.tokens.get(self.position)
    }

    fn word(&self, word: &str) -> bool {
        self.peek()
            .is_some_and(|token| token.kind == OuterTokenKind::Word && token.text == word)
    }

    fn take_symbol(&mut self, symbol: &str) -> bool {
        if is_symbol(self.peek(), symbol) {
            self.position += 1;
            true
        } else {
            false
        }
    }

    fn at_end(&self) -> bool {
        self.peek().is_none() || is_symbol(self.peek(), ",")
    }

    fn embedded(&mut self) -> Res<String> {
        if self.word("for") {
            return Err(Error::Unsupported("Isabelle's attribute for fixes".into()));
        }
        let token = self.peek().ok_or_else(|| syntax_error(None))?;
        if token.kind == OuterTokenKind::Symbol {
            return Err(syntax_error(Some(token)));
        }
        let text = token.text.clone();
        self.position += 1;
        Ok(text)
    }

    fn of(&mut self, rule: &Thm) -> Res<Vec<(Term, String)>> {
        let mut vars = theorem_variables(rule).into_iter();
        let mut result = Vec::new();
        let mut conclusion = false;
        while !self.at_end() {
            if self.word("concl")
                && is_symbol(self.tokens.get(self.position + 1), ":")
                && !conclusion
            {
                let mut concl_vars = add_vars(concl_of(rule), Vec::new());
                concl_vars.reverse();
                vars = concl_vars.into_iter();
                self.position += 2;
                conclusion = true;
                continue;
            }
            let skip = self.word("_");
            let term = self.embedded()?;
            let var = vars
                .next()
                .ok_or_else(|| error_exn("More instantiations than variables in theorem"))?;
            if !skip {
                result.push((var, term));
            }
        }
        Ok(result)
    }

    fn named(&mut self, rule: &Thm) -> Res<Vec<(Term, String)>> {
        let vars = theorem_variables(rule);
        let mut result = Vec::new();
        loop {
            if !self.peek().is_some_and(|token| {
                matches!(token.kind, OuterTokenKind::Var | OuterTokenKind::Word)
            }) {
                return Err(syntax_error(self.peek()));
            }
            let name = self.embedded()?;
            if name.trim_start_matches('?').starts_with('\'') {
                return Err(Error::Unsupported(
                    "Isabelle's explicit theorem type instantiations".into(),
                ));
            }
            let variable = parse_term(&format!("?{}", name.trim_start_matches('?')))?;
            let Ast::Var { name, index } = &*variable else {
                return Err(error_exn("Expected a schematic variable"));
            };
            if !self.take_symbol("=") {
                return Err(syntax_error(self.peek()));
            }
            let term = self.embedded()?;
            let var = vars
                .iter()
                .find(|var| var.name() == Some(name) && var.index() == Some(*index))
                .ok_or_else(|| {
                    error_exn(format!(
                        "No such variable in theorem: \"{}\"",
                        var_text(name, *index)
                    ))
                })?;
            result.push((var.clone(), term));
            if !self.word("and") {
                break;
            }
            self.position += 1;
        }
        if self.word("for") {
            return Err(Error::Unsupported("Isabelle's attribute for fixes".into()));
        }
        Ok(result)
    }

    fn apply(&mut self, context: &ProofContext, rule: &Thm) -> Res<Thm> {
        let name = self
            .tokens
            .get(self.position)
            .ok_or_else(|| syntax_error(None))?;
        self.position += 1;
        match name.text.as_str() {
            "of" => instantiate_rule(context, rule, self.of(rule)?),
            "where" => instantiate_rule(context, rule, self.named(rule)?),
            "OF" => {
                let mut facts = Vec::new();
                while !self.at_end() {
                    let fact = read_fact_ref(self.tokens, &mut self.position)?;
                    facts.extend(resolve_fact(context, &fact)?);
                }
                let (results, _) =
                    chop_seq(2, &multi_resolves(&facts, std::slice::from_ref(rule)))?;
                match &results[..] {
                    [one] => Ok(one.clone()),
                    [] => Err(thm_exn("OF: no unifiers")),
                    _ => Err(thm_exn("OF: multiple unifiers")),
                }
            }
            _ => Err(Error::Unsupported(format!(
                "Isabelle's {} fact attribute",
                name.text
            ))),
        }
    }
}

fn instantiate_rule(context: &ProofContext, rule: &Thm, insts: Vec<(Term, String)>) -> Res<Thm> {
    let binds = context.bind_context.as_ref().ok_or_else(|| {
        Error::Unsupported("Isabelle's term instantiations outside a proof context".into())
    })?;
    let mut props = Vec::new();
    let mut types: Vec<Typ> = Vec::new();
    for (var, text) in &insts {
        let ty = var.ty().expect("a schematic variable");
        let ast = if eq_typ(ty, &prop_t()) {
            parse_prop(text)?
        } else {
            parse_term(text)?
        };
        props.push(PropToCheck {
            ast,
            fixed: binds.fixed.clone(),
        });
        types.push(ty.clone());
    }
    let mut fixed_dummies = Vec::new();
    let terms = check_inst_terms(
        &binds.scope,
        &props,
        &types,
        CheckMode {
            pattern: false,
            binds: &binds.binds,
            fixed_types: &binds.fixed_types,
        },
        &mut fixed_dummies,
    )?;
    let mut tyenv = empty_ty_env();
    let mut instances = Vec::new();
    for (((var, _), ty), term) in insts.into_iter().zip(types).zip(terms) {
        let inferred = fastype_of(&term)?;
        tyenv = match_types(&ty, &inferred, &tyenv)?
            .ok_or_else(|| error_exn("Type unification failed"))?;
        instances.push(Instantiation {
            variable: mk_var(
                var.name().expect("a schematic variable").clone(),
                var.index().expect("a schematic variable"),
                inferred,
            ),
            term,
        });
    }
    let normalized = adjust_maxidx(&comp_incr(
        &instantiate(&instances, &instantiate_types(&tyenv, rule))?,
        &asm_rl(),
    )?);
    generalize(&fixed_dummies, normalized.maxidx + 1, &normalized)
}

pub(super) fn apply_attributes(
    context: &ProofContext,
    facts: Vec<Thm>,
    tokens: &[OuterToken],
) -> Res<Vec<Thm>> {
    if tokens.is_empty() {
        return Ok(facts);
    }
    if facts.is_empty() {
        return Err(Error::Unsupported(
            "Isabelle's attributes on an empty fact list".into(),
        ));
    }
    facts
        .into_iter()
        .map(|mut rule| {
            let mut args = Args {
                tokens,
                position: 0,
            };
            loop {
                rule = args.apply(context, &rule)?;
                if args.peek().is_none() {
                    return Ok(rule);
                }
                if !args.take_symbol(",") {
                    return Err(syntax_error(args.peek()));
                }
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;

    use super::*;
    use crate::isar::binds::BindContext;
    use crate::isar::method::local_context;
    use crate::isar::structured::StatedProp;
    use crate::isar::theory::tokenize;
    use crate::isar::type_check::NameScope;
    use crate::pure::term::aconv;
    use crate::pure::thm::assume;
    use crate::tla::context::load_proof_context;
    use crate::tla::logic::load_logic;

    fn read(context: &ProofContext, text: &str) -> Res<Thm> {
        let fact = read_fact_ref(&tokenize(text)?, &mut 0)?;
        Ok(resolve_fact(context, &fact)?.pop().unwrap())
    }

    #[test]
    fn instantiates_in_occurrence_order_and_resolves_attributed_facts() {
        let logic = load_logic();
        let mut binds = BindContext::new(
            Rc::new(NameScope {
                consts: logic.consts.clone(),
                const_names: logic.const_names.clone(),
            }),
            Rc::new(HashSet::new()),
        );
        let terms = binds
            .read_propp(&[
                StatedProp {
                    prop: "y & x".into(),
                    patterns: vec!["?left & ?right".into()],
                },
                StatedProp {
                    prop: "x".into(),
                    patterns: vec![],
                },
                StatedProp {
                    prop: "y".into(),
                    patterns: vec![],
                },
            ])
            .unwrap();
        let named = HashMap::from([
            ("pair".into(), vec![assume(terms[0].clone()).unwrap()]),
            ("right".into(), vec![assume(terms[1].clone()).unwrap()]),
        ]);
        let context = local_context(&load_proof_context().unwrap(), &binds, &named, &[]);
        for text in [
            r#"conjD1[of "?left" "?right", OF pair]"#,
            r#"conjD1[of _ "?right", OF pair]"#,
            "conjD1[of ?left ?right, OF pair]",
            r#"conjD1[of "_" "_" , OF pair]"#,
            "conjD1[where ?A=?left, OF pair]",
            r#"conjD1[where A="?left" and B="?right", OF pair]"#,
            r#"conjD1[of concl: "?left", OF pair]"#,
            "conjD1[OF conjI[OF conjD1[OF pair[]] right]]",
        ] {
            let fact = read(&context, text).unwrap_or_else(|err| panic!("{text}: {err:?}"));
            assert!(aconv(&fact.prop, &terms[2]), "{text}");
        }
        for malformed in [
            r#"conjD1[where "A"=y]"#,
            "conjD1[of ? left]",
            "conjD1[where ? A=y]",
        ] {
            assert!(
                matches!(read(&context, malformed), Err(Error::Isabelle(..))),
                "{malformed}"
            );
        }
        for (text, err) in [
            ("conjD1[OF right]", thm_exn("OF: no unifiers")),
            (
                "conjD1[where typo=x]",
                error_exn("No such variable in theorem: \"?typo\""),
            ),
            (
                "conjD1[of _ _ _]",
                error_exn("More instantiations than variables in theorem"),
            ),
        ] {
            assert_eq!(read(&context, text).err(), Some(err), "{text}");
        }
    }
}
