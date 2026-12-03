//! Ported from the term bindings of Isabelle2025's Pure/Isar/proof_context.ML (expand_binds,
//! prepare_patterns, simult_matches, prep_propp), Pure/variable.ML (bind_term, expand_binds),
//! Pure/more_unify.ML (matchers), Pure/envir.ML (expand_term) and Pure/term.ML
//! (replace_dummy_patterns, close_schematic_term), and of `let` in Pure/Isar/proof.ML (gen_bind).
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.
//!
//! An Isar step's `(is "pat")` and a `let ?x = "t"` bind schematic variables by matching: the
//! pattern is read with its `?x` free to bind and `_` matching anything, and then matched against
//! the proposition or term, by higher-order unification of the pattern with it. Zenon's patterns
//! are higher-order patterns such as `\\A x : ?P(x)`, which bind `?P` to an abstraction. A later
//! proposition that names `?x` reads the term bound to it, beta-reduced where `?P(c)` applies one.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::error::{Res, error_exn};
use crate::isar::inner_syntax::{Ast, parse_prop, parse_term, var_text};
use crate::isar::structured::{Proof, ProofBlock, StatedProp, Step};
use crate::isar::type_check::{CheckMode, NameScope, PropToCheck, check_terms};
use crate::pure::envir::{above, beta_norm, empty_envir, empty_tenv, norm_term};
use crate::pure::logic::{incr_indexes, strip_assums_concl, strip_params};
use crate::pure::pattern::{MatchEnv, first_order_match_pattern};
use crate::pure::table::fold_table;
use crate::pure::term::{
    Name, Term, TermNode, Typ, TypNode, abstract_over, add_vars, betapplys, exists_subterm,
    fastype_of, fold_aterms, fold_atyps, fold_types, fun_t, list_comb, map_atyps, map_types,
    maxidx_of_term, mk_abs, mk_app, mk_bound, mk_const, mk_free, mk_tvar, mk_var, prop_t,
    strip_comb, term_name,
};
use crate::pure::types::{empty_ty_env, match_types, norm_type, subst_type};
use crate::pure::unify::smash_unifiers;

pub const DUMMY_PATTERN: &str = "Pure.dummy_pattern";

pub type Indexname = (Name, i32);

/// Variable.binds_of: each bound variable's term and its type.
pub type TermBinds = HashMap<Indexname, (Typ, Term)>;

pub fn is_dummy_pattern(term: &Term) -> bool {
    matches!(&**term, TermNode::Const { name, .. } if &**name == DUMMY_PATTERN)
}

/// Term.replace_dummy_patterns over the terms in turn, from index 1 (prepare_dummies): a dummy
/// under binders becomes `?_dummy_` applied to them.
pub fn replace_dummy_patterns(terms: &[Term]) -> Vec<Term> {
    fn replace(binder_types: &[Typ], term: &Term, next: &mut i32) -> Term {
        match &**term {
            TermNode::Const { ty, .. } if is_dummy_pattern(term) => {
                let ty = binder_types
                    .iter()
                    .fold(ty.clone(), |range, domain| fun_t(domain.clone(), range));
                let var = mk_var("_dummy_", *next, ty);
                *next += 1;
                let count = binder_types.len();
                let args: Vec<_> = (0..count)
                    .rev()
                    .map(|index| mk_bound(i32::try_from(index).expect("few binders")))
                    .collect();
                list_comb(var, &args)
            }
            TermNode::Abs { name, ty, body, .. } => {
                let inner = [vec![ty.clone()], binder_types.to_vec()].concat();
                mk_abs(name.clone(), ty.clone(), replace(&inner, body, next))
            }
            TermNode::App { fun, arg, .. } => {
                let fun = replace(binder_types, fun, next);
                mk_app(fun, replace(binder_types, arg, next))
            }
            _ => term.clone(),
        }
    }
    let mut next = 1;
    terms
        .iter()
        .map(|term| replace(&[], term, &mut next))
        .collect()
}

pub fn expand_binds(binds: &TermBinds, term: &Term) -> Res<Term> {
    if binds.is_empty() {
        return Ok(term.clone());
    }
    fn expand(binds: &TermBinds, term: &Term) -> Res<Term> {
        let (head, args) = strip_comb(term);
        let args = args
            .iter()
            .map(|arg| expand(binds, arg))
            .collect::<Res<Vec<_>>>()?;
        if let TermNode::Abs { name, ty, body, .. } = &*head {
            let abs = mk_abs(name.clone(), ty.clone(), expand(binds, body)?);
            return Ok(list_comb(abs, &args));
        }
        if let TermNode::Var { name, index, ty } = &*head
            && let Some((bound_type, bound)) = binds.get(&(name.clone(), *index))
        {
            let Some(tyenv) = match_types(bound_type, ty, &empty_ty_env())? else {
                return Err(error_exn("expand_atom: ill-typed replacement"));
            };
            let atom = map_types(&mut |ty| subst_type(&tyenv, ty), bound);
            return Ok(betapplys(&atom, &args));
        }
        Ok(list_comb(head, &args))
    }
    beta_norm(&expand(binds, term)?)
}

/// Proof_Context.expand_binds outside a pattern: a variable nothing bound is an error.
pub fn reject_schematic(term: &Term) -> Res<()> {
    let mut unbound = None;
    exists_subterm(
        &mut |subterm| {
            if let TermNode::Var { name, index, .. } = &**subterm {
                unbound = Some(var_text(name, *index));
                return true;
            }
            false
        },
        term,
    );
    match unbound {
        Some(var) => Err(error_exn(format!("Unbound schematic variable: {var}"))),
        None => Ok(()),
    }
}

fn map_var_indexes(
    term: &Term,
    rename: &impl Fn(i32) -> i32,
    map_type: &mut impl FnMut(&Typ) -> Typ,
) -> Term {
    match &**term {
        TermNode::Var { name, index, ty } => mk_var(name.clone(), rename(*index), map_type(ty)),
        TermNode::Const { name, ty } => mk_const(name.clone(), map_type(ty)),
        TermNode::Free { name, ty } => mk_free(name.clone(), map_type(ty)),
        TermNode::Bound { .. } => term.clone(),
        TermNode::Abs { name, ty, body, .. } => mk_abs(
            name.clone(),
            map_type(ty),
            map_var_indexes(body, rename, map_type),
        ),
        TermNode::App { fun, arg, .. } => mk_app(
            map_var_indexes(fun, rename, map_type),
            map_var_indexes(arg, rename, map_type),
        ),
    }
}

fn matchers(pairs: &[(Term, Term)]) -> Res<Option<Vec<(Indexname, Term)>>> {
    if pairs.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let maxidx = pairs
        .iter()
        .fold(-1, |maxidx, (_, object)| maxidx_of_term(object, maxidx));
    let offset = maxidx + 1;
    let raised: Vec<(Term, Term)> = pairs
        .iter()
        .map(|(pattern, object)| (incr_indexes(&[], offset, pattern), object.clone()))
        .collect();
    let maxidx_raised = raised.iter().fold(-1, |maxidx, (pattern, object)| {
        maxidx_of_term(object, maxidx_of_term(pattern, maxidx))
    });
    let patterns: Vec<Term> = raised.iter().map(|(pattern, _)| pattern.clone()).collect();
    let pattern_vars = patterns
        .iter()
        .fold(Vec::new(), |vars, pattern| add_vars(pattern, vars));
    let lower = |index: i32| {
        if index > maxidx {
            index - offset
        } else {
            index
        }
    };
    let mut unifiers = smash_unifiers(&raised, &empty_envir(maxidx_raised))?;
    while let Some((envir, rest)) = unifiers.pull()? {
        unifiers = rest;
        if !above(&envir, maxidx) {
            continue;
        }
        let mut result = Vec::new();
        // Vars.fold visits in key order; simult_matches conses each, so the last comes first.
        for var in pattern_vars.iter().rev() {
            let TermNode::Var { name, index, ty } = &**var else {
                continue;
            };
            let ty = norm_type(&envir.tyenv, ty);
            let normalized = norm_term(&envir, &mk_var(name.clone(), *index, ty.clone()))?;
            if matches!(&*normalized, TermNode::Var { name: other, index: other_index, .. }
                if other == name && other_index == index)
            {
                continue;
            }
            let mut lower_type = |ty: &Typ| {
                map_atyps(
                    &mut |atom| match &**atom {
                        TypNode::TVar { name, index, sort } if *index > maxidx => {
                            mk_tvar(name.clone(), index - offset, sort.clone())
                        }
                        _ => atom.clone(),
                    },
                    ty,
                )
            };
            let term = map_var_indexes(&normalized, &lower, &mut lower_type);
            result.push(((name.clone(), lower(*index)), term));
        }
        return Ok(Some(result));
    }
    let mut env = MatchEnv {
        tyenv: empty_ty_env(),
        tenv: empty_tenv(),
    };
    for (pattern, object) in pairs {
        match first_order_match_pattern(pattern, object, &env)? {
            Some(matched) => env = matched,
            None => return Ok(None),
        }
    }
    Ok(Some(fold_table(
        |key, binding, mut result: Vec<(Indexname, Term)>| {
            result.insert(0, ((key.name.clone(), key.index), binding.term.clone()));
            result
        },
        &env.tenv,
        Vec::new(),
    )))
}

/// Proof_Context.simult_matches: the bindings that match every pattern with the term.
pub fn simult_matches(object: &Term, patterns: &[Term]) -> Res<Vec<(Indexname, Term)>> {
    let pairs: Vec<_> = patterns
        .iter()
        .map(|pattern| (pattern.clone(), object.clone()))
        .collect();
    matchers(&pairs)?.ok_or_else(|| error_exn("Pattern match failed!"))
}

/// Term.close_schematic_term without hidden polymorphism, which TLA+'s one type leaves out: the
/// term abstracted over its schematic variables.
fn close_schematic_term(term: &Term) -> Term {
    add_vars(term, Vec::new())
        .iter()
        .rev()
        .fold(term.clone(), |body, var| {
            let TermNode::Var { ty, .. } = &**var else {
                unreachable!("add_vars collects Vars")
            };
            mk_abs(term_name(var), ty.clone(), abstract_over(var, &body))
        })
}

pub fn bind_term(binds: &mut TermBinds, name: Indexname, term: &Term) -> Res<()> {
    let closed = close_schematic_term(term);
    let ty = fastype_of(&closed)?;
    binds.insert(name, (ty, closed));
    Ok(())
}

/// What a step's propositions read as, where the step stands in a proof.
#[derive(Clone)]
pub struct BindContext {
    pub scope: Rc<NameScope>,
    pub fixed: Rc<HashSet<Name>>,
    /// The types the statement gave the variables it fixes, which a proof reads them at.
    pub fixed_types: Rc<HashMap<Name, Typ>>,
    pub binds: TermBinds,
}

impl BindContext {
    pub fn new(scope: Rc<NameScope>, fixed: Rc<HashSet<Name>>) -> BindContext {
        BindContext {
            scope,
            fixed,
            fixed_types: Rc::new(HashMap::new()),
            binds: TermBinds::new(),
        }
    }

    pub fn with_fixed_types(self, fixed_types: HashMap<Name, Typ>) -> BindContext {
        BindContext {
            fixed_types: Rc::new(fixed_types),
            ..self
        }
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "only collects into a membership set"
    )]
    pub(super) fn fixed_tfrees(&self) -> HashSet<Name> {
        let mut names = HashSet::new();
        let mut collect_type = |ty: &Typ, ()| {
            fold_atyps(
                &mut |atom, ()| {
                    if let TypNode::TFree { name, .. } = &**atom {
                        names.insert(name.clone());
                    }
                },
                ty,
                (),
            );
        };
        for ty in self.fixed_types.values() {
            collect_type(ty, ());
        }
        for (ty, term) in self.binds.values() {
            collect_type(ty, ());
            fold_types(&mut collect_type, term, ());
        }
        names
    }

    pub(super) fn declare_term(&mut self, term: &Term) {
        let types = Rc::make_mut(&mut self.fixed_types);
        fold_aterms(
            &mut |atom, ()| {
                if let TermNode::Free { name, ty } = &**atom {
                    types.insert(name.clone(), ty.clone());
                }
            },
            term,
            (),
        );
    }

    pub(super) fn add_fixes(&mut self, fixes: &[(String, Option<String>)]) -> Res<()> {
        for (name, ty) in fixes {
            if self.fixed_types.contains_key(name.as_str())
                || !Rc::make_mut(&mut self.fixed).insert(name.as_str().into())
            {
                return Err(error_exn(format!("Duplicate fixed variable: {name}")));
            }
            if let Some(ty) = ty {
                Rc::make_mut(&mut self.fixed_types).insert(
                    name.as_str().into(),
                    super::inner_syntax::parse_context_type(ty)?,
                );
            }
        }
        Ok(())
    }

    pub(super) fn read_literal(&self, text: &str) -> Res<Term> {
        super::type_check::check_literal(
            &self.scope,
            self.to_check(parse_prop(text)?),
            CheckMode {
                pattern: false,
                binds: &self.binds,
                fixed_types: &self.fixed_types,
            },
        )
    }

    fn to_check(&self, ast: Rc<Ast>) -> PropToCheck {
        PropToCheck {
            ast,
            fixed: self.fixed.clone(),
        }
    }

    fn check(&self, asts: Vec<Rc<Ast>>, ty: Option<&Typ>, pattern: bool) -> Res<Vec<Term>> {
        let props: Vec<_> = asts.into_iter().map(|ast| self.to_check(ast)).collect();
        let mode = CheckMode {
            pattern,
            binds: &self.binds,
            fixed_types: &self.fixed_types,
        };
        check_terms(&self.scope, &props, ty, mode)
    }

    /// Auto_Bind.abs_params over the judgment's body, or (for ?dddot) its final argument.
    pub(super) fn bind_statement_part(
        &mut self,
        name: &str,
        prop: &Term,
        last_arg: bool,
    ) -> Res<()> {
        let key = (Name::from(name), 0);
        let concl = strip_assums_concl(prop);
        let body = concl
            .dest_app()
            .filter(|(head, _)| head.is_const_named("PredicateLogic.Trueprop"))
            .map_or(concl, |(_, arg)| arg);
        let body = if last_arg {
            let Some((_, arg)) = body.dest_app() else {
                self.binds.remove(&key);
                return Ok(());
            };
            arg
        } else {
            body
        };
        let term = strip_params(prop)
            .iter()
            .rev()
            .fold(body.clone(), |term, param| {
                mk_abs(param.name.clone(), param.ty.clone(), term)
            });
        bind_term(&mut self.binds, key, &term)
    }

    pub(super) fn bind_goal(&mut self, prop: &Term) -> Res<()> {
        self.bind_statement_part("thesis", prop, false)
    }

    /// Auto_Bind.facts, followed by the statement's explicit 'is' bindings.
    pub(super) fn bind_fact(&mut self, prop: &Term, explicit: &[Indexname]) -> Res<()> {
        for (name, last_arg) in [("dddot", true), ("this", false)] {
            if !explicit
                .iter()
                .any(|(bound, index)| &**bound == name && *index == 0)
            {
                self.bind_statement_part(name, prop, last_arg)?;
            }
        }
        Ok(())
    }

    /// Proof_Context.read_propp, then the bindings bound: the propositions are read together,
    /// each with the bindings before the step, then each one's patterns are read and matched
    /// with it, and what they bind holds from then on.
    pub fn read_propp(&mut self, stated: &[StatedProp]) -> Res<Vec<Term>> {
        self.read_stated_props(stated).map(|(props, _)| props)
    }

    pub(super) fn read_stated_props(
        &mut self,
        stated: &[StatedProp],
    ) -> Res<(Vec<Term>, Vec<Indexname>)> {
        let prop_type = prop_t();
        let asts = stated
            .iter()
            .map(|prop| parse_prop(&prop.prop))
            .collect::<Res<Vec<_>>>()?;
        let props = self.check(asts, Some(&prop_type), false)?;
        let bindings = self.bind_prop_patterns(&props, stated)?;
        Ok((props, bindings))
    }

    pub(super) fn bind_prop_patterns(
        &mut self,
        props: &[Term],
        stated: &[StatedProp],
    ) -> Res<Vec<Indexname>> {
        let mut binds = Vec::new();
        for (prop, stated) in props.iter().zip(stated) {
            if stated.patterns.is_empty() {
                continue;
            }
            let asts = stated
                .patterns
                .iter()
                .map(|pattern| parse_prop(pattern))
                .collect::<Res<Vec<_>>>()?;
            if let [ast] = asts.as_slice()
                && let Ast::Var { name, index } = &**ast
            {
                binds.push(((name.clone(), *index), prop.clone()));
                continue;
            }
            let patterns = self.check(asts, Some(&prop_t()), true)?;
            binds.extend(simult_matches(prop, &patterns)?);
        }
        binds
            .into_iter()
            .map(|(name, term)| {
                bind_term(&mut self.binds, name.clone(), &term)?;
                Ok(name)
            })
            .collect()
    }

    /// Proof.let_bind_cmd for one `let pattern = "term"`: the term is read with the bindings
    /// before it, the pattern at the term's type, and what matching binds holds from then on.
    pub fn let_bind(&mut self, pattern: &str, term: &str) -> Res<Term> {
        let term = self
            .check(vec![parse_term(term)?], None, false)?
            .pop()
            .expect("one term is checked");
        let ty = fastype_of(&term)?;
        let pattern = self.check(vec![parse_term(pattern)?], Some(&ty), true)?;
        for (name, bound) in simult_matches(&term, &pattern)? {
            bind_term(&mut self.binds, name, &bound)?;
        }
        Ok(term)
    }
}

/// The propositions each step states in a proof, read with the bindings in force where it
/// stands: a block's bindings end with it, and with each `next`, but a claim's patterns bind
/// inside its proof and after it, as generic_goal's result_binds do.
pub fn read_proof_props(context: &BindContext, proof: &Proof) -> Res<Vec<Vec<Term>>> {
    let mut result = Vec::new();
    if let Proof::Block(block) = proof {
        read_block(context, block, &mut result)?;
    }
    Ok(result)
}

fn read_block(context: &BindContext, block: &ProofBlock, result: &mut Vec<Vec<Term>>) -> Res<()> {
    for case in &block.cases {
        let mut inner = context.clone();
        for step in case {
            match step {
                Step::Fix(fixes) => inner.add_fixes(fixes)?,
                Step::Obtain { clause, .. } => {
                    inner.add_fixes(&clause.fixes)?;
                    result.push(inner.read_propp(&clause.props)?);
                }
                Step::Consider { clauses, .. } => {
                    for clause in clauses {
                        let mut branch = inner.clone();
                        branch.add_fixes(&clause.fixes)?;
                        result.push(branch.read_propp(&clause.props)?);
                    }
                }
                Step::Assume { props, .. } => result.push(inner.read_propp(props)?),
                Step::Claim { props, proof, .. } => {
                    result.push(inner.read_propp(props)?);
                    if let Proof::Block(nested) = proof {
                        read_block(&inner, nested, result)?;
                    }
                }
                Step::Let { pattern, term } => result.push(vec![inner.let_bind(pattern, term)?]),
                Step::Define {
                    variable, equation, ..
                } => {
                    let (_, fact) =
                        super::local_defs::Definition::read(&mut inner, variable, equation)?;
                    result.push(vec![fact.prop.clone()]);
                }
                Step::Case { .. }
                | Step::Chain(..)
                | Step::Calculate(..)
                | Step::Note(_)
                | Step::Sorry
                | Step::MlCommand(_) => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::structured::parse_proof;
    use crate::pure::term::{fun_ts, mk_type};
    use crate::tla::logic::load_logic;

    fn context() -> BindContext {
        let logic = load_logic();
        let scope = NameScope {
            consts: logic.consts.clone(),
            const_names: logic.const_names.clone(),
        };
        BindContext::new(Rc::new(scope), Rc::new(HashSet::new()))
    }

    fn stated(prop: &str, patterns: &[&str]) -> StatedProp {
        StatedProp {
            prop: prop.to_string(),
            patterns: patterns.iter().map(|pattern| pattern.to_string()).collect(),
        }
    }

    fn read(context: &mut BindContext, prop: &str) -> Term {
        context
            .read_propp(&[stated(prop, &[])])
            .unwrap_or_else(|error| panic!("{prop}: {error:?}"))
            .pop()
            .unwrap()
    }

    fn error_of<T>(result: Res<T>) -> String {
        match result {
            Ok(_) => panic!("expected an error"),
            Err(crate::error::Error::Isabelle(_, message)) => message,
            Err(other) => panic!("not an Isabelle error: {other:?}"),
        }
    }

    #[test]
    fn first_order_patterns_bind_the_parts() {
        let mut context = context();
        let props = context
            .read_propp(&[stated("a = b & c", &["?x & ?y"])])
            .unwrap();
        assert!(crate::pure::term::aconv(
            &props[0],
            &read(&mut context, "?x & ?y")
        ));
        assert!(crate::pure::term::aconv(
            &read(&mut context, "?x"),
            &read(&mut context, "a = b")
        ));
        assert!(crate::pure::term::aconv(
            &read(&mut context, "?y"),
            &read(&mut context, "c")
        ));
    }

    #[test]
    fn a_dummy_matches_anything_and_binds_nothing_named() {
        let mut context = context();
        context.read_propp(&[stated("a = b", &["_ = ?r"])]).unwrap();
        assert!(crate::pure::term::aconv(
            &read(&mut context, "?r"),
            &read(&mut context, "b")
        ));
        assert_eq!(
            error_of(context.read_propp(&[stated("_ = a", &[])])),
            "Illegal dummy pattern(s) in term"
        );
    }

    #[test]
    fn a_function_variable_binds_an_abstraction() {
        let mut context = context();
        context
            .read_propp(&[stated("\\A x : x = a & p(x)", &["\\A x : ?f(x)"])])
            .unwrap();
        let (ty, bound) = context.binds.get(&("f".into(), 0)).unwrap().clone();
        assert!(matches!(&*bound, TermNode::Abs { .. }));
        assert_eq!(crate::pure::term::binder_types(&ty).len(), 1);
        assert!(crate::pure::term::aconv(
            &read(&mut context, "?f(c)"),
            &read(&mut context, "c = a & p(c)")
        ));
    }

    #[test]
    fn a_pattern_that_does_not_match_fails() {
        let mut context = context();
        assert_eq!(
            error_of(context.read_propp(&[stated("a = b", &["?x & ?y"])])),
            "Pattern match failed!"
        );
        assert_eq!(
            error_of(context.read_propp(&[stated("?z", &[])])),
            "Unbound schematic variable: ?z"
        );
    }

    #[test]
    fn prop_binds_the_whole_proposition() {
        let mut context = context();
        context
            .read_propp(&[stated("a \\<Longrightarrow> b", &["PROP ?thesis"])])
            .unwrap();
        assert!(crate::pure::term::aconv(
            &read(&mut context, "PROP ?thesis"),
            &read(&mut context, "a \\<Longrightarrow> b")
        ));
    }

    #[test]
    fn let_binds_a_term_and_later_lets_read_it() {
        let mut context = context();
        context.let_bind("?s", "{a, b}").unwrap();
        context.let_bind("?t", "<<?s, c>>").unwrap();
        assert!(crate::pure::term::aconv(
            &read(&mut context, "?t = d"),
            &read(&mut context, "<<{a, b}, c>> = d")
        ));
    }

    #[test]
    fn bindings_end_with_their_block() {
        let proof = parse_proof(
            "proof -\n assume h: \"a & b\" (is \"?p & ?q\")\n have \"?p\" by blast\nnext\n have \"?q\" by blast\nqed",
        )
        .unwrap();
        let result = read_proof_props(&context(), &Proof::Block(proof));
        assert_eq!(error_of(result), "Unbound schematic variable: ?q");
    }

    macro_rules! proofs {
        ($($name:literal),* $(,)?) => {
            [$((
                $name,
                include_str!(concat!("../../../../../../tests/fixtures/zenon/proved/", $name, ".isar")),
                include_str!(concat!("../../../../../../tests/fixtures/zenon/proved/", $name, ".znn")),
            )),*]
        };
    }

    const PROOFS: [(&str, &str, &str); 20] = proofs!(
        "AtomicBakeryWithoutSMT-116",
        "AtomicBakeryWithoutSMT-414",
        "BubbleSort-14",
        "ByzPaxos-VoteProof-770",
        "EWD687a_proof-55",
        "EWD998PCal_proof-186",
        "EmptySetEqCases_proofs-630",
        "EmptySetEqCases_proofs-643",
        "FiniteSetTheorems_proofs-138",
        "FiniteSetTheorems_proofs-467",
        "FiniteSetTheorems_proofs-536",
        "FiniteSetTheorems_proofs-557",
        "FiniteSetTheorems_proofs-657",
        "NestedCdot_test-1",
        "SnapShot_test-142",
        "VoteProof-3",
        "VoteProof-429",
        "WellFoundedInduction_proofs-261",
        "bcastByz-720",
        "setEuclid_test-105",
    );

    fn read_checked(context: &BindContext, block: &ProofBlock, steps: &mut usize) -> Res<()> {
        for case in &block.cases {
            let mut inner = context.clone();
            for step in case {
                let (props, proof) = match step {
                    Step::Case { .. }
                    | Step::Fix(_)
                    | Step::Obtain { .. }
                    | Step::Consider { .. } => {
                        unreachable!("absent from the recorded Zenon proofs")
                    }
                    Step::Assume { props, .. } => (props, None),
                    Step::Claim { props, proof, .. } => (props, Some(proof)),
                    Step::Let { pattern, term } => {
                        let bound = inner.let_bind(pattern, term)?;
                        let read = inner.check(vec![parse_term(pattern)?], None, false)?;
                        assert!(crate::pure::term::aconv(&read[0], &bound), "let {pattern}");
                        *steps += 1;
                        continue;
                    }
                    Step::Define {
                        variable, equation, ..
                    } => {
                        super::super::local_defs::Definition::read(&mut inner, variable, equation)?;
                        continue;
                    }
                    Step::Chain(..)
                    | Step::Calculate(..)
                    | Step::Note(_)
                    | Step::Sorry
                    | Step::MlCommand(_) => continue,
                };
                let read = inner.read_propp(props)?;
                for (prop, stated) in read.iter().zip(props) {
                    for pattern in stated.patterns.iter().filter(|pattern| !has_dummy(pattern)) {
                        let instance = inner.read_propp(&[stated_text(pattern)])?.remove(0);
                        assert!(
                            crate::pure::term::aconv(
                                &crate::pure::envir::eta_contract(&instance),
                                &crate::pure::envir::eta_contract(prop)
                            ),
                            "{pattern} against {}",
                            stated.prop
                        );
                    }
                }
                *steps += read
                    .iter()
                    .zip(props)
                    .filter(|(_, stated)| stated.patterns.iter().any(|pattern| !has_dummy(pattern)))
                    .count();
                if let Some(Proof::Block(nested)) = proof {
                    read_checked(&inner, nested, steps)?;
                }
            }
        }
        Ok(())
    }

    fn fixed_types(obligation: &str) -> HashMap<Name, Typ> {
        let c = mk_type("PredicateLogic.c", Vec::new());
        let mut arities: HashMap<String, usize> = HashMap::new();
        let mut lists: Vec<(Option<String>, usize)> = Vec::new();
        let text = obligation.replace('(', " ( ").replace(')', " ) ");
        for token in text.split_whitespace() {
            match token {
                "(" => {
                    if let Some(list) = lists.last_mut() {
                        list.1 += 1;
                    }
                    lists.push((None, 0));
                }
                ")" => {
                    if let Some((Some(head), count)) = lists.pop() {
                        let arity = arities.entry(head).or_default();
                        *arity = (*arity).max(count.saturating_sub(1));
                    }
                }
                _ => {
                    if token.starts_with("a_") {
                        arities.entry(token.to_string()).or_default();
                    }
                    if let Some(list) = lists.last_mut() {
                        if list.1 == 0 && token.starts_with("a_") {
                            list.0 = Some(token.to_string());
                        }
                        list.1 += 1;
                    }
                }
            }
        }
        arities
            .into_iter()
            .map(|(name, arity)| (Name::from(name), fun_ts(&vec![c.clone(); arity], c.clone())))
            .collect()
    }

    fn has_dummy(pattern: &str) -> bool {
        let bytes = pattern.as_bytes();
        let id = |index: Option<usize>| {
            index
                .and_then(|index| bytes.get(index))
                .is_some_and(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'\''))
        };
        (0..bytes.len())
            .any(|index| bytes[index] == b'_' && !id(index.checked_sub(1)) && !id(Some(index + 1)))
    }

    fn stated_text(prop: &str) -> StatedProp {
        stated(prop, &[])
    }

    /// Every Zenon proof binds its patterns, read in the context its obligation's lemma makes:
    /// all but two read to the end, and those two stop at Zenon's ` -.` for arith.minus, which
    /// no theory of Isabelle/TLA+ declares, so Isabelle rejects them too, never at a pattern.
    #[test]
    fn every_zenon_pattern_binds() {
        let unreadable = ["VoteProof-3", "bcastByz-720"];
        for (name, text, obligation) in PROOFS {
            let body = text
                .split("(* BEGIN-PROOF *)")
                .nth(1)
                .and_then(|rest| rest.split("(* END-PROOF *)").next())
                .unwrap_or(text);
            let proof = parse_proof(body).unwrap_or_else(|error| panic!("{name}: {error:?}"));
            let mut steps = 0;
            let context = context().with_fixed_types(fixed_types(obligation));
            match read_checked(&context, &proof, &mut steps) {
                Ok(()) => assert!(!unreadable.contains(&name) && steps > 5, "{name}: {steps}"),
                Err(crate::error::Error::Isabelle(_, message)) => assert!(
                    unreadable.contains(&name) && message == "Inner syntax error at: .",
                    "{name}: {message}"
                ),
                Err(other) => panic!("{name}: {other:?}"),
            }
        }
    }
}
