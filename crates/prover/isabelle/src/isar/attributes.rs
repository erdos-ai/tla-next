//! The theorem attributes of Zenon's Isar proofs, from Isabelle2025's Pure/Tools/rule_insts.ML
//! (of_rule and where_rule) and Pure/drule.ML (OF). Copyright (c) 1986-2025 University of
//! Cambridge, Technische Universitaet Muenchen, and contributors, see LICENSE.

use std::rc::Rc;

use super::inner_syntax::{Ast, parse_context_type, parse_prop, parse_term, scan_var, var_text};
use super::local_defs::{Direction, init_simpset};
use super::method::{ProofContext, resolve_fact, syntax_error};
use super::structured::FactRef;
use super::theory::{OuterParser, OuterToken, OuterTokenKind};
use super::type_check::{CheckMode, PropToCheck, check_inst_terms};
use crate::error::{Error, Res, error_exn, thm_exn};
use crate::pure::conv::fconv_rule;
use crate::pure::drule::{
    asm_rl, comp_incr, gen_all, multi_resolves, norm_hhf_eq, symmetric_thm, theorem_variables,
    zero_var_indexes,
};
use crate::pure::name::{clean_index, empty_name_context, variant_name};
use crate::pure::raw_simplifier::{SimpContext, add_simps, clear_simpset};
use crate::pure::rewriter::{RewriteMode, rewrite_conv, simple_prover};
use crate::pure::seq::chop_seq;
use crate::pure::simplifier::simp_thm;
use crate::pure::term::{
    Name, Term, Typ, TypNode, add_vars, betapplys, binder_types, empty_sort, eq_typ, exists_type,
    fastype_of, fold_atyps, fun_ts, mk_abs, mk_free, mk_tvar, mk_var, prop_t,
};
use crate::pure::thm::{
    Instantiation, Thm, adjust_maxidx, concl_of, generalize_types_and_terms, instantiate,
    instantiate_types, rsn, symmetric,
};
use crate::pure::types::{empty_ty_env, match_types};
use crate::tla::classical_setup::get_fact;
use crate::tla::logic::load_logic;

impl From<&str> for FactRef {
    fn from(name: &str) -> Self {
        Self {
            literal: false,
            name: name.into(),
            selection: Vec::new(),
            attributes: Vec::new(),
        }
    }
}

fn is_symbol(token: Option<&OuterToken>, symbol: &str) -> bool {
    token.is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
}

pub(super) fn read_fact_ref(tokens: &[OuterToken], position: &mut usize) -> Res<FactRef> {
    let token = tokens
        .get(*position)
        .filter(|token| {
            matches!(
                token.kind,
                OuterTokenKind::Word | OuterTokenKind::String | OuterTokenKind::Cartouche
            )
        })
        .ok_or_else(|| syntax_error(tokens.get(*position)))?;
    let literal = token.kind == OuterTokenKind::Cartouche;
    let name = token.text.clone();
    *position += 1;
    let mut args = Args {
        tokens,
        position: *position,
    };
    let selection = if literal {
        Vec::new()
    } else {
        args.selection()?
    };
    *position = args.position;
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
    Ok(FactRef {
        literal,
        name,
        selection,
        attributes,
    })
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

    fn natural(&mut self) -> Option<usize> {
        let token = self.peek()?;
        if token.kind != OuterTokenKind::Word || !token.text.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let n = token.text.parse().ok()?;
        self.position += 1;
        Some(n)
    }

    fn optional_int(&mut self, default: i32) -> Res<i32> {
        if self.at_end() {
            return Ok(default);
        }
        let negative = self.take_symbol("-");
        let n = self
            .natural()
            .and_then(|n| i32::try_from(n).ok())
            .ok_or_else(|| syntax_error(self.peek()))?;
        Ok(if negative { -n } else { n })
    }

    fn selection(&mut self) -> Res<Vec<(usize, Option<usize>)>> {
        let mut selection = Vec::new();
        if self.take_symbol("(") {
            let Some(mut first) = self.natural() else {
                self.position -= 1;
                return Ok(selection);
            };
            loop {
                let last = if self.take_symbol("-") {
                    self.natural()
                } else {
                    Some(first)
                };
                selection.push((first, last));
                if self.take_symbol(")") {
                    break;
                }
                if !self.take_symbol(",") {
                    return Err(syntax_error(self.peek()));
                }
                first = self.natural().ok_or_else(|| syntax_error(self.peek()))?;
            }
        }
        Ok(selection)
    }

    fn at_end(&self) -> bool {
        self.peek().is_none() || is_symbol(self.peek(), ",")
    }

    fn embedded(&mut self) -> Res<String> {
        let token = self.peek().ok_or_else(|| syntax_error(None))?;
        if token.kind == OuterTokenKind::Symbol || self.word("for") || self.word("and") {
            return Err(syntax_error(Some(token)));
        }
        let text = token.text.clone();
        self.position += 1;
        Ok(text)
    }

    fn of(&mut self) -> Res<Attribute> {
        let mut insts = Vec::new();
        let mut conclusion = false;
        let mut position = 0;
        while !self.at_end() && !self.word("for") {
            if self.word("concl") && is_symbol(self.tokens.get(self.position + 1), ":") {
                if conclusion {
                    return Err(syntax_error(self.peek()));
                }
                self.position += 2;
                conclusion = true;
                position = 0;
                continue;
            }
            let skip = self.word("_");
            let text = self.embedded()?;
            insts.push((
                Selector::Position {
                    conclusion,
                    position,
                },
                (!skip).then_some(text),
            ));
            position += 1;
        }
        Ok(Attribute::Instantiate(insts, self.fixes()?))
    }

    fn named(&mut self) -> Res<Attribute> {
        let mut insts = Vec::new();
        loop {
            if !self.peek().is_some_and(|token| {
                matches!(token.kind, OuterTokenKind::Var | OuterTokenKind::Word)
            }) {
                return Err(syntax_error(self.peek()));
            }
            let raw = self.embedded()?;
            let raw = raw.strip_prefix('?').unwrap_or(&raw);
            if !raw
                .trim_start_matches('\'')
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_alphabetic)
            {
                return Err(error_exn("Expected a schematic variable"));
            }
            let (name, index, end) = scan_var(raw, 0);
            if end != raw.len() || !self.take_symbol("=") {
                return Err(syntax_error(self.peek()));
            }
            insts.push((Selector::Named(name, index), Some(self.embedded()?)));
            if !self.word("and") {
                break;
            }
            self.position += 1;
        }
        Ok(Attribute::Instantiate(insts, self.fixes()?))
    }

    fn fixes(&mut self) -> Res<Vec<Fix>> {
        if !self.word("for") {
            return Ok(Vec::new());
        }
        let mut parser = OuterParser {
            tokens: self.tokens.to_vec(),
            position: self.position + 1,
        };
        let raw = super::structured::fixes(&mut parser)?;
        self.position = parser.position;
        let mut fixes = Vec::<Fix>::new();
        for (name, ty) in raw {
            if !matches!(&*parse_term(&name)?, Ast::Name(n) if n.as_ref() == name && !name.contains('.'))
            {
                return Err(error_exn(format!("Bad fixed variable: {name}")));
            }
            if fixes.iter().any(|fix| fix.name.as_ref() == name) {
                return Err(error_exn(format!("Duplicate fixed variable: {name}")));
            }
            fixes.push(Fix {
                name: name.into(),
                ty: ty.as_deref().map(parse_context_type).transpose()?,
            });
        }
        Ok(fixes)
    }

    fn facts(&mut self, context: &ProofContext) -> Res<Vec<Thm>> {
        let mut facts = Vec::new();
        while !self.at_end() {
            let fact = read_fact_ref(self.tokens, &mut self.position)?;
            facts.extend(resolve_fact(context, &fact)?);
        }
        Ok(facts)
    }

    fn mode(&mut self) -> Res<Option<String>> {
        if !self.take_symbol("(") {
            return Ok(None);
        }
        let mode = self.embedded()?;
        if !self.take_symbol(")") {
            return Err(syntax_error(self.peek()));
        }
        Ok(Some(mode))
    }

    fn attribute(&mut self, context: &ProofContext, evaluate: bool) -> Res<Option<Attribute>> {
        if !self.peek().is_some_and(|t| t.kind == OuterTokenKind::Word) {
            return Err(syntax_error(self.peek()));
        }
        let name = self.embedded()?;
        let read: fn(&mut Self, &ProofContext) -> Res<Attribute> = match name.as_str() {
            "of" => |args, _| args.of(),
            "where" => |args, _| args.named(),
            "OF" => |args, context| Ok(Attribute::Of(args.facts(context)?)),
            "THEN" => |args, context| {
                let index = if args.take_symbol("[") {
                    let index = args
                        .natural()
                        .and_then(|n| i32::try_from(n).ok())
                        .ok_or_else(|| syntax_error(args.peek()))?;
                    if !args.take_symbol("]") {
                        return Err(syntax_error(args.peek()));
                    }
                    index
                } else {
                    1
                };
                let fact = read_fact_ref(args.tokens, &mut args.position)?;
                let [target] = &*resolve_fact(context, &fact)? else {
                    return Err(error_exn("Expected a single theorem"));
                };
                Ok(Attribute::Then(index, target.clone()))
            },
            "folded" => {
                |args, context| Ok(Attribute::Rewrite(Direction::Fold, args.facts(context)?))
            }
            "unfolded" => {
                |args, context| Ok(Attribute::Rewrite(Direction::Unfold, args.facts(context)?))
            }
            "elim_format" => |_, _| Ok(Attribute::ElimFormat),
            "rotated" => |args, _| Ok(Attribute::Rotated(args.optional_int(1)?)),
            "consumes" => |args, _| Ok(Attribute::Consumes(args.optional_int(1)?)),
            "swapped" => |_, _| Ok(Attribute::Swapped),
            "rename_abs" => |args, _| {
                let mut names = Vec::new();
                while !args.at_end() {
                    let skip = args.word("_");
                    let name = args.embedded()?;
                    names.push((!skip).then(|| name.into()));
                }
                Ok(Attribute::RenameAbs(names))
            },
            "symmetric" => |_, _| Ok(Attribute::Symmetric),
            "simplified" => |args, context| {
                let (simprem, useprem) = match args.mode()?.as_deref() {
                    None => (true, true),
                    Some("no_asm") => (false, false),
                    Some("no_asm_use") => (true, false),
                    Some("no_asm_simp") => (false, true),
                    Some(_) => return Err(syntax_error(args.peek())),
                };
                Ok(Attribute::Simplified(
                    RewriteMode {
                        simprem,
                        useprem,
                        mutsimp: simprem && useprem,
                    },
                    args.facts(context)?,
                ))
            },
            "rule_format" => |args, _| match args.mode()?.as_deref() {
                Some("no_asm") => Ok(Attribute::RuleFormat(false)),
                None => Ok(Attribute::RuleFormat(true)),
                Some(_) => Err(syntax_error(args.peek())),
            },
            _ => {
                return Err(Error::Unsupported(format!(
                    "Isabelle's {name} fact attribute"
                )));
            }
        };
        if evaluate {
            return read(self, context).map(Some);
        }
        let mut closing = Vec::new();
        while let Some(token) = self.peek() {
            if closing.is_empty() && self.at_end() {
                break;
            }
            if token.kind == OuterTokenKind::Symbol {
                match token.text.as_str() {
                    "(" => closing.push(")"),
                    "[" => closing.push("]"),
                    ")" | "]" if closing.pop() != Some(token.text.as_str()) => {
                        return Err(syntax_error(Some(token)));
                    }
                    _ => {}
                }
            }
            self.position += 1;
        }
        if !closing.is_empty() {
            return Err(syntax_error(None));
        }
        Ok(None)
    }
}

struct Fix {
    name: Name,
    ty: Option<Typ>,
}

enum Selector {
    Position { conclusion: bool, position: usize },
    Named(Name, i32),
}

enum Attribute {
    Instantiate(Vec<(Selector, Option<String>)>, Vec<Fix>),
    Then(i32, Thm),
    Of(Vec<Thm>),
    Symmetric,
    ElimFormat,
    Rotated(i32),
    Consumes(i32),
    Swapped,
    RenameAbs(Vec<Option<Name>>),
    Rewrite(Direction, Vec<Thm>),
    RuleFormat(bool),
    Simplified(RewriteMode, Vec<Thm>),
}

fn unique_resolution(name: &str, facts: &[Thm], rules: &[Thm]) -> Res<Thm> {
    let (results, _) = chop_seq(2, &multi_resolves(facts, rules))?;
    match &*results {
        [one] => Ok(one.clone()),
        [] => Err(thm_exn(format!("{name}: no unifiers"))),
        _ => Err(thm_exn(format!("{name}: multiple unifiers"))),
    }
}

fn rename_abs(names: &mut std::slice::Iter<'_, Option<Name>>, term: &Term) -> Term {
    use crate::pure::term::{TermNode, mk_app};
    if names.len() == 0 {
        return term.clone();
    }
    match &**term {
        TermNode::App { fun, arg, .. } => mk_app(rename_abs(names, fun), rename_abs(names, arg)),
        TermNode::Abs { name, ty, body, .. } => {
            let name = names.next().unwrap().as_ref().unwrap_or(name).clone();
            mk_abs(name, ty.clone(), rename_abs(names, body))
        }
        _ => term.clone(),
    }
}

impl Attribute {
    fn apply(&self, context: &ProofContext, rule: &Thm) -> Res<Thm> {
        match self {
            Self::Then(index, target) => rsn(rule, *index, target),
            Self::Of(facts) => unique_resolution("OF", facts, std::slice::from_ref(rule)),
            Self::Instantiate(insts, fixes) => apply_insts(context, rule, insts, fixes, None)
                .map(|instantiated| instantiated.with_consumes(rule.consumes)),
            Self::Rewrite(dir, definitions) => dir.rewrite_rule(definitions, rule),
            Self::Consumes(n) => {
                let count = if *n < 0 {
                    crate::pure::thm::nprems(rule)
                        .checked_sub(n.unsigned_abs() as usize)
                        .ok_or_else(|| {
                            Error::Unsupported("Isabelle's malformed consumes tag".into())
                        })?
                } else {
                    *n as usize
                };
                Ok(rule.with_consumes(count))
            }
            Self::Swapped => rsn(rule, 2, &context.classical.data.swap),
            Self::RenameAbs(names) => {
                let mut names = names.iter();
                let prop = rename_abs(&mut names, &rule.prop);
                if names.next().is_some() {
                    return Err(error_exn("More names than abstractions in theorem"));
                }
                crate::pure::thm::renamed_prop(prop, rule)
            }
            Self::ElimFormat => crate::pure::drule::make_elim(rule),
            Self::Rotated(n) => crate::pure::thm::permute_prems(0, *n, rule),
            Self::Symmetric => {
                let logic = load_logic();
                let rules = [
                    get_fact(&logic, "Tuples.converseD")?,
                    get_fact(&logic, "PredicateLogic.not_sym")?,
                    get_fact(&logic, "PredicateLogic.sym")?,
                    symmetric_thm(),
                ];
                zero_var_indexes(&unique_resolution(
                    "symmetric",
                    std::slice::from_ref(rule),
                    &rules,
                )?)
            }
            Self::RuleFormat(full) => {
                let logic = load_logic();
                let rules = [
                    symmetric(&get_fact(&logic, "PredicateLogic.atomize_imp")?)?,
                    symmetric(&get_fact(&logic, "PredicateLogic.atomize_all")?)?,
                    norm_hhf_eq(),
                ];
                let convert = rewrite_conv(
                    RewriteMode {
                        simprem: *full,
                        useprem: false,
                        mutsimp: false,
                    },
                    Rc::new(simple_prover),
                    init_simpset(&rules)?,
                );
                zero_var_indexes(&gen_all(&fconv_rule(&convert, rule)?)?)
            }
            Self::Simplified(mode, facts) => {
                let mut simp = SimpContext {
                    simpset: context.simpset.clone(),
                    bounds: 0,
                };
                if !facts.is_empty() {
                    simp.simpset = clear_simpset(&simp.simpset);
                    simp.simpset = add_simps(&simp, facts)?;
                }
                simp_thm(*mode, &simp, rule)
            }
        }
    }
}

pub(in crate::isar) fn fixes_end(tokens: &[OuterToken], position: usize) -> Res<usize> {
    let mut args = Args { tokens, position };
    args.fixes()?;
    Ok(args.position)
}

pub(in crate::isar) fn named_insts_end(tokens: &[OuterToken], position: usize) -> Res<usize> {
    let end = tokens[position..]
        .iter()
        .position(|t| t.kind == OuterTokenKind::Word && t.text == "in")
        .map_or(tokens.len(), |n| n + position);
    let mut args = Args {
        tokens: &tokens[..end],
        position,
    };
    args.named()?;
    Ok(args.position)
}

struct Focus<'a> {
    goal: &'a Term,
    maxidx: i32,
    params: Vec<Term>,
}

pub(in crate::isar) fn instantiate_goal_rule(
    context: &ProofContext,
    rule: &Thm,
    tokens: &[OuterToken],
    goal: &Term,
    maxidx: i32,
) -> Res<Thm> {
    let mut args = Args {
        tokens,
        position: 0,
    };
    let Attribute::Instantiate(insts, fixes) = args.named()? else {
        unreachable!()
    };
    let mut context = context.clone();
    let binds = Rc::make_mut(&mut context.bind_context);
    let names: Vec<_> = crate::pure::term::strip_all_vars(goal)
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let used = crate::pure::term::add_free_names(goal, Vec::new());
    let names = crate::pure::name::variant_list(&used, &names);
    let params: Vec<_> = names
        .into_iter()
        .zip(crate::pure::term::strip_all_vars(goal))
        .map(|(name, (_, ty))| {
            Rc::make_mut(&mut binds.fixed).insert(name.clone());
            Rc::make_mut(&mut binds.fixed_types).insert(name.clone(), ty.clone());
            mk_free(name, ty)
        })
        .collect();
    let focus = Focus {
        goal,
        maxidx,
        params,
    };
    apply_insts(&context, rule, &insts, &fixes, Some(&focus))
}

fn apply_insts(
    context: &ProofContext,
    rule: &Thm,
    insts: &[(Selector, Option<String>)],
    fixes: &[Fix],
    focus: Option<&Focus<'_>>,
) -> Res<Thm> {
    let mut tyenv = empty_ty_env();
    let mut type_parameters = Vec::new();
    let mut collect_tfrees = |ty: &Typ| {
        fold_atyps(
            &mut |atom, ()| {
                if let TypNode::TFree { name, .. } = &**atom
                    && !type_parameters.contains(name)
                {
                    type_parameters.push(name.clone());
                }
            },
            ty,
            (),
        )
    };
    for ty in fixes.iter().filter_map(|fix| fix.ty.as_ref()) {
        collect_tfrees(ty);
    }
    for (selector, text) in insts {
        if let Selector::Named(name, index) = selector
            && name.starts_with('\'')
        {
            let var = mk_tvar(name.clone(), *index, empty_sort());
            let mut occurs =
                |ty: &Typ| fold_atyps(&mut |atom, found| found || eq_typ(atom, &var), ty, false);
            if !std::iter::once(&rule.prop)
                .chain(rule.tpairs.iter().flat_map(|(a, b)| [a, b]))
                .any(|t| exists_type(&mut occurs, t))
            {
                return Err(error_exn(format!(
                    "No such type variable in theorem: {}",
                    var_text(name, *index)
                )));
            }
            let ty = parse_context_type(text.as_deref().expect("named instantiation"))?;
            collect_tfrees(&ty);
            tyenv = match_types(&var, &ty, &tyenv)?
                .ok_or_else(|| error_exn("Conflicting type instantiations"))?;
        }
    }
    let rule = instantiate_types(&tyenv, rule);
    let vars = theorem_variables(&rule);
    let mut conclusion_vars = add_vars(concl_of(&rule), Vec::new());
    conclusion_vars.reverse();
    let mut terms = Vec::new();
    for (selector, text) in insts {
        let var = match selector {
            Selector::Named(name, _) if name.starts_with('\'') => continue,
            Selector::Named(name, index) => vars
                .iter()
                .find(|var| var.name() == Some(name) && var.index() == Some(*index))
                .ok_or_else(|| {
                    error_exn(format!(
                        "No such variable in theorem: \"{}\"",
                        var_text(name, *index)
                    ))
                })?,
            Selector::Position {
                conclusion,
                position,
            } => (if *conclusion { &conclusion_vars } else { &vars })
                .get(*position)
                .ok_or_else(|| error_exn("More instantiations than variables in theorem"))?,
        };
        if let Some(text) = text {
            terms.push((var.clone(), text.clone()));
        }
    }
    if !type_parameters.is_empty() {
        let fixed = context.bind_context.fixed_tfrees();
        type_parameters.retain(|name| !fixed.contains(name));
    }
    instantiate_rule(context, &rule, terms, fixes, &type_parameters, focus)
}

pub(super) fn instantiate_terms(
    context: &ProofContext,
    rule: &Thm,
    insts: Vec<(Term, String)>,
) -> Res<Thm> {
    instantiate_rule(context, rule, insts, &[], &[], None)
}

fn instantiate_rule(
    context: &ProofContext,
    rule: &Thm,
    insts: Vec<(Term, String)>,
    fixes: &[Fix],
    type_parameters: &[Name],
    focus: Option<&Focus<'_>>,
) -> Res<Thm> {
    let binds = &context.bind_context;
    let fix_types = fixes
        .iter()
        .map(|fix| {
            fix.ty
                .clone()
                .unwrap_or_else(|| mk_tvar(format!(":for:{}", fix.name), 0, empty_sort()))
        })
        .collect::<Vec<_>>();
    let mut props = Vec::new();
    let mut types: Vec<Typ> = Vec::new();
    for (var, text) in &insts {
        let ty = var.ty().expect("a schematic variable");
        let ast = if eq_typ(ty, &prop_t()) {
            parse_prop(text)?
        } else {
            parse_term(text)?
        };
        let ast = fixes.iter().rev().fold(ast, |body, fix| {
            Rc::new(Ast::Abs {
                name: fix.name.clone(),
                ty: fix.ty.clone(),
                body,
            })
        });
        props.push(PropToCheck {
            ast,
            fixed: binds.fixed.clone(),
        });
        types.push(fun_ts(&fix_types, ty.clone()));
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
        rule.maxidx + 1,
    )?;
    let parameters = if let Some(term) = terms.first() {
        fixes
            .iter()
            .zip(binder_types(&fastype_of(term)?))
            .map(|(fix, ty)| mk_free(format!(":for:{}", fix.name), ty))
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    let mut tyenv = empty_ty_env();
    let mut instances = Vec::new();
    for ((var, _), term) in insts.into_iter().zip(terms) {
        let term = betapplys(&term, &parameters);
        let ty = var.ty().expect("a schematic variable");
        let inferred = fastype_of(&term)?;
        tyenv = match_types(ty, &inferred, &tyenv)?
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
    let rule = instantiate_types(&tyenv, rule);
    let rule = if let Some(focus) = focus {
        let inc = focus.maxidx + 1;
        let types: Vec<_> = focus
            .params
            .iter()
            .map(|p| p.ty().unwrap().clone())
            .collect();
        let fixed: Vec<_> = fixed_dummies
            .iter()
            .cloned()
            .chain(parameters.iter().map(|p| p.name().unwrap().clone()))
            .collect();
        for inst in &mut instances {
            let var = &inst.variable;
            inst.variable = mk_var(
                var.name().unwrap().clone(),
                var.index().unwrap() + inc,
                fun_ts(
                    &types,
                    crate::pure::logic::incr_tvar(inc, var.ty().unwrap()),
                ),
            );
            let term = crate::pure::logic::incr_indexes_fixed(&fixed, &types, inc, 0, &inst.term);
            inst.term = focus.params.iter().rev().fold(term, |term, param| {
                mk_abs(
                    param.name().unwrap().clone(),
                    param.ty().unwrap().clone(),
                    crate::pure::term::abstract_over(param, &term),
                )
            });
        }
        crate::pure::thm::lift_rule(focus.goal, focus.maxidx, &rule)
    } else {
        rule
    };
    let normalized = adjust_maxidx(&comp_incr(&instantiate(&instances, &rule)?, &asm_rl())?);
    let export_index = normalized.maxidx + 1;
    fixed_dummies.extend(
        parameters
            .iter()
            .map(|p| p.name().expect("a fixed parameter").clone()),
    );
    let exported =
        generalize_types_and_terms(type_parameters, &fixed_dummies, export_index, &normalized)?;
    if fixes.is_empty() {
        return Ok(exported);
    }
    let vars = theorem_variables(&exported);
    let mut rename = Vec::new();
    let mut used = empty_name_context();
    for (parameter, fix) in parameters.iter().zip(fixes) {
        let external = if context.is_body {
            loop {
                let (candidate, next) = variant_name(&fix.name, &used);
                used = next;
                if !binds.fixed.contains(&candidate) && !binds.fixed_types.contains_key(&candidate)
                {
                    break format!("{candidate}__");
                }
            }
        } else {
            fix.name.to_string()
        };
        let Some(var) = vars
            .iter()
            .find(|v| v.name() == parameter.name() && v.index() == Some(export_index))
        else {
            continue;
        };
        let (base, suffix) = clean_index(&external);
        rename.push(Instantiation {
            variable: var.clone(),
            term: mk_var(
                base,
                export_index + i32::try_from(suffix).expect("a variable suffix"),
                var.ty().expect("an exported parameter").clone(),
            ),
        });
    }
    instantiate(&rename, &exported)
}

pub(super) fn select_facts(reference: &FactRef, facts: Vec<Thm>) -> Res<Vec<Thm>> {
    if reference.selection.is_empty() {
        return Ok(facts);
    }
    let mut selected = Vec::new();
    for &(first, last) in &reference.selection {
        let last = last.unwrap_or(facts.len());
        if first == 0 || last < first || last > facts.len() {
            return Err(error_exn(format!(
                "Bad selection for fact {}",
                reference.name
            )));
        }
        selected.extend_from_slice(&facts[first - 1..last]);
    }
    Ok(selected)
}

pub(super) fn apply_attributes(
    context: &ProofContext,
    facts: Vec<Thm>,
    tokens: &[OuterToken],
) -> Res<Vec<Thm>> {
    let mut args = Args {
        tokens,
        position: 0,
    };
    let mut facts = facts;
    while args.peek().is_some() {
        if let Some(attribute) = args.attribute(context, !facts.is_empty())? {
            facts = facts
                .iter()
                .map(|fact| attribute.apply(context, fact))
                .collect::<Res<_>>()?;
        }
        if args.peek().is_some() && (!args.take_symbol(",") || args.peek().is_none()) {
            return Err(syntax_error(args.peek()));
        }
    }
    Ok(facts)
}

#[cfg(test)]
mod tests {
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
    use std::collections::{HashMap, HashSet};

    fn read(context: &ProofContext, text: &str) -> Res<Thm> {
        let fact = read_fact_ref(&tokenize(text)?, &mut 0)?;
        Ok(resolve_fact(context, &fact)?.pop().unwrap())
    }

    #[test]
    fn certifies_attributed_proofs() {
        for lemma in [
            r#"lemma test: fixes x y assumes eq: "x == y" and h: "x" shows "y" by (rule h[unfolded eq])"#,
            r#"lemma test: fixes x y assumes eq: "x == y" and h: "y" shows "x" by (rule h[folded eq])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[of v for v])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[of y for y::"'b"])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[where ?'a=c])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[where 'a="'b"])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[of y for y, where y4=x])"#,
            r#"lemma test: fixes x y assumes e: "x = y" shows "y = x" by (rule e[symmetric])"#,
            r#"lemma test: fixes x y assumes e: "x ~= y" shows "y ~= x" by (rule e[symmetric])"#,
            r#"lemma test: fixes x y assumes e: "x == y" shows "y == x" by (rule e[symmetric])"#,
            r#"lemma test: fixes p q assumes h: "p & q" shows "q" by (rule h[THEN conjD2])"#,
            r#"lemma test: fixes p q assumes p: "p" and q: "q" shows "p & q" by (rule q[THEN [2] conjI, OF p])"#,
            r#"lemma test: fixes p q assumes h: "p => q" and p: "p" shows "q" by (rule h[rule_format, OF p])"#,
            r#"lemma test: fixes p assumes h: "TRUE & p" shows "p" by (rule h[simplified])"#,
            r#"lemma test: fixes x y assumes e: "x == y" and h: "x" shows "y" by (rule h[simplified e])"#,
            r#"lemma test: fixes p q assumes h: "p & q" shows "p" by (rule conjD1[where A=x for x::c, OF h])"#,
            r#"lemma test: fixes p q assumes h: "p & q" shows "p" by (rule conjD1[of x y for x and y, OF h])"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "q & p" by (rule conjI[OF assms(2,1)])"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[where 'a=c])"#,
            r#"lemma test: fixes p q assumes h: "p => q" and p: "p" shows "q" by (rule h[rule_format (no_asm), OF p])"#,
            r#"lemma test: fixes x y assumes e: "x == y" and h: "x" shows "y" by (rule h[simplified (no_asm) e])"#,
            r#"lemma test: fixes x y assumes e: "x == y" and h: "x" shows "y" by (rule h[simplified (no_asm_use) e])"#,
            r#"lemma test: fixes x y assumes e: "x == y" and h: "x" shows "y" by (rule h[simplified (no_asm_simp) e])"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "p & q" by (rule conjI[OF assms(1-2)])"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "p & q" by (rule conjI[OF assms(1-)])"#,
            r#"lemma test: shows "TRUE" using nothing[symmetric] by (rule trueI)"#,
            r#"lemma test: shows "TRUE" using nothing[THEN missing, simplified (no_asm)] by (rule trueI)"#,
        ] {
            let theory = format!("theory Attributes imports Constant Zenon begin\n{lemma}\nend");
            let result = crate::decide(
                &theory,
                &prove_decide::Limits::new(f64::INFINITY, None, None),
            )
            .unwrap();
            assert_eq!(result.verdict, prove_decide::Verdict::Unsat, "{lemma}");
        }
    }

    #[test]
    fn rejects_invalid_attributed_proofs() {
        for lemma in [
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[of y for y, where y2=x])"#,
            r#"lemma test: fixes x y assumes eq: "x == y" and h: "x" shows "FALSE" by (rule h[unfolded eq])"#,
            r#"lemma test: fixes x y assumes eq: "x == y" and h: "y" shows "FALSE" by (rule h[folded eq])"#,
            r#"lemma test: fixes x y assumes e: "x = y" shows "x = y" by (rule e[symmetric])"#,
            r#"lemma test: fixes p q assumes h: "p & q" shows "q" by (rule h[THEN conjD1])"#,
            r#"lemma test: fixes p q assumes h: "p => q" shows "q" by (rule h[rule_format])"#,
            r#"lemma test: fixes p assumes h: "TRUE & p" shows "FALSE" by (rule h[simplified])"#,
            r#"lemma test: fixes x y assumes e: "x == y" and h: "x" shows "FALSE" by (rule h[simplified e])"#,
            r#"lemma test: fixes p q assumes h: "p & q" shows "q" by (rule conjD1[where A=x for x, OF h])"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "p & q" by (rule conjI[OF assms(2,1)])"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "q" by (rule assms(3))"#,
            r#"lemma test: fixes p q assumes "p" and "q" shows "q" by (rule assms(2-1))"#,
            r#"lemma test: fixes x :: c shows "x == x" by (rule Pure.reflexive[where 'a=prop])"#,
            r#"lemma test: fixes x y assumes e: "x = y" shows "y = x" by (rule e[THEN [0] sym])"#,
        ] {
            let theory = format!("theory Attributes imports Constant Zenon begin\n{lemma}\nend");
            let result = crate::decide(
                &theory,
                &prove_decide::Limits::new(f64::INFINITY, None, None),
            )
            .unwrap();
            assert_eq!(result.verdict, prove_decide::Verdict::Unknown, "{lemma}");
        }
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
