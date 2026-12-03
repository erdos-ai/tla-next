use std::collections::HashMap;
use std::rc::Rc;

use crate::errors::{ObligationError, Result};
use crate::expression::is_js_space;
use crate::expression::{
    Bound, BoundDomain, Builtin, Bullet, CaseArm, Defn, DefnCore, ExceptPoint, ExceptSpec, Expr,
    ExprCore, HypCore, Param, Quantifier, Sequent, Visibility, expr,
};
use crate::smt::UNEXPECTED_ERROR;
use crate::smt::context::{Context, Identifier, create_context};
use crate::smt::extensionality::{Polarity, get_equality, resolve_triggers};
use crate::smt::flatten::{
    Entry, FlattenedSymbols, Flattener, Site, UNPRIMABLE, create_flattener, get_depth,
    get_variable, remove_unprimable,
};
use crate::smt::format::{
    BOOL_SET, BUILTIN_SYMBOLS, CAST_BOOL, CAST_INT, FUN_APP, FUN_EXCEPT, FUN_SET, INT_LTEQ,
    INT_SET, MEM, NAT_SET, STR_SET, SUBSET_EQ, TT_IDV, call, conjoin, disjoin, get_binders, tla,
};
use crate::smt::instances::{
    get_choose_axioms, get_function_axioms, get_select_seq_axioms, get_set_of_axioms,
    get_set_st_axioms,
};
use crate::substitution::normalize_apply;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Term {
    sort: ValueSort,
    text: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EncodingSession {
    pub case_errors: usize,
    pub omitted_goal: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mode {
    pub is_omitted: bool,
    pub polarity: Polarity,
    pub at: Option<String>,
    pub depth: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Binding {
    Fact {
        index: Option<usize>,
        first_declaration: Option<String>,
    },
    ReindexedFact {
        index: Option<usize>,
    },
    Reindexed {
        symbol: String,
    },
    Constant {
        symbol: String,
    },
    Variable {
        name: String,
        symbol: String,
        primed: String,
    },
    Operator {
        symbol: String,
        arity: usize,
    },
    SecondOrder {
        name: String,
        shapes: Vec<usize>,
    },
    TypedOperator {
        operator: Box<Binding>,
        sort: ValueSort,
    },
}

impl Binding {
    pub(super) fn operator_sort(&self) -> (&Self, ValueSort) {
        match self {
            Self::TypedOperator { operator, sort } => (operator, *sort),
            _ => (self, ValueSort::Idv),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueSort {
    Idv,
    Bool,
    Int,
    Real,
}

impl ValueSort {
    pub(super) fn smt_name(self) -> &'static str {
        match self {
            Self::Idv => "Idv",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Real => "Real",
        }
    }

    fn term(self, text: String) -> Term {
        Term { sort: self, text }
    }
}

#[derive(Debug)]
pub struct Env {
    pub binding: Binding,
    pub rest: EnvRef,
    inserted_tuple: bool,
    prime_of: Option<String>,
}

pub type EnvRef = Option<Rc<Env>>;

enum Wrapper {
    Forall {
        variable: String,
        guard: Option<String>,
    },
    Implies {
        fact: String,
    },
    Definition {
        variable: String,
        value: String,
    },
}

impl Wrapper {
    fn wrap(&self, body: String) -> String {
        match self {
            Self::Forall {
                variable,
                guard: None,
            } => format!("(forall (({variable} Idv)) {body})"),
            Self::Forall {
                variable,
                guard: Some(guard),
            } => format!("(forall (({variable} Idv)) (=> {guard} {body}))"),
            Self::Implies { fact } => format!("(=> {fact} {body})"),
            Self::Definition { variable, value } => format!("(let (({variable} {value})) {body})"),
        }
    }
}

struct NestedContext {
    env: EnvRef,
    mode: Mode,
    wrappers: Vec<Wrapper>,
}

struct BoundVariables {
    variables: Vec<String>,
    env: EnvRef,
    mode: Mode,
}

enum OperatorArgument<'a> {
    Named(String, ValueSort),
    Lambda(&'a [Param], &'a Expr),
}

pub struct Encoder<'session> {
    session: &'session mut EncodingSession,
    flattener: Flattener,
    pub anonymous: HashMap<String, usize>,
    pub record_fields: HashMap<String, Vec<String>>,
    context: Context,
    pub declared: HashMap<String, Identifier>,
    pub flatten_error: Option<&'static str>,
    pub print_error: Option<&'static str>,
    pub standardize_error: Option<ObligationError>,
    pub has_sequential_let: bool,
}

pub fn create_encoder(session: &mut EncodingSession) -> Encoder<'_> {
    Encoder {
        session,
        flattener: create_flattener(),
        anonymous: HashMap::new(),
        record_fields: HashMap::new(),
        context: create_context(),
        declared: HashMap::new(),
        flatten_error: None,
        print_error: None,
        standardize_error: None,
        has_sequential_let: false,
    }
}

// Standardize wraps a cast term in an application, and set_extensionality_visitor visits the
// arguments of an application with neither polarity, so a cast triggers every set equality in it.
fn to_bool(term: &Term) -> String {
    match term.sort {
        ValueSort::Bool => term.text.clone(),
        ValueSort::Int => format!("(= {} {})", term.text, tla("Tt_Int")),
        ValueSort::Real => format!("(= {} {})", term.text, tla("Tt_Real")),
        ValueSort::Idv => format!("(= {} {TT_IDV})", resolve_triggers(&term.text, true)),
    }
}

fn to_idv(term: &Term) -> String {
    match term.sort {
        ValueSort::Idv => term.text.clone(),
        ValueSort::Bool => format!("({CAST_BOOL} {})", resolve_triggers(&term.text, true)),
        ValueSort::Int => format!("({CAST_INT} {})", term.text),
        ValueSort::Real => format!("({} {})", tla("Cast_Real"), term.text),
    }
}

fn bool_term(text: String) -> Term {
    ValueSort::Bool.term(text)
}

fn idv_term(text: String) -> Term {
    ValueSort::Idv.term(text)
}

fn get_bindings(env: &EnvRef, index: isize, primed: bool) -> Result<(&Binding, Binding)> {
    if index < 1 {
        return Err(ObligationError::prover("Deque.nth: internal error"));
    }
    let mut remaining = index;
    let mut current = env.as_deref();
    let mut inserted = 0;
    let mut printed = Vec::new();
    while let Some(node) = current {
        let binding = &node.binding;
        current = node.rest.as_deref();
        inserted += usize::from(node.inserted_tuple);
        if inserted > 0 {
            if let Binding::Variable { primed, .. } = binding {
                printed.push((binding, Some(primed)));
            }
            printed.push((binding, None));
        }
        if node.inserted_tuple {
            continue;
        }
        remaining -= 1;
        if remaining != 0 {
            continue;
        }
        if inserted == 0 {
            let printed = match binding {
                Binding::Variable { primed: symbol, .. } if primed => Binding::Constant {
                    symbol: symbol.clone(),
                },
                _ => binding.clone(),
            };
            return Ok((binding, printed));
        }
        let slot = printed.len() - 1 - inserted - usize::from(primed);
        let (target, prime) = printed[slot];
        let printed = match target {
            Binding::Constant { symbol }
            | Binding::Variable { symbol, .. }
            | Binding::Operator { symbol, .. }
            | Binding::Fact {
                first_declaration: Some(symbol),
                ..
            } => Binding::Reindexed {
                symbol: prime.unwrap_or(symbol).clone(),
            },
            Binding::Fact { index, .. } => Binding::ReindexedFact { index: *index },
            _ => target.clone(),
        };
        return Ok((binding, printed));
    }
    Err(ObligationError::prover(UNEXPECTED_ERROR))
}

fn push(env: &EnvRef, binding: Binding) -> EnvRef {
    push_named(env, binding, None)
}

pub(super) fn push_named(env: &EnvRef, binding: Binding, name: Option<&str>) -> EnvRef {
    Some(Rc::new(Env {
        prime_of: name
            .and_then(|name| name.strip_suffix("_prime"))
            .map(str::to_owned),
        binding,
        rest: env.clone(),
        inserted_tuple: false,
    }))
}

fn get_numbered_variables(text: &str) -> Vec<&str> {
    text.split(|character: char| is_js_space(character) || character == '(' || character == ')')
        .filter_map(|run| {
            let (hash, _) = run.char_indices().rev().find(|(position, character)| {
                *character == '#'
                    && *position > 0
                    && run[position + 1..].starts_with(|next: char| next.is_ascii_digit())
            })?;
            let end = run[hash + 1..]
                .find(|other: char| !other.is_ascii_digit())
                .map_or(run.len(), |offset| hash + 1 + offset);
            Some(&run[..end])
        })
        .collect()
}

fn get_free(text: &str, depth: usize) -> Vec<String> {
    let mut free: Vec<String> = Vec::new();
    for variable in get_numbered_variables(text) {
        if !free.iter().any(|known| known == variable) {
            free.push(variable.to_string());
        }
    }
    free.retain(|variable| get_depth(variable) < depth);
    free.sort_by_key(|variable| get_depth(variable));
    free
}

fn neither(mode: &Mode) -> Mode {
    Mode {
        polarity: Polarity::Neither,
        ..mode.clone()
    }
}

fn invert(mode: &Mode) -> Mode {
    Mode {
        polarity: match mode.polarity {
            Polarity::Positive => Polarity::Negative,
            Polarity::Negative => Polarity::Positive,
            Polarity::Neither => Polarity::Neither,
        },
        ..mode.clone()
    }
}

fn get_site(mode: &Mode) -> Site {
    Site {
        depth: mode.depth,
        is_omitted: mode.is_omitted,
    }
}

fn get_arg(args: &[Expr], index: usize) -> Result<&Expr> {
    args.get(index).ok_or_else(ObligationError::assert_failure)
}

fn bind_variables(names: &[String], env: &EnvRef, mode: &Mode) -> BoundVariables {
    let variables: Vec<String> = names
        .iter()
        .enumerate()
        .map(|(index, name)| get_variable(name, mode.depth + index))
        .collect();
    let inner = names
        .iter()
        .zip(&variables)
        .fold(env.clone(), |current, (name, symbol)| {
            push_named(
                &current,
                Binding::Constant {
                    symbol: symbol.clone(),
                },
                Some(name),
            )
        });
    BoundVariables {
        variables,
        env: inner,
        mode: Mode {
            depth: mode.depth + names.len(),
            ..mode.clone()
        },
    }
}

fn get_primed(env: &EnvRef, name: &str) -> Result<Binding> {
    let mut current = env.as_deref();
    let mut index = 0;
    while let Some(node) = current {
        if !node.inserted_tuple {
            index += 1;
        }
        if matches!(&node.binding, Binding::Variable { name: variable, .. } if variable == name) {
            return get_bindings(env, index, true).map(|(_, printed)| printed);
        }
        if node.prime_of.as_deref() == Some(name) {
            return get_bindings(env, index, false).map(|(_, printed)| printed);
        }
        current = node.rest.as_deref();
    }
    Err(ObligationError::prover(UNEXPECTED_ERROR))
}

pub(super) fn real_builtin_error(builtin: Builtin) -> ObligationError {
    ObligationError::prover(format!(
        "Encode.Standardize: Unexpected builtin '{}'",
        builtin.name()
    ))
}

pub(super) fn smt_integer(text: &str) -> Option<i64> {
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    let radix = match digits.as_bytes() {
        [b'0', b'x' | b'X', ..] => Some(16),
        [b'0', b'o' | b'O', ..] => Some(8),
        [b'0', b'b' | b'B', ..] => Some(2),
        [b'0', b'u' | b'U', ..] => Some(10),
        _ => None,
    };
    let digits = if radix.is_some() {
        &digits[2..]
    } else {
        digits
    };
    let base = radix.unwrap_or(10);
    let mut chars = digits.chars();
    let mut value = i64::from(chars.next()?.to_digit(base)?);
    for digit in chars.filter(|digit| *digit != '_') {
        value = value
            .checked_mul(i64::from(base))?
            .checked_add(i64::from(digit.to_digit(base)?))?;
    }
    if text.starts_with('-') {
        value = -value;
    }
    if radix.is_some() {
        Some((value << 1) >> 1)
    } else {
        (-(1 << 62)..(1 << 62)).contains(&value).then_some(value)
    }
}

impl Encoder<'_> {
    pub fn case_errors(&self) -> usize {
        self.session.case_errors
    }

    pub fn flattened(&self) -> &FlattenedSymbols {
        &self.flattener.flattened
    }

    pub fn get_unique_name(&mut self, name: &str) -> String {
        let identifier = self.context.adjoin(name);
        self.context.enter(&identifier);
        let symbol = identifier.name.clone();
        self.declared.insert(symbol.clone(), identifier);
        symbol
    }

    pub fn push(&self, env: &EnvRef, binding: Binding) -> EnvRef {
        push(env, binding)
    }

    pub fn encode_idv(&mut self, expression: &Expr, env: &EnvRef, mode: &Mode) -> Result<String> {
        Ok(to_idv(&self.encode(expression, env, &neither(mode))?))
    }

    // Axiomatize collects the operands before Smtlib omits a second-order fact.
    fn get_unprintable(&mut self, mode: &Mode, operands: &[String]) -> Term {
        if !mode.is_omitted {
            self.print_error
                .get_or_insert("Backend.Smtlib: Unsupported expression");
        }
        bool_term(call("?unprintable", operands))
    }

    pub fn encode_bool(&mut self, expression: &Expr, env: &EnvRef, mode: &Mode) -> Result<String> {
        Ok(to_bool(&self.encode(expression, env, mode)?))
    }

    fn encode_idvs(
        &mut self,
        expressions: &[Expr],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Vec<String>> {
        expressions
            .iter()
            .map(|expression| self.encode_idv(expression, env, mode))
            .collect()
    }

    fn encode_bools(
        &mut self,
        expressions: &[Expr],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Vec<String>> {
        expressions
            .iter()
            .map(|expression| self.encode_bool(expression, env, mode))
            .collect()
    }

    // The domains of bounds, each in the scope outside them. A Ditto copies the last domain, and
    // tlapm's Rewrite encodes each copy, so each one flattens again.
    fn encode_domains(
        &mut self,
        bounds: &[Bound],
        env: &EnvRef,
        mode: &Mode,
        required_by: Option<&str>,
    ) -> Result<Vec<Option<String>>> {
        let mut domain = None;
        bounds
            .iter()
            .map(|bound| {
                match &bound.domain {
                    BoundDomain::Domain(value) => domain = Some(value),
                    BoundDomain::NoDomain => domain = None,
                    BoundDomain::Ditto => {}
                }
                match (domain, required_by) {
                    (Some(value), _) => self.encode_idv(value, env, mode).map(Some),
                    (None, Some(construct)) => Err(ObligationError::prover(format!(
                        "Type.Synthesize: Missing domain (constructor {construct})"
                    ))),
                    (None, None) => Ok(None),
                }
            })
            .collect()
    }

    fn encode_quantifier(
        &mut self,
        quantifier: Quantifier,
        bounds: &[Bound],
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<String> {
        let domains = self.encode_domains(bounds, env, mode, None)?;
        let names: Vec<String> = bounds.iter().map(|bound| bound.name.clone()).collect();
        let bound = bind_variables(&names, env, mode);
        let body = self.encode_bool(body, &bound.env, &bound.mode)?;
        let guards: Vec<String> = bound
            .variables
            .iter()
            .enumerate()
            .filter_map(|(index, variable)| {
                domains
                    .get(index)
                    .cloned()
                    .flatten()
                    .map(|domain| format!("({MEM} {variable} {domain})"))
            })
            .collect();
        let binders = get_binders(&bound.variables, "Idv");
        Ok(match quantifier {
            Quantifier::Forall if guards.is_empty() => format!("(forall ({binders}) {body})"),
            Quantifier::Forall => format!("(forall ({binders}) (=> {} {body}))", conjoin(&guards)),
            Quantifier::Exists => {
                let mut items = guards;
                items.push(body);
                format!("(exists ({binders}) {})", conjoin(&items))
            }
        })
    }

    fn encode_set_st(
        &mut self,
        name: &str,
        domain: &Expr,
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let domain = self.encode_idv(domain, env, mode)?;
        let bound = bind_variables(&[name.to_string()], env, &neither(mode));
        let body = self.encode_bool(body, &bound.env, &bound.mode)?;
        let free = get_free(&body, mode.depth);
        let variable = bound.variables[0].clone();
        let axioms_free = free.clone();
        let axioms_body = body.clone();
        let symbol = self.flattener.flatten(
            "SetSt",
            &body,
            get_site(mode),
            Rc::new(move |name, _| get_set_st_axioms(name, &axioms_free, &axioms_body, &variable)),
            free.len() + 1,
            None,
        );
        let mut args = vec![domain];
        args.extend(free);
        Ok(idv_term(call(&symbol, &args)))
    }

    fn encode_set_of(
        &mut self,
        element: &Expr,
        bounds: &[Bound],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let domains = self
            .encode_domains(bounds, env, mode, Some("SetOf"))?
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        let names: Vec<String> = bounds.iter().map(|bound| bound.name.clone()).collect();
        let bound = bind_variables(&names, env, &neither(mode));
        let element = self.encode_idv(element, &bound.env, &bound.mode)?;
        let free = get_free(&element, mode.depth);
        let count = domains.len();
        if count != 1 && !mode.is_omitted {
            self.flatten_error.get_or_insert(UNEXPECTED_ERROR);
        }
        let axioms_free = free.clone();
        let axioms_element = element.clone();
        let variables = bound.variables;
        let symbol = self.flattener.flatten(
            &format!("SetOf_{count}"),
            &element,
            get_site(mode),
            Rc::new(move |name, _| {
                get_set_of_axioms(name, &axioms_free, &axioms_element, &variables)
            }),
            count + free.len(),
            None,
        );
        let mut args = domains;
        args.extend(free);
        Ok(idv_term(call(&symbol, &args)))
    }

    fn encode_function(
        &mut self,
        bounds: &[Bound],
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let domains = self
            .encode_domains(bounds, env, mode, Some("Fcn"))?
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        let (domain, name) = match &domains[..] {
            [domain] => (domain.clone(), bounds[0].name.as_str()),
            _ => (
                call(&tla(&format!("Product_{}", domains.len())), &domains),
                "t",
            ),
        };
        let variable = get_variable(name, mode.depth);
        let inner = Mode {
            depth: mode.depth + 1,
            ..neither(mode)
        };
        let tuple = Some(Rc::new(Env {
            binding: Binding::Constant {
                symbol: variable.clone(),
            },
            rest: env.clone(),
            inserted_tuple: bounds.len() > 1,
            prime_of: name.strip_suffix("_prime").map(str::to_owned),
        }));
        let body = if bounds.len() > 1 {
            // Rewrite.elim_multiarg inserts a tuple binder and sequential LET definitions
            // after type synthesis, so the projection indices are untyped Idv integer literals.
            let names = bounds
                .iter()
                .map(|bound| bound.name.clone())
                .collect::<Vec<_>>();
            let args = bind_variables(&names, &tuple, &inner);
            let body = self.encode_idv(body, &args.env, &args.mode)?;
            self.has_sequential_let |= !mode.is_omitted;
            let bindings = args
                .variables
                .iter()
                .enumerate()
                .map(|(index, argument)| {
                    let key = tla(&format!("IntLit_{}", index + 1));
                    let tuple = index
                        .checked_sub(1)
                        .map_or(&variable, |i| &args.variables[i]);
                    format!("({argument} ({FUN_APP} {tuple} {key}))")
                })
                .collect::<Vec<_>>();
            format!("(let ({}) {body})", bindings.join(" "))
        } else {
            self.encode_idv(body, if bounds.is_empty() { env } else { &tuple }, &inner)?
        };
        let free = get_free(&body, mode.depth);
        let axioms_free = free.clone();
        let axioms_body = body.clone();
        let axioms_variable = variable.clone();
        let symbol = self.flattener.flatten(
            "FunFcn",
            &body,
            get_site(mode),
            Rc::new(move |name, axioms| {
                get_function_axioms(name, &axioms_free, &axioms_body, &axioms_variable, axioms)
            }),
            free.len() + 1,
            None,
        );
        let mut args = vec![domain];
        args.extend(free);
        Ok(idv_term(call(&symbol, &args)))
    }

    fn encode_choose(
        &mut self,
        name: &str,
        domain: Option<&Expr>,
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let bound = bind_variables(&[name.to_string()], env, &neither(mode));
        let variable = bound.variables[0].clone();
        let domain = match domain {
            Some(domain) => Some(format!(
                "({MEM} {variable} {})",
                self.encode_idv(domain, env, mode)?
            )),
            None => None,
        };
        let predicate = self.encode_bool(body, &bound.env, &bound.mode)?;
        let body = match domain {
            None => predicate,
            Some(domain) => conjoin(&[domain, predicate]),
        };
        let free = get_free(&body, mode.depth);
        let axioms_free = free.clone();
        let axioms_body = body.clone();
        let symbol = self.flattener.flatten(
            "Choose",
            &body,
            get_site(mode),
            Rc::new(move |name, _| get_choose_axioms(name, &axioms_free, &axioms_body, &variable)),
            free.len(),
            None,
        );
        Ok(idv_term(call(&symbol, &free)))
    }

    // Type.Synthesize compares values of the same sort only above type level 1, so two formulas are
    // compared as values.
    fn encode_equality(
        &mut self,
        args: &[Expr],
        env: &EnvRef,
        mode: &Mode,
        is_negated: bool,
    ) -> Result<String> {
        let left = self.encode_idv(get_arg(args, 0)?, env, mode)?;
        let right = self.encode_idv(get_arg(args, 1)?, env, mode)?;
        Ok(get_equality(&left, &right, mode.polarity, is_negated))
    }

    fn get_selection_test(
        &mut self,
        test: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<(String, String)> {
        let argument = self.operator_argument(test, 1, env, mode)?;
        let name = match &argument {
            OperatorArgument::Named(..) => "x1",
            OperatorArgument::Lambda(params, _) => &params[0].name,
        };
        let bound = bind_variables(&[name.to_owned()], env, &neither(mode));
        let variable = &bound.variables[0];
        let body = match argument {
            OperatorArgument::Named(symbol, sort) => {
                to_bool(&sort.term(format!("({symbol} {variable})")))
            }
            OperatorArgument::Lambda(_, body) => self.encode_bool(body, &bound.env, &bound.mode)?,
        };
        Ok((body, variable.clone()))
    }

    fn encode_builtin(
        &mut self,
        builtin: Builtin,
        args: &[Expr],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        Ok(match builtin {
            Builtin::Conj => bool_term(conjoin(&self.encode_bools(args, env, mode)?)),
            Builtin::Disj => bool_term(disjoin(&self.encode_bools(args, env, mode)?)),
            Builtin::Implies => {
                let premise = self.encode_bool(get_arg(args, 0)?, env, &invert(mode))?;
                let conclusion = self.encode_bool(get_arg(args, 1)?, env, mode)?;
                bool_term(format!("(=> {premise} {conclusion})"))
            }
            Builtin::Equiv => bool_term(format!(
                "(= {})",
                self.encode_bools(args, env, &neither(mode))?.join(" ")
            )),
            Builtin::Neg => bool_term(format!(
                "(not {})",
                self.encode_bool(get_arg(args, 0)?, env, &invert(mode))?
            )),
            Builtin::Eq => bool_term(self.encode_equality(args, env, mode, false)?),
            Builtin::Neq => bool_term(self.encode_equality(args, env, mode, true)?),
            Builtin::Mem => bool_term(call(MEM, &self.encode_idvs(args, env, mode)?)),
            Builtin::Notmem => bool_term(format!(
                "(not {})",
                call(MEM, &self.encode_idvs(args, env, mode)?)
            )),
            Builtin::Subseteq => bool_term(call(SUBSET_EQ, &self.encode_idvs(args, env, mode)?)),
            Builtin::Lteq => bool_term(call(INT_LTEQ, &self.encode_idvs(args, env, mode)?)),
            Builtin::Gteq => {
                let mut operands = self.encode_idvs(args, env, mode)?;
                operands.reverse();
                bool_term(call(INT_LTEQ, &operands))
            }
            Builtin::Lt | Builtin::Gt => {
                // Rewrite copies the operands before Flatten, which flattens each copy again.
                let get_operands = |encoder: &mut Self| -> Result<Vec<String>> {
                    let mut operands = encoder.encode_idvs(args, env, mode)?;
                    if builtin == Builtin::Gt {
                        operands.reverse();
                    }
                    Ok(operands)
                };
                let first = get_operands(self)?;
                let second = get_operands(self)?;
                bool_term(format!(
                    "(and {} (distinct {}))",
                    call(INT_LTEQ, &first),
                    second.join(" ")
                ))
            }
            Builtin::SelectSeq => {
                let (body, variable) = self.get_selection_test(get_arg(args, 1)?, env, mode)?;
                let free = get_free(&body, mode.depth);
                let axioms_free = free.clone();
                let axioms_body = body.clone();
                let symbol = self.flattener.flatten(
                    "SelectSeq",
                    &body,
                    get_site(mode),
                    Rc::new(move |name, _| {
                        get_select_seq_axioms(name, &axioms_free, &axioms_body, &variable)
                    }),
                    free.len() + 1,
                    None,
                );
                let mut operands = vec![self.encode_idv(get_arg(args, 0)?, env, mode)?];
                operands.extend(free);
                idv_term(call(&symbol, &operands))
            }
            Builtin::BSeq if args.len() != 1 => {
                return Err(ObligationError::prover(
                    "Type.Synthesize: Unexpected left operand",
                ));
            }
            Builtin::Prime
            | Builtin::StrongPrime
            | Builtin::Leadsto
            | Builtin::ENABLED
            | Builtin::UNCHANGED
            | Builtin::Cdot
            | Builtin::Actplus
            | Builtin::BoxTrue
            | Builtin::BoxFalse
            | Builtin::Diamond
            | Builtin::Divides
            | Builtin::Irregular => {
                let name = match builtin {
                    Builtin::BoxTrue | Builtin::BoxFalse => "Box",
                    _ => builtin.name(),
                };
                return Err(ObligationError::prover(format!(
                    "Type.Synthesize: Unsupported builtin {name}"
                )));
            }
            Builtin::Unprimable => {
                let term = self.encode(get_arg(args, 0)?, env, &neither(mode))?;
                Term {
                    text: format!("({UNPRIMABLE} {})", term.text),
                    ..term
                }
            }
            _ => {
                let symbol = BUILTIN_SYMBOLS
                    .iter()
                    .find(|entry| entry.0 == builtin)
                    .map(|entry| entry.1)
                    .ok_or_else(|| {
                        ObligationError::prover("Type.Synthesize: Unexpected left operand")
                    })?;
                idv_term(call(symbol, &self.encode_idvs(args, env, mode)?))
            }
        })
    }

    fn encode_reference(
        &mut self,
        binding: &Binding,
        args: &[Expr],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let (binding, sort) = binding.operator_sort();
        match binding {
            Binding::Fact { .. } => {
                let order = if args.is_empty() { 0 } else { 2 };
                Err(ObligationError::prover(format!(
                    "Type.Synthesize: Missing type (ord {order}) on '??? FACT ???'"
                )))
            }
            Binding::ReindexedFact { index: Some(index) } if args.is_empty() => {
                Ok(idv_term(format!("?fact_{index}")))
            }
            Binding::ReindexedFact { .. } => {
                if !mode.is_omitted {
                    self.flatten_error =
                        Some("Encode.Flatten: Missing type annotation on '??? FACT ???'");
                }
                Ok(idv_term(call("?fact", &self.encode_idvs(args, env, mode)?)))
            }
            Binding::Reindexed { symbol } => {
                Ok(sort.term(call(symbol, &self.encode_idvs(args, env, mode)?)))
            }
            Binding::Constant { symbol } | Binding::Variable { symbol, .. } => {
                if !args.is_empty() {
                    return Err(ObligationError::prover(UNEXPECTED_ERROR));
                }
                Ok(idv_term(symbol.clone()))
            }
            Binding::Operator { symbol, arity } => {
                if args.len() != *arity {
                    return Err(ObligationError::prover(UNEXPECTED_ERROR));
                }
                Ok(sort.term(call(symbol, &self.encode_idvs(args, env, mode)?)))
            }
            Binding::SecondOrder { name, shapes } => {
                if args.len() != shapes.len() {
                    return Err(ObligationError::prover(UNEXPECTED_ERROR));
                }
                let mut first_order = Vec::new();
                let mut higher_order = Vec::new();
                for (arg, shape) in args.iter().zip(shapes) {
                    if *shape == 0 {
                        first_order.push(self.encode_idv(arg, env, mode)?);
                    } else {
                        let text = match self.operator_argument(arg, *shape, env, mode)? {
                            OperatorArgument::Named(symbol, ValueSort::Idv) => symbol,
                            OperatorArgument::Named(symbol, sort) => {
                                let params = (0..*shape)
                                    .map(|i| get_variable(&format!("x{}", i + 1), mode.depth + i))
                                    .collect::<Vec<_>>();
                                to_idv(&sort.term(call(&symbol, &params)))
                            }
                            OperatorArgument::Lambda(params, body) => {
                                let names =
                                    params.iter().map(|p| p.name.clone()).collect::<Vec<_>>();
                                let bound = bind_variables(&names, env, &neither(mode));
                                self.encode_idv(body, &bound.env, &bound.mode)?
                            }
                        };
                        higher_order.push(text);
                    }
                }
                let higher_order = higher_order.join(" ");
                let free = get_free(&higher_order, mode.depth);
                let symbol = self.flattener.flatten(
                    "",
                    &higher_order,
                    get_site(mode),
                    Rc::new(|_, _| Vec::new()),
                    first_order.len() + free.len(),
                    Some((name, sort.smt_name())),
                );
                let mut operands = first_order;
                operands.extend(free);
                Ok(sort.term(call(&symbol, &operands)))
            }
            Binding::TypedOperator { operator, sort } => {
                Ok(sort.term(self.encode_reference(operator, args, env, mode)?.text))
            }
        }
    }

    fn operator_argument<'a>(
        &mut self,
        arg: &'a Expr,
        arity: usize,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<OperatorArgument<'a>> {
        let conversion =
            || ObligationError::prover("Type.Synthesize: Impossible operator conversion");
        match &arg.core {
            ExprCore::Ix { index } => {
                // Type synthesis checks the declaration before elim_multiarg inserts tuple binders.
                let (original, printed) = get_bindings(env, *index, false)?;
                let (original, sort) = original.operator_sort();
                match original {
                    Binding::Fact { .. } => {
                        return Err(ObligationError::prover(
                            "Type.Synthesize: Missing type (ord 1) on '??? FACT ???'",
                        ));
                    }
                    Binding::Operator { arity: actual, .. } if *actual == arity => {}
                    Binding::SecondOrder { .. } => {
                        return Err(ObligationError::prover(UNEXPECTED_ERROR));
                    }
                    Binding::Operator { .. }
                    | Binding::Constant { .. }
                    | Binding::Variable { .. } => return Err(conversion()),
                    other => {
                        self.encode_reference(other, &[], env, mode)?;
                        return Err(conversion());
                    }
                }
                let name = match printed.operator_sort().0 {
                    Binding::Operator { symbol, .. } => symbol.clone(),
                    other => self.encode_reference(other, &[], env, mode)?.text,
                };
                Ok(OperatorArgument::Named(name, sort))
            }
            ExprCore::Lambda { params, body } => {
                if params.iter().any(|param| param.shape > 0) {
                    return Err(ObligationError::prover(
                        "Type.Synthesize: Expected a first-order operator",
                    ));
                }
                if params.len() != arity {
                    return Err(conversion());
                }
                Ok(OperatorArgument::Lambda(params, body))
            }
            ExprCore::Num { .. } | ExprCore::String { .. } | ExprCore::Opaque { .. } => {
                Err(conversion())
            }
            ExprCore::Internal { builtin } => match builtin {
                Builtin::TRUE
                | Builtin::FALSE
                | Builtin::BOOLEAN
                | Builtin::STRING
                | Builtin::Nat
                | Builtin::Int
                | Builtin::Real
                | Builtin::Infinity => Err(conversion()),
                _ => Err(ObligationError::prover(
                    "Type.Synthesize: Unexpected builtin",
                )),
            },
            _ => {
                self.encode(arg, env, mode)?;
                Err(conversion())
            }
        }
    }

    fn encode_opaque(
        &mut self,
        name: &str,
        args: &[Expr],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        if args.is_empty()
            && let Some(variable) = name.strip_suffix("#prime")
        {
            return self.encode_reference(&get_primed(env, variable)?, &[], env, mode);
        }
        let anonymous_name = if args.is_empty() {
            format!("Anon_OPAQUE_{name}")
        } else {
            format!("Anon_{name}")
        };
        self.anonymous.insert(anonymous_name.clone(), args.len());
        Ok(idv_term(call(
            &tla(&anonymous_name),
            &self.encode_idvs(args, env, mode)?,
        )))
    }

    fn update(
        &mut self,
        spec: &ExceptSpec,
        value: String,
        trail: &[ExceptPoint],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<String> {
        let Some(point) = trail.first() else {
            return self.encode_idv(
                &spec.value,
                env,
                &Mode {
                    at: Some(value),
                    ..mode.clone()
                },
            );
        };
        let encode_key = |encoder: &mut Self| match point {
            ExceptPoint::Dot(field) => Ok(tla(&format!("StrLit_{field}"))),
            ExceptPoint::Apply(expression) => encoder.encode_idv(expression, env, mode),
        };
        let key = encode_key(self)?;
        // Elab.desugar repeats the key in the value it updates, and Flatten counts both.
        let repeated = if trail.len() > 1 {
            encode_key(self)?
        } else {
            key.clone()
        };
        let inner = self.update(
            spec,
            format!("({FUN_APP} {value} {repeated})"),
            &trail[1..],
            env,
            mode,
        )?;
        Ok(format!("({FUN_EXCEPT} {value} {key} {inner})"))
    }

    fn encode_except(
        &mut self,
        function: &Expr,
        specs: &[ExceptSpec],
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<String> {
        let mut base = self.encode_idv(function, env, mode)?;
        for spec in specs {
            base = self.update(spec, base, &spec.trail, env, mode)?;
        }
        Ok(base)
    }

    // Standardize names each CASE with no OTHER by a count that tlapm never resets.
    fn get_case_error(&mut self) -> String {
        self.session.case_errors += 1;
        let name = format!("Anon_incomplete_case_error_{}", self.session.case_errors);
        let symbol = tla(&name);
        self.anonymous.insert(name, 0);
        symbol
    }

    fn encode_case(
        &mut self,
        arms: &[CaseArm],
        other: Option<&Expr>,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let bodies = arms
            .iter()
            .map(|arm| self.encode(&arm.body, env, mode))
            .collect::<Result<Vec<_>>>()?;
        let other = match other {
            Some(other) => self.encode(other, env, mode)?,
            None => idv_term(self.get_case_error()),
        };
        let sort = if bodies.iter().all(|body| body.sort == other.sort) {
            other.sort
        } else {
            ValueSort::Idv
        };
        let convert = |term: &Term| {
            if term.sort == sort {
                term.text.clone()
            } else {
                to_idv(term)
            }
        };
        let mut text = convert(&other);
        let condition_mode = if matches!(sort, ValueSort::Int | ValueSort::Real) {
            neither(mode)
        } else {
            mode.clone()
        };
        for (arm, body) in arms.iter().zip(&bodies).rev() {
            let condition = self.encode_bool(&arm.condition, env, &condition_mode)?;
            text = format!("(ite {condition} {} {text})", convert(body));
        }
        Ok(sort.term(text))
    }

    pub(super) fn encode_definition_body(
        &mut self,
        params: &[Param],
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<(ValueSort, String)> {
        let mut env = env.clone();
        let mut mode = mode.clone();
        for param in params {
            let symbol = get_variable(&param.name, mode.depth);
            env = push_named(
                &env,
                Binding::Operator {
                    symbol,
                    arity: param.shape,
                },
                Some(&param.name),
            );
            mode.depth += 1;
        }
        let term = self.encode(body, &env, &mode)?;
        Ok((term.sort, term.text))
    }

    fn encode_let(
        &mut self,
        definitions: &[Defn],
        body: &Expr,
        env: &EnvRef,
        mode: &Mode,
    ) -> Result<Term> {
        let mut env = env.clone();
        let mut mode = mode.clone();
        self.has_sequential_let |= definitions.len() > 1 && !mode.is_omitted;
        let mut bindings = Vec::with_capacity(definitions.len());
        for definition in definitions {
            let name = definition.name();
            let symbol = get_variable(name, mode.depth);
            let binding = match &definition.core {
                DefnCore::Operator { body, .. } => {
                    let (params, value) = match &body.core {
                        ExprCore::Lambda { params, body } => {
                            if !mode.is_omitted {
                                self.print_error
                                    .get_or_insert("Backend.Smtlib: Higher-order LET expression");
                            }
                            (params.as_slice(), body)
                        }
                        _ => (&[][..], body),
                    };
                    let (sort, value) = self.encode_definition_body(params, value, &env, &mode)?;
                    bindings.push(format!("({symbol} {value})"));
                    let operator = if params.iter().any(|p| p.shape > 0) {
                        Binding::SecondOrder {
                            name: symbol,
                            shapes: params.iter().map(|p| p.shape).collect(),
                        }
                    } else {
                        Binding::Operator {
                            symbol,
                            arity: params.len(),
                        }
                    };
                    Binding::TypedOperator {
                        operator: Box::new(operator),
                        sort,
                    }
                }
                DefnCore::Recursive { shape, .. } => {
                    if !mode.is_omitted {
                        self.print_error
                            .get_or_insert("Backend.Smtlib: Unsupported LET expression");
                    }
                    Binding::Operator {
                        symbol,
                        arity: *shape,
                    }
                }
                DefnCore::Instance { .. } => {
                    return Err(ObligationError::prover(
                        "Type.Synthesize: Unsupported constructor Instance",
                    ));
                }
                DefnCore::Bpragma { .. } => {
                    return Err(ObligationError::prover(
                        "Type.Synthesize: Unsupported constructor Bpragma",
                    ));
                }
            };
            env = push_named(&env, binding, Some(name));
            mode.depth += 1;
        }
        let body = self.encode(body, &env, &mode)?;
        if bindings.is_empty() {
            Ok(body)
        } else {
            Ok(body
                .sort
                .term(format!("(let ({}) {})", bindings.join(" "), body.text)))
        }
    }

    fn nested_definition(
        &mut self,
        definition: &Defn,
        visibility: Visibility,
        state: &mut NestedContext,
    ) -> Result<Binding> {
        if !state.mode.is_omitted {
            self.print_error
                .get_or_insert("Backend.Smtlib: Unsupported sequent expression");
        }
        let symbol = get_variable(definition.name(), state.mode.depth);
        match &definition.core {
            DefnCore::Recursive { shape, .. } => Ok(Binding::Operator {
                symbol,
                arity: *shape,
            }),
            DefnCore::Bpragma { .. } | DefnCore::Instance { .. }
                if visibility == Visibility::Hidden =>
            {
                Ok(Binding::Fact {
                    index: None,
                    first_declaration: None,
                })
            }
            DefnCore::Bpragma { .. } => Err(ObligationError::prover(
                "Type.Synthesize: Unsupported constructor Bpragma",
            )),
            DefnCore::Instance { .. } => Err(ObligationError::prover(
                "Type.Synthesize: Unsupported constructor Instance",
            )),
            DefnCore::Operator { body, .. } => {
                let (params, body) = match &body.core {
                    ExprCore::Lambda { params, body } => (params.as_slice(), body),
                    _ => (&[][..], body),
                };
                let binding = if params.iter().any(|p| p.shape > 0) {
                    Binding::SecondOrder {
                        name: symbol.clone(),
                        shapes: params.iter().map(|p| p.shape).collect(),
                    }
                } else {
                    Binding::Operator {
                        symbol: symbol.clone(),
                        arity: params.len(),
                    }
                };
                if visibility == Visibility::Hidden {
                    return Ok(binding);
                }
                let (sort, value) =
                    self.encode_definition_body(params, body, &state.env, &neither(&state.mode))?;
                // Axiomatize visits a visible definition even when its enclosing fact is omitted.
                state.wrappers.push(Wrapper::Definition {
                    variable: symbol,
                    value,
                });
                Ok(Binding::TypedOperator {
                    operator: Box::new(binding),
                    sort,
                })
            }
        }
    }

    fn encode_sequent(&mut self, sequent: &Sequent, env: &EnvRef, mode: &Mode) -> Result<String> {
        let mut state = NestedContext {
            env: env.clone(),
            mode: mode.clone(),
            wrappers: Vec::new(),
        };
        for hyp in &sequent.context {
            state = match &hyp.core {
                HypCore::Fresh {
                    name,
                    shape,
                    domain,
                    domain_visibility,
                    ..
                } => {
                    if *shape > 0 {
                        if domain.is_some() {
                            return Err(ObligationError::prover(
                                "Type.Synthesize: Fresh operator cannot be bounded",
                            ));
                        }
                        if !state.mode.is_omitted {
                            // Smtlib.fmt_expr looks up ty0 on a binder with only ty1.
                            self.print_error.get_or_insert(UNEXPECTED_ERROR);
                        }
                        let variable = get_variable(name, state.mode.depth);
                        let mut wrappers = state.wrappers;
                        wrappers.push(Wrapper::Forall {
                            variable: variable.clone(),
                            guard: None,
                        });
                        NestedContext {
                            env: push_named(
                                &state.env,
                                Binding::Operator {
                                    symbol: variable,
                                    arity: *shape,
                                },
                                Some(name),
                            ),
                            mode: Mode {
                                depth: state.mode.depth + 1,
                                ..state.mode
                            },
                            wrappers,
                        }
                    } else {
                        let domain = match domain {
                            Some(domain) if *domain_visibility == Visibility::Visible => {
                                Some(self.encode_idv(domain, &state.env, &state.mode)?)
                            }
                            _ => None,
                        };
                        let bound =
                            bind_variables(std::slice::from_ref(name), &state.env, &state.mode);
                        let variable = bound.variables[0].clone();
                        let guard = domain.map(|domain| format!("({MEM} {variable} {domain})"));
                        let mut wrappers = state.wrappers;
                        wrappers.push(Wrapper::Forall { variable, guard });
                        NestedContext {
                            env: bound.env,
                            mode: bound.mode,
                            wrappers,
                        }
                    }
                }
                HypCore::Fact {
                    expression,
                    visibility,
                    ..
                } => {
                    let fact = if *visibility == Visibility::Visible {
                        Some(self.encode_bool(expression, &state.env, &invert(&state.mode))?)
                    } else {
                        None
                    };
                    let mut wrappers = state.wrappers;
                    if let Some(fact) = fact {
                        wrappers.push(Wrapper::Implies { fact });
                    }
                    NestedContext {
                        env: push(
                            &state.env,
                            Binding::Fact {
                                index: None,
                                first_declaration: None,
                            },
                        ),
                        mode: state.mode,
                        wrappers,
                    }
                }
                HypCore::Flex { name } => {
                    let variable = get_variable(name, state.mode.depth);
                    let primed = get_variable(&format!("{name}_prime"), state.mode.depth + 1);
                    let mut wrappers = state.wrappers;
                    wrappers.push(Wrapper::Forall {
                        variable: variable.clone(),
                        guard: None,
                    });
                    wrappers.push(Wrapper::Forall {
                        variable: primed.clone(),
                        guard: None,
                    });
                    NestedContext {
                        env: push_named(
                            &state.env,
                            Binding::Variable {
                                name: name.clone(),
                                symbol: variable,
                                primed,
                            },
                            Some(name),
                        ),
                        mode: Mode {
                            depth: state.mode.depth + 2,
                            ..state.mode
                        },
                        wrappers,
                    }
                }
                HypCore::Defn {
                    definition,
                    visibility,
                    ..
                } => {
                    let binding = self.nested_definition(definition, *visibility, &mut state)?;
                    state.env = push_named(&state.env, binding, Some(definition.name()));
                    state.mode.depth += 1;
                    state
                }
            };
        }
        let body = self.encode_bool(&sequent.active, &state.env, &state.mode)?;
        Ok(state
            .wrappers
            .iter()
            .rev()
            .fold(body, |body, wrapper| wrapper.wrap(body)))
    }

    fn encode(&mut self, expression: &Expr, env: &EnvRef, mode: &Mode) -> Result<Term> {
        match &expression.core {
            ExprCore::Ix { index } => {
                let (_, binding) = get_bindings(env, *index, false)?;
                self.encode_reference(&binding, &[], env, mode)
            }
            ExprCore::Internal { builtin } => match builtin {
                Builtin::TRUE => Ok(bool_term("true".to_string())),
                Builtin::FALSE => Ok(bool_term("false".to_string())),
                Builtin::BOOLEAN => Ok(idv_term(BOOL_SET.to_string())),
                Builtin::STRING => Ok(idv_term(STR_SET.to_string())),
                Builtin::Nat => Ok(idv_term(NAT_SET.to_string())),
                Builtin::Int => Ok(idv_term(INT_SET.to_string())),
                Builtin::Real | Builtin::Infinity => {
                    self.standardize_error = Some(real_builtin_error(*builtin));
                    Ok(idv_term(builtin.name().to_string()))
                }
                _ => Err(ObligationError::prover(
                    "Type.Synthesize: Unexpected builtin",
                )),
            },
            ExprCore::Apply { operator, args } if args.is_empty() => {
                self.encode(operator, env, mode)
            }
            ExprCore::Apply { operator, args } => match &operator.core {
                ExprCore::Internal { builtin } => self.encode_builtin(*builtin, args, env, mode),
                ExprCore::Ix { index } => {
                    let (_, binding) = get_bindings(env, *index, false)?;
                    self.encode_reference(&binding, args, env, mode)
                }
                ExprCore::Opaque { name } => self.encode_opaque(name, args, env, mode),
                ExprCore::Lambda { .. } => {
                    let normalized = expr(normalize_apply(operator, args.clone())?);
                    self.encode(&normalized, env, mode)
                }
                _ => Err(ObligationError::prover(
                    "Type.Synthesize: Unexpected left operand",
                )),
            },
            ExprCore::Sequent { sequent } => {
                Ok(bool_term(self.encode_sequent(sequent, env, mode)?))
            }
            ExprCore::With { expression, .. } | ExprCore::Parens { expression, .. } => {
                self.encode(expression, env, mode)
            }
            ExprCore::If {
                condition,
                consequent,
                alternative,
            } => {
                let condition = self.encode_bool(condition, env, mode)?;
                let consequent = self.encode(consequent, env, mode)?;
                let alternative = self.encode(alternative, env, mode)?;
                if consequent.sort == alternative.sort {
                    let condition = if matches!(consequent.sort, ValueSort::Int | ValueSort::Real) {
                        resolve_triggers(&condition, true)
                    } else {
                        condition
                    };
                    Ok(consequent.sort.term(format!(
                        "(ite {condition} {} {})",
                        consequent.text, alternative.text
                    )))
                } else {
                    Ok(idv_term(format!(
                        "(ite {condition} {} {})",
                        to_idv(&consequent),
                        to_idv(&alternative)
                    )))
                }
            }
            ExprCore::List { bullet, items } => {
                if let (Bullet::Refs, [item]) = (bullet, items.as_slice()) {
                    return self.encode(item, env, mode);
                }
                let items = self.encode_bools(items, env, mode)?;
                Ok(bool_term(if *bullet == Bullet::Or {
                    disjoin(&items)
                } else {
                    conjoin(&items)
                }))
            }
            ExprCore::Opaque { name } => self.encode_opaque(name, &[], env, mode),
            ExprCore::Quant {
                quantifier,
                bounds,
                body,
            } => Ok(bool_term(self.encode_quantifier(
                *quantifier,
                bounds,
                body,
                env,
                mode,
            )?)),
            ExprCore::Choose { name, domain, body } => {
                self.encode_choose(name, domain.as_ref(), body, env, mode)
            }
            ExprCore::SetSt { name, domain, body } => {
                self.encode_set_st(name, domain, body, env, mode)
            }
            ExprCore::SetOf { element, bounds } => self.encode_set_of(element, bounds, env, mode),
            ExprCore::SetEnum { elements } => Ok(idv_term(call(
                &tla(&format!("SetEnum_{}", elements.len())),
                &self.encode_idvs(elements, env, mode)?,
            ))),
            ExprCore::Product { factors } => Ok(idv_term(call(
                &tla(&format!("Product_{}", factors.len())),
                &self.encode_idvs(factors, env, mode)?,
            ))),
            ExprCore::Tuple { elements } => Ok(idv_term(call(
                &tla(&format!("Tuple_{}", elements.len())),
                &self.encode_idvs(elements, env, mode)?,
            ))),
            ExprCore::Fcn { bounds, body } => self.encode_function(bounds, body, env, mode),
            ExprCore::FcnApp { function, args } => {
                let encoded_function = self.encode_idv(function, env, mode)?;
                let args = self.encode_idvs(args, env, mode)?;
                let argument = if args.len() == 1 {
                    args[0].clone()
                } else {
                    call(&tla(&format!("Tuple_{}", args.len())), &args)
                };
                Ok(idv_term(format!(
                    "({FUN_APP} {encoded_function} {argument})"
                )))
            }
            ExprCore::Arrow { domain, range } => {
                let domain = self.encode_idv(domain, env, mode)?;
                let range = self.encode_idv(range, env, mode)?;
                Ok(idv_term(call(FUN_SET, &[domain, range])))
            }
            ExprCore::Record { fields } | ExprCore::Rect { fields } => {
                let names: Vec<String> = fields.iter().map(|field| field.name.clone()).collect();
                let suffix = names.join("_");
                self.record_fields
                    .insert(format!("Record_{suffix}"), names.clone());
                self.record_fields
                    .insert(format!("RecordSet_{suffix}"), names);
                let head = if matches!(expression.core, ExprCore::Record { .. }) {
                    "Record"
                } else {
                    "RecordSet"
                };
                let values = fields
                    .iter()
                    .map(|field| self.encode_idv(&field.value, env, mode))
                    .collect::<Result<Vec<_>>>()?;
                Ok(idv_term(call(&tla(&format!("{head}_{suffix}")), &values)))
            }
            ExprCore::Except { function, specs } => {
                Ok(idv_term(self.encode_except(function, specs, env, mode)?))
            }
            ExprCore::Dot { expression, field } => Ok(idv_term(format!(
                "({FUN_APP} {} {})",
                self.encode_idv(expression, env, mode)?,
                tla(&format!("StrLit_{field}"))
            ))),
            ExprCore::Case { arms, other } => self.encode_case(arms, other.as_ref(), env, mode),
            ExprCore::String { value } => Ok(idv_term(tla(&format!("StrLit_{value}")))),
            ExprCore::Num { integer, fraction } => {
                if fraction.is_empty() {
                    let value = smt_integer(integer).unwrap_or_else(|| {
                        self.standardize_error = Some(ObligationError::prover("int_of_string"));
                        0
                    });
                    Ok(ValueSort::Int.term(value.to_string()))
                } else {
                    if !mode.is_omitted {
                        self.print_error
                            .get_or_insert("Backend.Smtlib: Unsupported expression");
                    }
                    Ok(ValueSort::Real.term("?decimal".to_owned()))
                }
            }
            ExprCore::At { is_except } => match &mode.at {
                Some(at) if *is_except => Ok(idv_term(at.clone())),
                _ => Err(ObligationError::prover(
                    "Type.Synthesize: Unexpected At constructor",
                )),
            },
            ExprCore::Tquant { names, body, .. } => {
                let bound = bind_variables(names, env, &neither(mode));
                let body = self.encode_bool(body, &bound.env, &bound.mode)?;
                Ok(self.get_unprintable(mode, &[body]))
            }
            ExprCore::Sub {
                action, subscript, ..
            }
            | ExprCore::Tsub {
                action, subscript, ..
            } => {
                let action = self.encode_bool(action, env, &neither(mode))?;
                let subscript = self.encode(subscript, env, &neither(mode))?;
                Ok(self.get_unprintable(mode, &[action, subscript.text]))
            }
            ExprCore::Fair {
                action, subscript, ..
            } => {
                let subscript = self.encode_bool(subscript, env, &neither(mode))?;
                let action = self.encode(action, env, &neither(mode))?;
                Ok(self.get_unprintable(mode, &[subscript, action.text]))
            }
            ExprCore::Lambda { .. } => Err(ObligationError::prover(
                "Type.Synthesize: Unexpected Lambda constructor",
            )),
            ExprCore::Bang { .. } => Err(ObligationError::prover(
                "Type.Synthesize: Unexpected Bang constructor",
            )),
            ExprCore::Let { definitions, body } => self.encode_let(definitions, body, env, mode),
        }
    }

    // One fact or the goal, after the declarations of the symbols it flattens.
    pub fn get_entries(&mut self, line: &str) -> Vec<Entry> {
        let mut entries: Vec<Entry> = self
            .flattener
            .take_introduced()
            .into_iter()
            .map(Entry::Flattened)
            .collect();
        entries.push(Entry::Text(remove_unprimable(&resolve_triggers(
            line, false,
        ))));
        entries
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::expression::Field;

    fn ix(index: isize) -> Expr {
        expr(ExprCore::Ix { index })
    }

    fn apply(builtin: Builtin, args: Vec<Expr>) -> Expr {
        expr(ExprCore::Apply {
            operator: expr(ExprCore::Internal { builtin }),
            args,
        })
    }

    fn num(integer: &str) -> Expr {
        expr(ExprCore::Num {
            integer: integer.to_string(),
            fraction: String::new(),
        })
    }

    fn mode(polarity: Polarity, at: Option<&str>, depth: usize) -> Mode {
        Mode {
            is_omitted: false,
            polarity,
            at: at.map(str::to_string),
            depth,
        }
    }

    fn neither_mode() -> Mode {
        mode(Polarity::Neither, None, 0)
    }

    fn get_env(encoder: &Encoder) -> EnvRef {
        let constant = encoder.push(
            &None,
            Binding::Constant {
                symbol: "smt__S".to_string(),
            },
        );
        encoder.push(
            &constant,
            Binding::Variable {
                name: "v".to_string(),
                symbol: "smt__v".to_string(),
                primed: "smt__v__prime".to_string(),
            },
        )
    }

    fn get_set_equality(builtin: Builtin) -> Expr {
        apply(
            builtin,
            vec![apply(Builtin::Cup, vec![ix(2), ix(2)]), ix(2)],
        )
    }

    fn get_texts(entries: &[Entry]) -> Vec<String> {
        entries
            .iter()
            .map(|entry| match entry {
                Entry::Text(text) | Entry::DefinitionBody(text) => text.clone(),
                Entry::Flattened(flat) => format!("{} {} {}", flat.symbol, flat.kind, flat.visit),
                Entry::Omitted(fact) => fact.omitted.clone(),
                Entry::AnonymousSlot { .. } => unreachable!(),
            })
            .collect()
    }

    #[test]
    fn salts_unique_names() {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let names: Vec<String> = ["x", "x", "x_1", "a b"]
            .iter()
            .map(|name| encoder.get_unique_name(name))
            .collect();
        assert_eq!(names, ["smt__x", "smt__x_1", "smt__x__1", "smt__aspace__b"]);
        assert_eq!(
            encoder.declared.get("smt__x_1"),
            Some(&Identifier {
                base: "smt__x".to_string(),
                salt: 1,
                name: "smt__x_1".to_string(),
            })
        );
    }

    #[test]
    fn encodes_set_equalities_by_polarity() -> Result<()> {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let env = get_env(&encoder);
        let equality = get_set_equality(Builtin::Eq);
        let disequality = get_set_equality(Builtin::Neq);
        let negative = mode(Polarity::Negative, None, 0);
        let positive = mode(Polarity::Positive, None, 0);
        assert_eq!(
            encoder.encode_bool(&equality, &env, &negative)?,
            "(?trigger (smt__TLA____TrigEq__Setdollarsign__Idvdollarsign__ (smt__TLA____Cup smt__S smt__S) smt__S) (= (smt__TLA____Cup smt__S smt__S) smt__S))"
        );
        assert_eq!(
            encoder.encode_bool(&equality, &env, &positive)?,
            "(smt__TLA____TrigEq__Setdollarsign__Idvdollarsign__ (smt__TLA____Cup smt__S smt__S) smt__S)"
        );
        assert_eq!(
            encoder.encode_idv(&equality, &env, &negative)?,
            "(smt__TLA____Cast__Bool (smt__TLA____TrigEq__Setdollarsign__Idvdollarsign__ (smt__TLA____Cup smt__S smt__S) smt__S))"
        );
        assert_eq!(
            encoder.encode_bool(&disequality, &env, &negative)?,
            "(not (smt__TLA____TrigEq__Setdollarsign__Idvdollarsign__ (smt__TLA____Cup smt__S smt__S) smt__S))"
        );
        assert_eq!(
            encoder.encode_bool(&disequality, &env, &positive)?,
            "(?trigger (not (smt__TLA____TrigEq__Setdollarsign__Idvdollarsign__ (smt__TLA____Cup smt__S smt__S) smt__S)) (distinct (smt__TLA____Cup smt__S smt__S) smt__S))"
        );
        let fact = format!(
            "(assert {})",
            encoder.encode_bool(&equality, &env, &negative)?
        );
        assert_eq!(
            get_texts(&encoder.get_entries(&fact)),
            ["(assert (= (smt__TLA____Cup smt__S smt__S) smt__S))"]
        );
        Ok(())
    }

    #[test]
    fn counts_case_errors_in_the_session() -> Result<()> {
        let mut session = EncodingSession {
            case_errors: 4,
            ..EncodingSession::default()
        };
        let mut encoder = create_encoder(&mut session);
        let env = get_env(&encoder);
        let case = expr(ExprCore::Case {
            arms: vec![CaseArm {
                condition: apply(Builtin::Eq, vec![ix(1), num("1")]),
                body: num("2"),
            }],
            other: None,
        });
        assert_eq!(
            encoder.encode_idv(&case, &env, &neither_mode())?,
            "(ite (= smt__v (smt__TLA____Cast__Int 1)) (smt__TLA____Cast__Int 2) smt__TLA____Anon__incomplete__case__error__5)"
        );
        assert_eq!(
            encoder.anonymous.get("Anon_incomplete_case_error_5"),
            Some(&0)
        );
        assert_eq!(session.case_errors, 5);
        Ok(())
    }

    #[test]
    fn encodes_primes_at_and_records() -> Result<()> {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let env = get_env(&encoder);
        let primed = expr(ExprCore::Opaque {
            name: "v#prime".to_string(),
        });
        assert_eq!(
            encoder.encode_idv(&primed, &env, &neither_mode())?,
            "smt__v__prime"
        );
        let at = expr(ExprCore::At { is_except: true });
        assert_eq!(
            encoder.encode_idv(&at, &env, &mode(Polarity::Neither, Some("smt__f"), 0))?,
            "smt__f"
        );
        let record = expr(ExprCore::Record {
            fields: vec![
                Field {
                    name: "b".to_string(),
                    value: ix(1),
                },
                Field {
                    name: "a".to_string(),
                    value: ix(1),
                },
            ],
        });
        encoder.encode_idv(&record, &env, &neither_mode())?;
        let fields = Some(vec!["b".to_string(), "a".to_string()]);
        assert_eq!(encoder.record_fields.get("Record_b_a").cloned(), fields);
        assert_eq!(encoder.record_fields.get("RecordSet_b_a").cloned(), fields);
        Ok(())
    }

    #[test]
    fn flattens_before_the_fact() -> Result<()> {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let env = get_env(&encoder);
        let set = expr(ExprCore::SetSt {
            name: "e".to_string(),
            domain: ix(2),
            body: apply(Builtin::Mem, vec![ix(1), ix(3)]),
        });
        assert_eq!(
            encoder.encode_idv(&set, &env, &mode(Polarity::Neither, None, 2))?,
            "(smt__TLA____SetSt__flatnd__1 smt__S)"
        );
        let entries = encoder.get_entries("(assert (?unprimable true))");
        assert_eq!(
            get_texts(&entries),
            [
                "smt__TLA____SetSt__flatnd__1 SetSt (smt__TLA____Mem e#2 smt__S)",
                "(assert true)"
            ]
        );
        let lines = encoder
            .flattened()
            .get("smt__TLA____SetSt__flatnd__1")
            .map(|flat| flat.get_lines(&HashSet::new()));
        assert_eq!(
            lines,
            Some(vec![
                "(declare-fun smt__TLA____SetSt__flatnd__1 (Idv) Idv)".to_string(),
                "(assert (! (forall ((a Idv) (x Idv)) (! (= (smt__TLA____Mem x (smt__TLA____SetSt__flatnd__1 a)) (and (smt__TLA____Mem x a) (smt__TLA____Mem x smt__S))) :pattern ((smt__TLA____Mem x (smt__TLA____SetSt__flatnd__1 a))) :pattern ((smt__TLA____Mem x a) (smt__TLA____SetSt__flatnd__1 a)))) :named |SetStDef TLA__SetSt_flatnd_1|))".to_string(),
            ])
        );
        Ok(())
    }

    #[test]
    fn reports_what_it_cannot_encode() {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let env = get_env(&encoder);
        let applied = apply(
            Builtin::Mem,
            vec![
                expr(ExprCore::Apply {
                    operator: ix(2),
                    args: vec![num("1")],
                }),
                ix(1),
            ],
        );
        assert_eq!(
            encoder.encode_idv(&applied, &env, &neither_mode()),
            Err(ObligationError::prover(UNEXPECTED_ERROR))
        );
        assert_eq!(
            encoder.encode_idv(&ix(3), &env, &neither_mode()),
            Err(ObligationError::prover(UNEXPECTED_ERROR))
        );
        assert_eq!(
            encoder.encode_bool(&apply(Builtin::Neg, Vec::new()), &env, &neither_mode()),
            Err(ObligationError::prover(
                "Type.Synthesize: Unexpected builtin"
            ))
        );
    }

    #[test]
    fn checks_operator_arity_before_rewriting_multi_argument_functions() -> Result<()> {
        use crate::expression::Level;

        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let mut env = None;
        for name in ["P", "Q"] {
            env = push(
                &env,
                Binding::Operator {
                    symbol: format!("smt__{name}"),
                    arity: 1,
                },
            );
        }
        env = push(
            &env,
            Binding::Constant {
                symbol: "smt__S".into(),
            },
        );
        for name in ["F", "G"] {
            env = push(
                &env,
                Binding::SecondOrder {
                    name: name.into(),
                    shapes: vec![1],
                },
            );
        }
        let body = expr(ExprCore::Apply {
            operator: ix(4),
            args: vec![ix(7)],
        });
        let function = expr(ExprCore::Fcn {
            bounds: vec![
                Bound {
                    name: "i".into(),
                    level: Level::Constant,
                    domain: BoundDomain::Domain(ix(3)),
                },
                Bound {
                    name: "j".into(),
                    level: Level::Constant,
                    domain: BoundDomain::Ditto,
                },
            ],
            body,
        });
        assert_eq!(
            encoder.encode_idv(&function, &env, &neither_mode())?,
            "(smt__TLA____FunFcn__flatnd__2 (smt__TLA____Product__2 smt__S smt__S))"
        );
        let named = encoder
            .flattened()
            .get("smt__G__flatnd__1")
            .expect("flattened G");
        assert_eq!(named.visit, "smt__Q");
        Ok(())
    }

    #[test]
    fn rejects_ill_typed_operator_arguments_and_unresolved_at() {
        let mut session = EncodingSession::default();
        let mut encoder = create_encoder(&mut session);
        let mut env = push(
            &None,
            Binding::Operator {
                symbol: "smt__P".into(),
                arity: 2,
            },
        );
        env = push(
            &env,
            Binding::SecondOrder {
                name: "F".into(),
                shapes: vec![1],
            },
        );
        let args = [
            (ix(2), "Impossible operator conversion"),
            (
                expr(ExprCore::Internal {
                    builtin: Builtin::Mem,
                }),
                "Unexpected builtin",
            ),
            (
                expr(ExprCore::Lambda {
                    params: vec![Param {
                        name: "p".into(),
                        shape: 1,
                        location: None,
                    }],
                    body: ix(1),
                }),
                "Expected a first-order operator",
            ),
        ];
        for (argument, message) in args {
            let application = expr(ExprCore::Apply {
                operator: ix(1),
                args: vec![argument],
            });
            assert_eq!(
                encoder.encode_idv(&application, &env, &neither_mode()),
                Err(ObligationError::prover(format!(
                    "Type.Synthesize: {message}"
                )))
            );
        }
        let at = expr(ExprCore::At { is_except: false });
        assert_eq!(
            encoder.encode_idv(&at, &env, &mode(Polarity::Neither, Some("smt__f"), 0)),
            Err(ObligationError::prover(
                "Type.Synthesize: Unexpected At constructor"
            ))
        );
    }

    #[test]
    fn fails_type_synthesis_before_numbering_case_errors() {
        let mut session = EncodingSession {
            case_errors: 10,
            ..EncodingSession::default()
        };
        let case = expr(ExprCore::Case {
            arms: vec![CaseArm {
                condition: expr(ExprCore::Internal {
                    builtin: Builtin::TRUE,
                }),
                body: num("1"),
            }],
            other: None,
        });
        let sequent = Sequent {
            context: Vec::new(),
            active: apply(
                Builtin::Eq,
                vec![case, expr(ExprCore::At { is_except: true })],
            ),
        };
        assert_eq!(
            crate::smt::encode::encode_smt(&sequent, "UFNIA", &mut session),
            Err(ObligationError::prover(
                "Type.Synthesize: Unexpected At constructor"
            ))
        );
        assert_eq!(session.case_errors, 10);
    }

    #[test]
    fn interprets_integer_literals_as_ocaml_ints() {
        for (text, expected) in [
            ("0b1010", Some(10)),
            ("", None),
            ("+12", Some(12)),
            ("007", Some(7)),
            (" 12 ", None),
            ("0x1F", Some(31)),
            ("-0", Some(0)),
            ("4611686018427387903", Some((1 << 62) - 1)),
            ("4611686018427387904", None),
            ("-4611686018427387904", Some(-(1 << 62))),
            ("-4611686018427387905", None),
            ("123456789012345678901234567890", None),
            ("0x7fff_ffff_ffff_ffff", Some(-1)),
            ("-0x1", Some(-1)),
            ("\\h1F", None),
            ("1_0", Some(10)),
            ("\u{ff11}", None),
        ] {
            assert_eq!(smt_integer(text), expected, "{text}");
        }
    }
}
