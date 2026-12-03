use std::collections::{HashMap, HashSet};

use crate::errors::{ObligationError, Result};
use crate::expression::is_js_space;
use crate::smt::format::{TLA_PREFIX, format_name};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identifier {
    pub base: String,
    pub salt: usize,
    pub name: String,
}

fn get_salted_name(base: &str, salt: usize) -> String {
    if salt == 0 {
        base.to_string()
    } else {
        format!("{base}_{salt}")
    }
}

#[derive(Clone, Debug)]
pub struct ContextExit {
    name: String,
    base: String,
    previous: Option<usize>,
}

#[derive(Debug, Default)]
pub struct Context {
    salts: HashMap<String, usize>,
    pub names: HashSet<String>,
}

// Ctx.maybe_adj: a name is its formatted base, salted past the last one with that base and past
// every name in scope.
pub fn create_context() -> Context {
    Context::default()
}

impl Context {
    pub fn adjoin(&self, raw: &str) -> Identifier {
        self.adjoin_formatted(format_name(raw))
    }

    fn adjoin_formatted(&self, base: String) -> Identifier {
        let start = self.salts.get(&base).map_or(0, |salt| salt + 1);
        let salt = (start..start + self.names.len() + 1)
            .find(|candidate| !self.names.contains(&get_salted_name(&base, *candidate)))
            .unwrap_or(start);
        let name = get_salted_name(&base, salt);
        Identifier { base, salt, name }
    }

    pub fn enter(&mut self, identifier: &Identifier) -> ContextExit {
        let previous = self.salts.insert(identifier.base.clone(), identifier.salt);
        self.names.insert(identifier.name.clone());
        ContextExit {
            name: identifier.name.clone(),
            base: identifier.base.clone(),
            previous,
        }
    }

    pub fn exit(&mut self, exit: ContextExit) {
        self.names.remove(&exit.name);
        match exit.previous {
            None => self.salts.remove(&exit.base),
            Some(previous) => self.salts.insert(exit.base, previous),
        };
    }
}

enum Exit {
    Context(ContextExit),
    Renames { raw: String, stack: Vec<String> },
}

struct BinderScope {
    depth: i64,
    exits: Vec<Exit>,
}

#[derive(Default)]
struct Renames {
    by_name: HashMap<String, Vec<String>>,
    indexed: Vec<String>,
    printed: Vec<String>,
}

impl BinderScope {
    fn bind(&mut self, raw: &str, context: &mut Context, renames: &mut Renames) -> String {
        let identifier = context.adjoin(remove_depth(raw));
        renames.indexed.push(raw.to_owned());
        renames.printed.push(identifier.name.clone());
        let stack = renames.by_name.entry(raw.to_owned()).or_default();
        self.exits.push(Exit::Context(context.enter(&identifier)));
        self.exits.push(Exit::Renames {
            raw: raw.to_owned(),
            stack: stack.clone(),
        });
        stack.push(identifier.name.clone());
        identifier.name
    }
}

pub struct Printer<'declared> {
    declared: &'declared HashMap<String, Identifier>,
    context: Context,
    builtin_names: HashMap<String, String>,
    global_slots: Vec<String>,
    anonymous_slots: usize,
    pub fact_salts: Vec<usize>,
}

// Smtlib.pp_print_obligation names each declaration for the rest of the obligation, and each
// quantifier's variables within it, so a variable's name depends on the names in scope.
pub fn create_printer(declared: &HashMap<String, Identifier>) -> Printer<'_> {
    Printer {
        declared,
        context: create_context(),
        builtin_names: HashMap::new(),
        global_slots: Vec::new(),
        anonymous_slots: 0,
        fact_salts: Vec::new(),
    }
}

pub(super) fn get_tokens(line: &str) -> Vec<(usize, &str)> {
    let mut tokens = Vec::new();
    let mut index = 0;
    while let Some(character) = line.get(index..).and_then(|tail| tail.chars().next()) {
        let tail = &line[index..];
        let length = if character == '|' {
            tail[1..].find('|').map(|close| close + 2)
        } else if character == '(' || character == ')' {
            Some(1)
        } else if is_js_space(character) {
            None
        } else {
            Some(
                tail.find(|other: char| is_js_space(other) || matches!(other, '(' | ')' | '|'))
                    .unwrap_or(tail.len()),
            )
        };
        match length {
            Some(length) => {
                tokens.push((index, &tail[..length]));
                index += length;
            }
            None => index += character.len_utf8(),
        }
    }
    tokens
}

fn remove_depth(raw: &str) -> &str {
    let digits = raw.len()
        - raw
            .trim_end_matches(|other: char| other.is_ascii_digit())
            .len();
    let stem = &raw[..raw.len() - digits];
    match stem.strip_suffix('#') {
        Some(name) if digits > 0 => name,
        _ => raw,
    }
}

impl Printer<'_> {
    pub(super) fn enter_slot(&mut self, name: Option<String>) {
        let name = name.unwrap_or_else(|| {
            let name = get_salted_name("smt__", self.anonymous_slots);
            self.anonymous_slots += 1;
            name
        });
        self.global_slots.push(name);
    }

    // The LET right-hand sides keep their sequential indices, but Smtlib prints them
    // all in the outer context. Local binders inside an RHS extend both contexts.
    fn let_reference(&self, token: &str, scope: &Renames) -> Result<Option<String>> {
        if scope.indexed.len() == scope.printed.len() {
            return Ok(None);
        }
        let mut indexed = self.global_slots.iter().chain(&scope.indexed).rev();
        let Some(index) = indexed.position(|name| name == token) else {
            return Ok(None);
        };
        let name = self
            .global_slots
            .iter()
            .chain(&scope.printed)
            .rev()
            .nth(index)
            .ok_or_else(|| ObligationError::prover("nth"))?;
        Ok(Some(self.builtin_names.get(name).unwrap_or(name).clone()))
    }

    fn let_bindings(
        &mut self,
        line: &str,
        tokens: &[(usize, &str)],
        mut index: usize,
        scope: &mut BinderScope,
        renames: &mut Renames,
    ) -> Result<(usize, String)> {
        let mut values = Vec::new();
        while tokens.get(index).is_some_and(|t| t.1 == "(") {
            let raw = tokens
                .get(index + 1)
                .ok_or_else(ObligationError::assert_failure)?
                .1;
            let start = tokens
                .get(index + 2)
                .ok_or_else(ObligationError::assert_failure)?
                .0;
            index += 2;
            let mut depth = 0;
            while let Some((_, token)) = tokens.get(index) {
                match *token {
                    "(" => depth += 1,
                    ")" if depth == 0 => break,
                    ")" => depth -= 1,
                    _ => {}
                }
                index += 1;
            }
            let end = tokens
                .get(index)
                .ok_or_else(ObligationError::assert_failure)?
                .0;
            values.push((raw, self.resolve_scoped(&line[start..end], renames)?));
            renames.indexed.push(raw.to_owned());
            index += 1;
        }
        renames
            .indexed
            .truncate(renames.indexed.len() - values.len());
        let mut bindings = Vec::with_capacity(values.len());
        for (raw, value) in values {
            let name = scope.bind(raw, &mut self.context, renames);
            bindings.push(format!("({name} {value})"));
        }
        bindings.reverse();
        Ok((index, format!("({})", bindings.join(" "))))
    }

    pub fn resolve(&mut self, line: &str) -> Result<String> {
        if let Some(rest) = line.strip_prefix("(declare-fun ") {
            let declaration = &rest[..rest.find(is_js_space).unwrap_or(rest.len())];
            if !declaration.is_empty() {
                match self.declared.get(declaration) {
                    Some(identifier) => {
                        self.context.enter(identifier);
                    }
                    None if declaration.starts_with(TLA_PREFIX) => {
                        let identifier =
                            self.context.adjoin_formatted(declaration.replace('?', ""));
                        self.context.enter(&identifier);
                        if identifier.name != declaration {
                            self.builtin_names
                                .insert(declaration.to_owned(), identifier.name.clone());
                            return Ok(format!(
                                "(declare-fun {}{}",
                                identifier.name,
                                &rest[declaration.len()..]
                            ));
                        }
                    }
                    None => {
                        self.context.names.insert(declaration.to_string());
                    }
                }
                return Ok(line.to_string());
            }
        }
        self.resolve_scoped(line, &mut Renames::default())
    }

    fn resolve_scoped(&mut self, line: &str, renames: &mut Renames) -> Result<String> {
        let tokens = get_tokens(line);
        let token_at = |index: usize| tokens.get(index).map(|token| token.1);
        let mut replacements: HashMap<usize, (usize, String)> = HashMap::new();
        let mut scopes: Vec<BinderScope> = Vec::new();
        let mut index = 0;
        let mut depth = 0i64;
        while index < tokens.len() {
            let token = tokens[index].1;
            if token == "("
                && matches!(token_at(index + 1), Some("forall" | "exists" | "let"))
                && token_at(index + 2) == Some("(")
            {
                depth += 1;
                let mut scope = BinderScope {
                    depth,
                    exits: Vec::new(),
                };
                let bindings = index + 2;
                index = bindings + 1;
                if token_at(bindings - 1) == Some("let") {
                    let (end, text) =
                        self.let_bindings(line, &tokens, index, &mut scope, renames)?;
                    replacements.insert(bindings, (end, text));
                    index = end;
                } else {
                    while token_at(index) == Some("(") {
                        let raw =
                            token_at(index + 1).ok_or_else(ObligationError::assert_failure)?;
                        let name = scope.bind(raw, &mut self.context, renames);
                        replacements.insert(index + 1, (index + 1, name));
                        index += 4;
                    }
                }
                scopes.push(scope);
                index += 1;
                continue;
            }
            if token == "(" {
                depth += 1;
            }
            if token == ")" {
                if scopes.last().map(|scope| scope.depth) == Some(depth)
                    && let Some(scope) = scopes.pop()
                {
                    for exit in scope.exits.into_iter().rev() {
                        match exit {
                            Exit::Context(exit) => self.context.exit(exit),
                            Exit::Renames { raw, stack } => {
                                renames.by_name.insert(raw, stack);
                                renames.indexed.pop();
                                renames.printed.pop();
                            }
                        }
                    }
                }
                depth -= 1;
            }
            if let Some(name) = self.let_reference(token, renames)? {
                replacements.insert(index, (index, name));
            } else if let Some(salt) = token
                .strip_prefix("?fact_")
                .and_then(|index| index.parse::<usize>().ok())
                .and_then(|index| self.fact_salts.get(index))
            {
                replacements.insert(index, (index, get_salted_name("smt__", *salt)));
            } else if let Some(name) = renames
                .by_name
                .get(token)
                .and_then(|stack| stack.last())
                .or_else(|| self.builtin_names.get(token))
            {
                replacements.insert(index, (index, name.clone()));
            }
            index += 1;
        }
        let mut resolved = String::with_capacity(line.len());
        let mut position = 0;
        while position < tokens.len() {
            let mut token = tokens[position];
            if let Some((last, name)) = replacements.get(&position) {
                resolved.push_str(name);
                position = *last;
                token = tokens[position];
            } else {
                resolved.push_str(token.1);
            }
            position += 1;
            let end = tokens.get(position).map_or(line.len(), |next| next.0);
            resolved.push_str(&line[token.0 + token.1.len()..end]);
        }
        Ok(resolved)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn show(identifier: &Identifier) -> String {
        format!(
            "{}/{}/{}",
            identifier.base, identifier.salt, identifier.name
        )
    }

    #[test]
    fn adjoins_names() {
        assert_eq!(
            {
                let mut context = create_context();
                let first = context.adjoin("x");
                let exit_first = context.enter(&first);
                let second = context.adjoin("x");
                let exit_second = context.enter(&second);
                let third = context.adjoin("x");
                context.exit(exit_second);
                let fourth = context.adjoin("x");
                context.exit(exit_first);
                let fifth = context.adjoin("x");
                context.names.insert("smt__y".to_string());
                let sixth = context.adjoin("y");
                let seventh = context.adjoin("a b");
                [first, second, third, fourth, fifth, sixth, seventh]
                    .iter()
                    .map(show)
                    .collect::<Vec<_>>()
                    .join(";")
            },
            "smt__x/0/smt__x;smt__x/1/smt__x_1;smt__x/2/smt__x_2;smt__x/1/smt__x_1;smt__x/0/smt__x;smt__y/1/smt__y_1;smt__aspace__b/0/smt__aspace__b"
        );
    }

    #[test]
    fn prints_lines() {
        assert_eq!(
            {
                let declared = HashMap::from([(
                    "smt__y".to_string(),
                    Identifier {
                        base: "smt__y".to_string(),
                        salt: 1,
                        name: "smt__y_1".to_string(),
                    },
                )]);
                let mut printer = create_printer(&declared);
                ["(declare-fun smt__x () Idv)", "(declare-fun smt__y () Idv)", "(assert (forall ((x#0 Idv) (y#1 Idv)) (! (= x#0 y#1) :pattern ((f x#0)))))", "(assert (forall ((x#0 Idv)) (and (P x#0) (forall ((x#1 Idv)) (Q x#0 x#1)) (exists ((x#0 Int)) (R x#0)) (S x#0))))", "(assert (! (forall ((x#0 Idv)) x#0) :named |Goal x#0 (|))", "  (a  b)\t", "", "(a |b c)", "(declare-fun  z)", "(assert (forall ((smt__y#2 Idv)) (= smt__y#2 smt__y)))", "(forall ((\u{e9}#3 Idv)) (p \u{e9}#3))\u{a0}x", "(forall ((x#0 Idv)) (p x#0))) (q x#0)"].iter().map(|line| printer.resolve(line).unwrap_or_else(|error| format!("ERR {}: {}", error.name(), error.message()))).collect::<Vec<_>>().join("\n")
            },
            "(declare-fun smt__x () Idv)\n(declare-fun smt__y () Idv)\n(assert (forall ((smt__x_1 Idv) (smt__y_2 Idv)) (! (= smt__x_1 smt__y_2) :pattern ((f smt__x_1)))))\n(assert (forall ((smt__x_1 Idv)) (and (P smt__x_1) (forall ((smt__x_2 Idv)) (Q smt__x_1 smt__x_2)) (exists ((smt__x_2 Int)) (R smt__x_2)) (S smt__x_1))))\n(assert (! (forall ((smt__x_1 Idv)) smt__x_1) :named |Goal x#0 (|))\n(a  b)\t\n\n(a |b c)\n(declare-fun  z)\n(assert (forall ((smt__smt____y Idv)) (= smt__smt____y smt__y)))\n(forall ((smt__\u{e9} Idv)) (p smt__\u{e9}))\u{a0}x\n(forall ((smt__x_1 Idv)) (p smt__x_1))) (q x#0)"
        );
        assert!(
            create_printer(&HashMap::new())
                .resolve("(forall ((")
                .is_err()
        );
    }
}
