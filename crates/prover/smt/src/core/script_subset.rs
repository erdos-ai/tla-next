//! Validate the supported single-query SMT-LIB fragment and remove commands rejected by
//! Z3's logic checker before passing the script to the prover.

mod declarations;
mod raw_logic;

use super::smtlib_sorts::{SortContext, SortDecl};
use declarations::{Assertions, CommandScopes};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::ops::Range;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Token<'a> {
    Open,
    Close,
    Symbol(&'a str),
    Quoted(&'a str),
    String,
}

struct Lexeme<'a> {
    token: Token<'a>,
    start: usize,
}

enum Node<'a> {
    Atom(Token<'a>),
    List(Vec<usize>),
}

fn is_name_char(byte: u8) -> bool {
    byte.is_ascii_alphanumeric()
        || matches!(byte, b'_' | b',' | b'~' | b'.' | b'$' | b'?' | b'-' | b'!')
}

fn is_operator_char(byte: u8) -> bool {
    matches!(
        byte,
        b'=' | b'>' | b'<' | b'+' | b'-' | b'*' | b'!' | b':' | b'/'
    )
}

fn tokenize(text: &str) -> Result<Vec<Lexeme<'_>>, String> {
    let bytes = text.as_bytes();
    let mut lexemes = Vec::new();
    let mut position = 0;
    while position < bytes.len() {
        let byte = bytes[position];
        let start = position;
        let token = match byte {
            b';' => {
                position = bytes[position..]
                    .iter()
                    .position(|current| *current == b'\n')
                    .map_or(bytes.len(), |offset| position + offset + 1);
                continue;
            }
            b' ' | b'\n' | b'\t' | b'\r' => {
                position += 1;
                continue;
            }
            b'(' => {
                position += 1;
                Token::Open
            }
            b')' => {
                position += 1;
                Token::Close
            }
            b'|' => {
                let length = bytes[position + 1..]
                    .iter()
                    .position(|current| *current == b'|')
                    .ok_or("an unterminated quoted symbol")?;
                let quoted = &text[position + 1..position + 1 + length];
                if !quoted.bytes().all(|current| {
                    ((b' '..=b'~').contains(&current) || matches!(current, b'\n' | b'\r' | b'\t'))
                        && current != b'\\'
                }) {
                    return Err("a quoted symbol outside printable ASCII".into());
                }
                position += length + 2;
                Token::Quoted(quoted)
            }
            b'"' => {
                position += 1;
                loop {
                    let offset = bytes[position..]
                        .iter()
                        .position(|byte| *byte == b'"')
                        .ok_or("an unterminated string")?;
                    position += offset + 1;
                    if bytes.get(position) != Some(&b'"') {
                        break;
                    }
                    position += 1;
                }
                Token::String
            }
            _ => {
                while position < bytes.len()
                    && (is_name_char(bytes[position]) || is_operator_char(bytes[position]))
                {
                    position += 1;
                }
                if position == start
                    || position < bytes.len()
                        && !matches!(
                            bytes[position],
                            b' ' | b'\n' | b'\t' | b'\r' | b'(' | b')' | b';'
                        )
                {
                    return Err(format!(
                        "the character {:?}",
                        text[position..].chars().next().unwrap_or(' ')
                    ));
                }
                Token::Symbol(&text[start..position])
            }
        };
        lexemes.push(Lexeme { token, start });
    }
    Ok(lexemes)
}

type Commands = Vec<(usize, Range<usize>)>;

fn read<'a>(lexemes: &[Lexeme<'a>]) -> Result<(Vec<Node<'a>>, Commands), String> {
    let mut nodes = Vec::new();
    let mut commands = Vec::new();
    let mut stack: Vec<(Vec<usize>, usize)> = Vec::new();
    for lexeme in lexemes {
        let node = match lexeme.token {
            Token::Open => {
                stack.push((Vec::new(), lexeme.start));
                continue;
            }
            Token::Close => {
                let Some((list, start)) = stack.pop() else {
                    return Err("an unbalanced parenthesis".into());
                };
                if stack.is_empty() {
                    commands.push((nodes.len(), start..lexeme.start + 1));
                }
                Node::List(list)
            }
            atom => {
                if stack.is_empty() {
                    return Err("a command that is not a list".into());
                }
                Node::Atom(atom)
            }
        };
        if let Some(top) = stack.last_mut() {
            top.0.push(nodes.len());
        }
        nodes.push(node);
    }
    if !stack.is_empty() {
        return Err("a command the text ends inside".into());
    }
    Ok((nodes, commands))
}

fn is_numeral(text: &str) -> bool {
    text == "0"
        || text.starts_with(|first: char| ('1'..='9').contains(&first))
            && text.bytes().all(|byte| byte.is_ascii_digit())
}

fn is_name(text: &str) -> bool {
    text.starts_with(|first: char| first.is_ascii_alphabetic() || first == '_')
        && text.bytes().all(is_name_char)
        && !is_builtin_sort_name(text)
        && ![
            "_", "as", "let", "exists", "forall", "match", "par", "lambda", "true", "false", "and",
            "or", "not", "xor", "ite", "distinct", "div", "mod", "rem", "abs", "to_real", "to_int",
            "is_int",
        ]
        .contains(&text)
}

pub(super) fn is_builtin_sort_name(name: &str) -> bool {
    [
        "Bool",
        "bool",
        "Int",
        "Real",
        "Array",
        "=>",
        "Set",
        "bv",
        "BitVec",
        "Seq",
        "String",
        "StringSequence",
        "RegEx",
        "RegLan",
        "FloatingPoint",
        "Float16",
        "Float32",
        "Float64",
        "Float128",
        "RoundingMode",
    ]
    .contains(&name)
}

fn is_decimal(text: &str) -> bool {
    text.split_once('.').is_some_and(|(integer, fraction)| {
        is_numeral(integer) && !fraction.is_empty() && fraction.bytes().all(|b| b.is_ascii_digit())
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Sort {
    Bool,
    Int,
    Real,
    Uninterpreted(usize),
}

impl Sort {
    fn is_arithmetic(self) -> bool {
        matches!(self, Self::Int | Self::Real)
    }
}

// smt_logics::supported_logic in Z3 4.8.9. logic_has_arith enables the arithmetic
// plugin; the remaining supported logics enable only other theory plugins.
const LOGICS_WITH_ARITH: &[&str] = &[
    "ALIA",
    "ALL",
    "AUFLIA",
    "AUFLIRA",
    "AUFNIA",
    "AUFNIRA",
    "CSP",
    "FP",
    "HORN",
    "LIA",
    "LRA",
    "NIA",
    "NRA",
    "QF_ALIA",
    "QF_ANIA",
    "QF_AUFLIA",
    "QF_AUFLIRA",
    "QF_AUFNIA",
    "QF_AUFNIRA",
    "QF_BVFP",
    "QF_BVRE",
    "QF_FD",
    "QF_FP",
    "QF_FPBV",
    "QF_FPLRA",
    "QF_IDL",
    "QF_LIA",
    "QF_LIRA",
    "QF_LRA",
    "QF_NIA",
    "QF_NIRA",
    "QF_NRA",
    "QF_RDL",
    "QF_S",
    "QF_SLIA",
    "QF_UFIDL",
    "QF_UFLIA",
    "QF_UFLRA",
    "QF_UFNIA",
    "QF_UFNIRA",
    "QF_UFNRA",
    "QF_UFRDL",
    "UFIDL",
    "UFLIA",
    "UFLRA",
    "UFNIA",
    "UFNIRA",
    "UFNRA",
];
const LOGICS_WITHOUT_ARITH: &[&str] = &[
    "ABV", "AUFBV", "BV", "QF_ABV", "QF_AUFBV", "QF_AX", "QF_BV", "QF_DT", "QF_UF", "QF_UFBV",
    "SMTFD", "UF", "UFBV",
];

pub(super) fn has_arithmetic_names(logic: &str) -> bool {
    !LOGICS_WITHOUT_ARITH.contains(&logic)
}

fn unmetered_builtin(name: &str, args: &[Sort]) -> bool {
    let arity = args.len();
    matches!(name, "abs" | "rem")
        || arity == 1
            && matches!(
                name,
                "+" | "*" | "and" | "or" | "xor" | "distinct" | "<" | "<=" | ">" | ">="
            )
        || arity > 2 && matches!(name, "div" | "/")
        || matches!(
            (name, args),
            ("to_real", [Sort::Real])
                | ("to_int" | "is_int", [Sort::Int])
                | (
                    "ite",
                    [Sort::Bool, Sort::Int, Sort::Real] | [Sort::Bool, Sort::Real, Sort::Int]
                )
        )
}

pub(super) fn numeral_as_real(logic: &str) -> bool {
    matches!(
        logic,
        "QF_RDL" | "QF_LRA" | "UFLRA" | "LRA" | "NRA" | "QF_NRA" | "QF_UFNRA" | "QF_UFLRA"
    )
}

pub(super) fn has_int_name(logic: &str) -> bool {
    has_arithmetic_names(logic) && !matches!(logic, "NRA" | "QF_NRA" | "QF_UFNRA")
}

#[derive(Clone, Copy)]
pub(super) struct Logic {
    uf: bool,
    ints: bool,
    reals: bool,
    quantifiers: bool,
    nonlinear: bool,
    diff: bool,
    // smt_logics::logic_has_reals_only: Z3 reads a numeral as a real.
    numeral_as_real: bool,
    // cmd_context registers the arithmetic plugin's sort and operator names only in these logics.
    arith_names: bool,
    int_name: bool,
    // Not in check_logic's table: Z3 checks nothing.
    unknown: bool,
}

impl Logic {
    // check_logic::set_logic, Z3 4.8.9: uninterpreted functions, integers, quantifiers, nonlinear
    // arithmetic and difference arithmetic per logic.
    pub(super) fn of(name: &str) -> Logic {
        let flags = match name {
            "AUFLIA" | "AUFLIRA" => Some((true, true, true, false, false)),
            "AUFNIRA" | "UFNIA" => Some((true, true, true, true, false)),
            "LRA" => Some((false, false, true, false, false)),
            "QF_ABV" | "QF_AX" | "QF_BV" | "QF_LRA" => Some((false, false, false, false, false)),
            "QF_AUFBV" | "QF_UFBV" | "QF_DT" | "QF_UF" | "QF_UFLRA" | "SMTFD" => {
                Some((true, false, false, false, false))
            }
            "QF_AUFLIA" | "QF_UFLIA" | "QF_S" | "QF_SLIA" => {
                Some((true, true, false, false, false))
            }
            "QF_IDL" => Some((false, true, false, false, true)),
            "QF_RDL" => Some((false, false, false, false, true)),
            "QF_LIA" => Some((false, true, false, false, false)),
            "QF_NIA" => Some((false, true, false, true, false)),
            "QF_NRA" => Some((false, false, false, true, false)),
            "QF_UFIDL" => Some((true, true, false, false, true)),
            "QF_UFNRA" => Some((true, false, false, true, false)),
            "UFLRA" | "UFBV" => Some((true, false, true, false, false)),
            "QF_FD" => Some((true, true, false, true, false)),
            _ => None,
        };
        let numeral_as_real = numeral_as_real(name);
        let (uf, ints, quantifiers, nonlinear, diff) = flags.unwrap_or_default();
        Logic {
            uf,
            ints,
            quantifiers,
            nonlinear,
            diff,
            numeral_as_real,
            reals: numeral_as_real || matches!(name, "AUFLIRA" | "AUFNIRA" | "QF_S" | "QF_SLIA"),
            arith_names: has_arithmetic_names(name),
            int_name: has_int_name(name),
            unknown: flags.is_none(),
        }
    }

    fn has_sort_name(&self, sort: Sort) -> bool {
        (!sort.is_arithmetic() || self.arith_names) && (sort != Sort::Int || self.int_name)
    }

    // check_sort: whether a sort passes. A declared sort is of the user_sort family, so its check
    // (`get_family_id() == null_family_id`) never fires: Idv passes under every logic, as a
    // constant of it does (`(declare-fun smt__TLA____IntSet () Idv)` under QF_LIA).
    fn allows(&self, sort: Sort) -> bool {
        self.unknown
            || match sort {
                Sort::Int => self.ints,
                Sort::Real => self.reals,
                _ => true,
            }
    }
}

enum Fault {
    // Z3 prints an error and reads on: the command is dropped.
    Dropped,
    OutsideLogic,
    Unread(String),
}

impl From<String> for Fault {
    fn from(message: String) -> Fault {
        Fault::Unread(message)
    }
}

impl From<&str> for Fault {
    fn from(message: &str) -> Fault {
        Fault::Unread(message.into())
    }
}

struct Scope<'a> {
    parent: Option<usize>,
    names: Vec<(&'a str, Sort)>,
}

enum Task<'a> {
    Term(usize, usize),
    Apply(usize, usize),
    LetBody {
        parent: usize,
        names: Vec<&'a str>,
        body: usize,
    },
    EndLet,
    BoolBody,
    UnsupportedAttribute,
    Discard,
}

struct Checker<'a> {
    commands: CommandScopes<'a>,
    nodes: Vec<Node<'a>>,
    logic: Logic,
    labels: super::smtlib_parser::Labels,
    sorts: HashMap<&'a str, SortDecl<'a, Sort>>,
    sort_instances: HashMap<(usize, Vec<Sort>), Sort>,
    funcs: HashMap<&'a str, (Vec<Sort>, Sort)>,
    dropped: HashSet<&'a str>,
    symbols: HashMap<&'a str, usize>,
    named: HashMap<&'a str, Option<(bool, bool)>>,
    scopes: Vec<Scope<'a>>,
    quantified: bool,
    arithmetic: bool,
    check_expanded_logic: bool,
    has_rlimit: bool,
    referenced_assertion: bool,
}

impl<'a> SortContext<'a, Sort> for Checker<'a> {
    fn sort_symbol(&self, id: usize) -> Option<&'a str> {
        self.symbol(id)
            .filter(|name| is_name(name) || matches!(*name, "Bool" | "Int" | "Real"))
    }

    fn sort_list(&self, id: usize) -> Option<&[usize]> {
        self.list(id)
    }

    fn sort_decl(&self, name: &str) -> Option<&SortDecl<'a, Sort>> {
        self.sorts.get(name).filter(
            |decl| !matches!(decl, SortDecl::Fixed(sort) if !self.logic.has_sort_name(*sort)),
        )
    }
}

impl<'a> Checker<'a> {
    fn symbol(&self, id: usize) -> Option<&'a str> {
        match self.nodes[id] {
            Node::Atom(Token::Symbol(text)) => Some(text),
            _ => None,
        }
    }

    fn list(&self, id: usize) -> Option<&[usize]> {
        match &self.nodes[id] {
            Node::List(list) => Some(list),
            Node::Atom(_) => None,
        }
    }

    fn sort(&mut self, id: usize) -> Option<Sort> {
        if let Some(SortDecl::Fixed(sort)) = self.symbol(id).and_then(|name| self.sorts.get(name)) {
            return Some(*sort);
        }
        let mut cache = std::mem::take(&mut self.sort_instances);
        let offset = self.nodes.len();
        let result = self.instantiate_sort(id, &mut cache, |_, index| {
            Sort::Uninterpreted(offset + index)
        });
        self.sort_instances = cache;
        result.ok()
    }

    fn find_bound(&self, scope: usize, name: &str) -> Option<(usize, Sort)> {
        let mut current = Some(scope);
        while let Some(index) = current {
            let found = self.scopes[index]
                .names
                .iter()
                .rev()
                .find(|bound| bound.0 == name);
            if let Some(bound) = found {
                return Some((index, bound.1));
            }
            current = self.scopes[index].parent;
        }
        None
    }

    fn bind(&mut self, id: usize, parent: usize) -> Result<usize, Fault> {
        let declarations = self.list(id).ok_or("malformed bound names")?.to_vec();
        let mut names: Vec<(&'a str, Sort)> = Vec::new();
        for declaration in declarations {
            let (name, sort) = match self.list(declaration) {
                Some([name, sort]) => (self.symbol(*name), self.sort(*sort)),
                _ => (None, None),
            };
            let (Some(name), Some(sort)) = (name.filter(|name| is_name(name)), sort) else {
                return Err("malformed bound names".into());
            };
            if !self.logic.has_sort_name(sort) {
                return Err(Fault::Dropped);
            }
            if names.iter().any(|bound| bound.0 == name) {
                return Err(format!("{name} bound twice").into());
            }
            names.push((name, sort));
        }
        if names.is_empty() {
            return Err("a quantifier that binds nothing".into());
        }
        self.scopes.push(Scope {
            parent: Some(parent),
            names,
        });
        Ok(self.scopes.len() - 1)
    }

    fn apply(&self, head: &str, args: &[Sort], in_constructor_let: bool) -> Result<Sort, Fault> {
        if self.has_rlimit && unmetered_builtin(head, args) {
            return Err("rlimit for this arithmetic or connective form".into());
        }
        if !self.logic.arith_names
            && matches!(
                head,
                "<=" | ">="
                    | "<"
                    | ">"
                    | "div"
                    | "mod"
                    | "rem"
                    | "abs"
                    | "+"
                    | "*"
                    | "-"
                    | "/"
                    | "to_real"
                    | "to_int"
                    | "is_int"
            )
        {
            return Err(Fault::Dropped);
        }
        let all = |sort: Sort| args.iter().all(|arg| *arg == sort);
        let arithmetic = !args.is_empty() && args.iter().all(|sort| sort.is_arithmetic());
        let joined = if args.contains(&Sort::Real) {
            Sort::Real
        } else {
            Sort::Int
        };
        let same = args.windows(2).all(|pair| pair[0] == pair[1]);
        let sort = match head {
            "not" if args.len() == 1 && all(Sort::Bool) => Some(Sort::Bool),
            "and" | "or" | "xor" if !args.is_empty() && all(Sort::Bool) => Some(Sort::Bool),
            "=>" if args.len() >= 2 && all(Sort::Bool) => Some(Sort::Bool),
            "=" if args.len() >= 2 && (same || arithmetic) => Some(Sort::Bool),
            "distinct" if !args.is_empty() && same => Some(Sort::Bool),
            "ite" if args.len() == 3 && args[0] == Sort::Bool => {
                if args[1] == args[2] {
                    Some(args[1])
                } else if args[1].is_arithmetic() && args[2].is_arithmetic() {
                    Some(Sort::Real)
                } else {
                    None
                }
            }
            "<=" | ">=" | "<" | ">" if arithmetic => Some(Sort::Bool),
            "mod" | "rem" if args.len() == 2 && arithmetic => Some(Sort::Int),
            "div" if args.len() >= 2 && arithmetic => Some(Sort::Int),
            "+" | "*" if arithmetic => Some(joined),
            "-" if arithmetic => Some(joined),
            "abs" if args.len() == 1 && arithmetic => Some(joined),
            "/" if args.len() >= 2 && arithmetic => Some(Sort::Real),
            "to_real" if args.len() == 1 && arithmetic => Some(Sort::Real),
            "to_int" if args.len() == 1 && arithmetic => Some(Sort::Int),
            "is_int" if args.len() == 1 && arithmetic => Some(Sort::Bool),
            _ => match self.funcs.get(head) {
                Some((domain, range)) if !args.is_empty() && domain == args => Some(*range),
                Some((domain, range))
                    if !args.is_empty()
                        && !self.commands.macro_names.contains(head)
                        && args.len() == domain.len()
                        && args.iter().zip(domain).all(|(actual, expected)| {
                            actual == expected || actual.is_arithmetic() && expected.is_arithmetic()
                        }) =>
                {
                    Some(*range)
                }
                Some(_) if self.commands.macro_names.contains(head) => {
                    return Err("a function definition applied outside its domain".into());
                }
                // tlapm's misprinted projection: cmd_context::mk_app rejects its signature.
                Some(_) if in_constructor_let => return Err(Fault::Dropped),
                _ => None,
            },
        };
        sort.ok_or_else(|| {
            format!(
                "an ill-sorted application of {head} to {} terms",
                args.len()
            )
            .into()
        })
    }

    // check_logic checks the AST after ast_manager::coerce_to has wrapped Int operands.
    fn is_numeral(&self, id: usize, coerced_to_real: bool) -> bool {
        let literal = |id| {
            self.symbol(id)
                .is_some_and(|s| is_numeral(s) || is_decimal(s))
        };
        if coerced_to_real {
            return literal(id);
        }
        let strip = |id, op| match self.list(id) {
            Some([head, arg]) if self.symbol(*head) == Some(op) => *arg,
            _ => id,
        };
        let number = |id| literal(strip(strip(id, "-"), "to_real"));
        let id = strip(id, "-");
        match self.list(id) {
            Some([head, lhs, rhs]) if self.symbol(*head) == Some("/") => {
                [*lhs, *rhs].into_iter().all(|arg| {
                    if !self.logic.numeral_as_real
                        && self.symbol(strip(arg, "-")).is_some_and(is_numeral)
                    {
                        literal(arg)
                    } else {
                        number(arg)
                    }
                })
            }
            _ => number(id),
        }
    }

    fn check_sort(&mut self, sort: Sort) -> Result<(), Fault> {
        if sort.is_arithmetic() {
            self.arithmetic = true;
        }
        if self.check_expanded_logic || self.logic.allows(sort) {
            Ok(())
        } else {
            Err(Fault::OutsideLogic)
        }
    }

    fn check_application(
        &mut self,
        id: usize,
        head: &str,
        args: &[Sort],
        sort: Sort,
    ) -> Result<(), Fault> {
        self.check_sort(sort)?;
        if self.logic.unknown || self.check_expanded_logic {
            return Ok(());
        }
        let terms = self.list(id).map_or(&[][..], |list| &list[1..]);
        match head {
            "is_int" if args == [Sort::Int] && !self.logic.reals => {
                return Err(Fault::OutsideLogic);
            }
            "to_int" | "to_real" if !self.logic.ints || !self.logic.reals => {
                return Err(Fault::OutsideLogic);
            }
            "*" if !self.logic.nonlinear => {
                let non_numerals = terms
                    .iter()
                    .zip(args)
                    .filter(|(term, arg)| {
                        !self.is_numeral(**term, sort == Sort::Real && **arg == Sort::Int)
                    })
                    .count();
                if non_numerals > 1 {
                    return Err(Fault::OutsideLogic);
                }
            }
            "/" | "div" | "mod" | "rem"
                if !self.logic.nonlinear
                    && terms[1..].iter().zip(&args[1..]).any(|(term, arg)| {
                        head != "/" && *arg == Sort::Real
                            || !self.is_numeral(*term, head == "/" && *arg == Sort::Int)
                    }) =>
            {
                return Err(Fault::OutsideLogic);
            }
            _ => {}
        }
        Ok(())
    }

    fn get_sort(
        &mut self,
        root: usize,
        scope: usize,
        mut pattern: Option<(usize, &mut HashSet<&'a str>)>,
    ) -> Result<Sort, Fault> {
        let mut tasks = vec![Task::Term(root, scope)];
        let mut sorts: Vec<Sort> = Vec::new();
        let mut let_depth = 0;
        while let Some(task) = tasks.pop() {
            let (id, scope) = match task {
                Task::Term(id, scope) => (id, scope),
                Task::Apply(id, count) => {
                    let head = self.list(id).and_then(|list| self.symbol(list[0]));
                    let head = head.ok_or("an application of a list")?;
                    let args = sorts.split_off(sorts.len() - count);
                    let sort = self.apply(head, &args, let_depth > 0)?;
                    self.check_application(id, head, &args, sort)?;
                    sorts.push(sort);
                    continue;
                }
                Task::LetBody {
                    parent,
                    names,
                    body,
                } => {
                    let values = sorts.split_off(sorts.len() - names.len());
                    if self.has_rlimit && values.contains(&Sort::Real) {
                        return Err("rlimit for a real let binding".into());
                    }
                    self.scopes.push(Scope {
                        parent: Some(parent),
                        names: names.into_iter().zip(values).collect(),
                    });
                    tasks.push(Task::Term(body, self.scopes.len() - 1));
                    continue;
                }
                Task::EndLet => {
                    let_depth -= 1;
                    continue;
                }
                Task::UnsupportedAttribute => return Err("an unsupported term annotation".into()),
                Task::Discard => {
                    sorts.pop();
                    continue;
                }
                Task::BoolBody => {
                    if sorts.pop() != Some(Sort::Bool) {
                        return Err(
                            "a Boolean annotation or quantifier over a non-Boolean term".into()
                        );
                    }
                    sorts.push(Sort::Bool);
                    continue;
                }
            };
            let Some(list) = self.list(id).map(<[usize]>::to_vec) else {
                let text = match self.nodes[id] {
                    Node::Atom(Token::Symbol(text)) => text,
                    Node::Atom(Token::Quoted(text))
                        if is_name(text) && self.named.contains_key(text) =>
                    {
                        text
                    }
                    _ => return Err("a quoted symbol in a term".into()),
                };
                let sort = if let Some((found, sort)) = self.find_bound(scope, text) {
                    match &mut pattern {
                        Some((own, names)) if *own == found => {
                            names.insert(text);
                        }
                        Some(_) => {
                            return Err(format!("the outer bound name {text} in a pattern").into());
                        }
                        None => {}
                    }
                    sort
                } else if is_numeral(text) {
                    if self.logic.numeral_as_real {
                        Sort::Real
                    } else {
                        Sort::Int
                    }
                } else if is_decimal(text) {
                    Sort::Real
                } else if let Some(func) = self.funcs.get(text).filter(|func| func.0.is_empty()) {
                    if let Some(Some((quantified, arithmetic))) = self.named.get(text) {
                        if pattern.is_some() {
                            return Err("an assertion name in a pattern".into());
                        }
                        self.quantified |= quantified;
                        self.arithmetic |= arithmetic;
                    }
                    func.1
                } else if pattern.is_none() && matches!(text, "true" | "false") {
                    Sort::Bool
                } else if self.dropped.contains(text)
                    || let_depth > 0
                        && (text == "smt__" || text.strip_prefix("smt___").is_some_and(is_numeral))
                {
                    return Err(Fault::Dropped);
                } else {
                    return Err(format!("the term {text}").into());
                };
                self.check_sort(sort)?;
                sorts.push(sort);
                continue;
            };
            let Some((head, args)) = list.split_first() else {
                return Err("an empty list".into());
            };
            let head = self.symbol(*head).ok_or("an application of a list")?;
            if self.find_bound(scope, head).is_some() {
                return Err(format!("the bound name {head} applied").into());
            }
            match head {
                "let" if pattern.is_none() => {
                    let [bindings, body] = args else {
                        return Err("a malformed let".into());
                    };
                    let bindings = self.list(*bindings).ok_or("malformed let bindings")?;
                    if bindings.is_empty() {
                        return Err("a let without bindings".into());
                    }
                    let mut names = Vec::with_capacity(bindings.len());
                    let mut values = Vec::with_capacity(bindings.len());
                    for &binding in bindings {
                        let Some([name, value]) = self.list(binding) else {
                            return Err("a malformed let binding".into());
                        };
                        let name = self
                            .symbol(*name)
                            .filter(|name| is_name(name))
                            .ok_or("a let binding outside the encoder's names")?;
                        if names.contains(&name) {
                            return Err(format!("{name} bound twice").into());
                        }
                        names.push(name);
                        values.push(Task::Term(*value, scope));
                    }
                    let_depth += 1;
                    tasks.push(Task::EndLet);
                    tasks.push(Task::LetBody {
                        parent: scope,
                        names,
                        body: *body,
                    });
                    tasks.extend(values.into_iter().rev());
                }
                "!" if pattern.is_none() => {
                    let [term, attrs @ ..] = args else {
                        return Err("a malformed label".into());
                    };
                    if !attrs.is_empty() && attrs.chunks(2).all(|pair| self.is_label(pair)) {
                        tasks.push(Task::BoolBody);
                    } else {
                        tasks.push(Task::UnsupportedAttribute);
                    }
                    tasks.push(Task::Term(*term, scope));
                }
                "forall" | "exists" if pattern.is_none() => {
                    let [declarations, body] = args else {
                        return Err(format!("a malformed {head}").into());
                    };
                    self.quantified = true;
                    if !self.logic.unknown && !self.check_expanded_logic && !self.logic.quantifiers
                    {
                        return Err(Fault::OutsideLogic);
                    }
                    let inner = self.bind(*declarations, scope)?;
                    let term = self.check_patterns(*body, inner, &mut tasks)?;
                    tasks.push(Task::BoolBody);
                    tasks.push(Task::Term(term, inner));
                }
                _ if pattern.is_some() && !self.funcs.contains_key(head) => {
                    if self.dropped.contains(head) {
                        return Err(Fault::Dropped);
                    }
                    return Err(format!("{head} in a pattern").into());
                }
                _ if self.dropped.contains(head) => return Err(Fault::Dropped),
                _ => {
                    tasks.push(Task::Apply(id, args.len()));
                    tasks.extend(args.iter().rev().map(|arg| Task::Term(*arg, scope)));
                }
            }
        }
        sorts.pop().ok_or_else(|| "an empty term".into())
    }

    fn is_label(&self, pair: &[usize]) -> bool {
        matches!(pair, [key, value] if self.labels != super::smtlib_parser::Labels::Unsupported
            && matches!(self.symbol(*key), Some(":lblpos" | ":lblneg"))
            && (self.symbol(*value).is_some_and(is_name) || matches!(self.nodes[*value], Node::Atom(Token::Quoted(_)))))
    }

    fn check_patterns(
        &mut self,
        body: usize,
        scope: usize,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<usize, Fault> {
        let Some(list) = self.list(body).map(<[usize]>::to_vec) else {
            return Ok(body);
        };
        if list.first().and_then(|head| self.symbol(*head)) != Some("!") {
            return Ok(body);
        }
        let [_, term, attributes @ ..] = list.as_slice() else {
            return Err("an empty annotation".into());
        };
        if attributes.is_empty() || attributes.len() % 2 != 0 {
            return Err("a malformed annotation".into());
        }
        let mut has_pattern = false;
        let mut has_no_pattern = false;
        for pair in attributes.chunks(2) {
            if self.is_label(pair) {
                continue;
            }
            match self.symbol(pair[0]) {
                Some(":no-pattern") => {
                    has_no_pattern = true;
                    tasks.push(Task::Discard);
                    tasks.push(Task::Term(pair[1], scope));
                    continue;
                }
                Some(":weight")
                    if self
                        .symbol(pair[1])
                        .is_some_and(|s| is_numeral(s) && s.parse::<u32>().is_ok()) =>
                {
                    continue;
                }
                Some(":qid" | ":skolemid")
                    if matches!(self.nodes[pair[1]], Node::Atom(Token::Quoted(_)))
                        || self.symbol(pair[1]).is_some_and(is_name) =>
                {
                    continue;
                }
                _ => {}
            }
            if self.symbol(pair[0]) != Some(":pattern") {
                return Err("an attribute other than :pattern in a quantifier".into());
            }
            let items = self
                .list(pair[1])
                .map(<[usize]>::to_vec)
                .unwrap_or_default();
            let is_constant = |checker: &Self, item: usize| {
                checker.symbol(item).is_some_and(|name| {
                    checker.find_bound(scope, name).is_none()
                        && !checker.named.contains_key(name)
                        && checker
                            .funcs
                            .get(name)
                            .is_some_and(|func| func.0.is_empty())
                })
            };
            if let [item] = items.as_slice()
                && is_constant(self, *item)
            {
                continue;
            }
            if items.is_empty() || items.iter().any(|item| self.list(*item).is_none()) {
                return Err("a pattern of something other than applications".into());
            }
            has_pattern = true;
            let mut names = HashSet::new();
            for item in items {
                self.get_sort(item, scope, Some((scope, &mut names)))?;
            }
            if names.len() != self.scopes[scope].names.len() {
                return Err("a pattern without every name its quantifier binds".into());
            }
        }
        if has_pattern && has_no_pattern {
            return Err("simultaneous patterns and no-patterns".into());
        }
        Ok(*term)
    }

    fn check_name(&mut self, term: usize) -> Result<(usize, Option<&'a str>), String> {
        let Some(list) = self.list(term).map(<[usize]>::to_vec) else {
            return Ok((term, None));
        };
        if list.first().and_then(|head| self.symbol(*head)) != Some("!") {
            return Ok((term, None));
        }
        let [_, inner, attrs @ ..] = list.as_slice() else {
            return Err("a missing annotated term".into());
        };
        if attrs.chunks(2).all(|pair| {
            matches!(
                pair.first().and_then(|&key| self.symbol(key)),
                Some(":lblpos" | ":lblneg")
            )
        }) {
            return Ok((term, None));
        }
        let mut names = attrs.chunks(2).filter(|pair| !self.is_label(pair));
        let pair = names.next().ok_or("a missing assertion name")?;
        let [keyword, name] = pair else {
            return Err("a missing assertion name".into());
        };
        if names.next().is_some() {
            return Err("multiple assertion names or unsupported attributes".into());
        }
        let name = match self.nodes[*name] {
            Node::Atom(Token::Quoted(name)) => name,
            Node::Atom(Token::Symbol(name)) if is_name(name) => name,
            _ => return Err("an invalid assertion name".into()),
        };
        if self.symbol(*keyword) != Some(":named") {
            return Err("an annotation other than one :named name".into());
        }
        let referenced = self.symbols.get(name).copied().unwrap_or(0) > 1;
        if referenced && !is_name(name)
            || self.funcs.contains_key(name)
            || self.commands.macro_names.contains(name)
            || self.dropped.contains(name)
            || self.named.insert(name, None).is_some()
        {
            return Err(format!(
                "the :named name {name}, which names something else"
            ));
        }
        Ok((*inner, referenced.then_some(name)))
    }

    fn declares(&self, domain: &[Sort], range: Sort) -> bool {
        (self.logic.unknown || domain.is_empty() || self.logic.uf)
            && domain
                .iter()
                .chain([&range])
                .all(|sort| self.logic.has_sort_name(*sort) && self.logic.allows(*sort))
    }

    fn check_assertion(&mut self, term: usize) -> Result<bool, String> {
        self.quantified = false;
        self.arithmetic = false;
        let (term, name) = self.check_name(term)?;
        self.referenced_assertion = name.is_some();
        match self.get_sort(term, 0, None) {
            Ok(Sort::Bool) => {
                if let Some(name) = name {
                    self.named
                        .insert(name, Some((self.quantified, self.arithmetic)));
                    self.commands.function(name, false);
                    self.funcs.insert(name, (Vec::new(), Sort::Bool));
                }
                Ok(true)
            }
            Err(Fault::Dropped | Fault::OutsideLogic) if name.is_some() => {
                Err("a reference to the name of a rejected assertion".into())
            }
            Ok(_) => Err("an assertion that is not Bool".into()),
            Err(Fault::Dropped | Fault::OutsideLogic) => Ok(false),
            Err(Fault::Unread(message)) => Err(message),
        }
    }
}

// mk_tactic_for_logic in Z3 4.8.9's smt_strategic_solver.cpp. A refused set-logic also leaves
// the strategic solver with the default tactic.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Tactic {
    Default,
    Ufnia,
    Auflia,
    Quantified,
    Qflra,
    Qffd,
    Horn,
    Specialist,
}

impl Tactic {
    pub(super) fn of(logic: &str) -> Self {
        match logic {
            "UFNIA" => Self::Ufnia,
            "AUFLIA" => Self::Auflia,
            "AUFLIRA" | "AUFNIRA" | "UFLRA" => Self::Quantified,
            "QF_LRA" => Self::Qflra,
            "QF_FD" => Self::Qffd,
            "HORN" => Self::Horn,
            "QF_UF" | "QF_BV" | "QF_IDL" | "QF_LIA" | "QF_NIA" | "QF_NRA" | "QF_AUFLIA"
            | "QF_AUFBV" | "QF_ABV" | "QF_UFBV" | "LRA" | "NRA" | "LIA" | "UFBV" | "BV"
            | "QF_FP" | "QF_FPBV" | "QF_BVFP" | "SMTFD" => Self::Specialist,
            _ => Self::Default,
        }
    }
}

/// A script in the subset, as Z3 reads it.
pub struct Script<'a> {
    /// The logic Z3 reported as unsupported and ignored, if any.
    pub ignored_logic: Option<&'a str>,
    /// The rlimit the script sets, if one.
    pub rlimit: Option<u64>,
    /// The script without the commands Z3 drops: the text itself where it drops none.
    pub text: Cow<'a, str>,
    /// The bytes of each dropped command.
    pub dropped: Vec<Range<usize>>,
    pub(super) quantified_uf_search: bool,
}

/// The script as Z3 reads it, or the first thing outside the subset.
pub fn check_script(text: &str) -> Result<Script<'_>, String> {
    check_commands(text, false)
}

pub(super) fn check_first_query(text: &str) -> Result<Script<'_>, String> {
    check_commands(text, true)
}

fn check_commands(text: &str, first_query: bool) -> Result<Script<'_>, String> {
    let lexemes = tokenize(text)?;
    let mut symbols = HashMap::new();
    for lexeme in &lexemes {
        if let Token::Symbol(name) | Token::Quoted(name) = lexeme.token {
            *symbols.entry(name).or_default() += 1;
        }
    }
    let (nodes, commands) = read(&lexemes)?;
    let mut checker = Checker {
        commands: CommandScopes::default(),
        nodes,
        logic: Logic::of(""),
        labels: super::smtlib_parser::Labels::Unsupported,
        sorts: HashMap::from([
            ("Int", SortDecl::Fixed(Sort::Int)),
            ("Real", SortDecl::Fixed(Sort::Real)),
            ("Bool", SortDecl::Fixed(Sort::Bool)),
        ]),
        sort_instances: HashMap::new(),
        funcs: HashMap::new(),
        dropped: HashSet::new(),
        symbols,
        named: HashMap::new(),
        scopes: vec![Scope {
            parent: None,
            names: Vec::new(),
        }],
        quantified: false,
        arithmetic: false,
        check_expanded_logic: false,
        has_rlimit: false,
        referenced_assertion: false,
    };
    let mut rlimit = None;
    let mut logic = "";
    let mut ignored_logic = None;
    let mut dropped = Vec::new();
    let mut referenced_assertions = HashSet::new();
    let mut assertions = Assertions::default();
    let mut stage = 0;
    for (index, (command, span)) in commands.iter().enumerate() {
        let list = checker
            .list(*command)
            .ok_or("a command that is not a list")?
            .to_vec();
        let name = list
            .first()
            .and_then(|head| checker.symbol(*head))
            .unwrap_or("");
        let args = &list[1.min(list.len())..];
        let arg = |position: usize| args.get(position).and_then(|id| checker.symbol(*id));
        if stage < 2 && !matches!(name, "set-option" | "set-info" | "set-logic") {
            stage = 2;
        }
        stage = match (name, args.len()) {
            ("set-info", 2)
                if stage < 3
                    && matches!(
                        arg(0),
                        Some(
                            ":source"
                                | ":category"
                                | ":status"
                                | ":smt-lib-version"
                                | ":license"
                                | ":notes"
                        )
                    ) =>
            {
                stage
            }
            ("set-option", 2)
                if stage < 3
                    && matches!(arg(0), Some(":produce-models" | ":print-success"))
                    && matches!(arg(1), Some("true" | "false")) =>
            {
                stage
            }
            ("set-option", 2) if stage == 0 && arg(0) == Some(":rlimit") => {
                // Z3 reads the option as an unsigned int; 0 sets no limit.
                let steps = arg(1)
                    .filter(|steps| is_numeral(steps))
                    .and_then(|steps| steps.parse::<u32>().ok())
                    .ok_or("an rlimit Z3 doesn't read")?;
                rlimit = (steps > 0).then_some(u64::from(steps));
                checker.has_rlimit = rlimit.is_some();
                1
            }
            ("set-logic", 1) if stage <= 1 => {
                let requested = arg(0).ok_or("a logic that is no symbol")?;
                if LOGICS_WITH_ARITH.contains(&requested)
                    || LOGICS_WITHOUT_ARITH.contains(&requested)
                {
                    logic = requested;
                } else {
                    ignored_logic = Some(requested);
                }
                checker.logic = Logic::of(logic);
                checker.labels = super::smtlib_parser::Labels::for_logic(logic);
                checker.check_expanded_logic = !checker.logic.unknown
                    && (checker.logic.diff
                        || checker.symbols.contains_key("let")
                        || checker.symbols.contains_key("define-fun"));
                2
            }
            ("declare-sort", 2) | ("define-sort", 3) if stage == 2 => {
                let symbol = arg(0)
                    .filter(|name| is_name(name) && !is_builtin_sort_name(name))
                    .ok_or("an invalid sort name")?;
                let sort = if name == "declare-sort" {
                    let arity = arg(1)
                        .filter(|n| is_numeral(n))
                        .and_then(|n| n.parse::<u32>().ok())
                        .ok_or("invalid sort constructor arity")?
                        as usize;
                    if arity == 0 {
                        SortDecl::Fixed(Sort::Uninterpreted(*command))
                    } else {
                        SortDecl::Constructor {
                            id: *command,
                            arity,
                        }
                    }
                } else {
                    checker.alias(*command, args[1], args[2])?
                };
                checker.commands.sort(symbol);
                if checker.sorts.insert(symbol, sort).is_some() {
                    return Err(format!("{symbol} declared twice"));
                }
                2
            }
            ("declare-fun", 3) | ("declare-const", 2) if stage == 2 => {
                let symbol = arg(0).filter(|symbol| is_name(symbol));
                let symbol = symbol.ok_or("a declared name outside the encoder's")?;
                let domain = if name == "declare-const" {
                    Some(Vec::new())
                } else {
                    checker
                        .list(args[1])
                        .ok_or("a malformed declaration")?
                        .to_vec()
                        .into_iter()
                        .map(|sort| checker.sort(sort))
                        .collect()
                };
                let (Some(domain), Some(range)) = (domain, checker.sort(*args.last().unwrap()))
                else {
                    return Err(format!("a sort of {symbol}"));
                };
                if checker.funcs.contains_key(symbol)
                    || checker.named.contains_key(symbol)
                    || checker.commands.macro_names.contains(symbol)
                {
                    return Err(format!("{symbol} declared twice"));
                }
                checker
                    .commands
                    .function(symbol, checker.dropped.contains(symbol));
                if checker.declares(&domain, range) {
                    checker.dropped.remove(symbol);
                    checker.funcs.insert(symbol, (domain, range));
                } else {
                    checker.dropped.insert(symbol);
                    dropped.push(span.clone());
                }
                2
            }
            ("assert", 1) if stage == 2 => {
                if checker.check_assertion(args[0])? {
                    if checker.referenced_assertion {
                        referenced_assertions.insert(span.start);
                    }
                    assertions.kept += 1;
                    assertions.quantified |= checker.quantified;
                    assertions.arithmetic |= checker.arithmetic || checker.commands.has_definitions;
                } else {
                    dropped.push(span.clone());
                }
                2
            }
            ("define-fun", 4) if stage == 2 && rlimit.is_none() => {
                checker.define_function(
                    args,
                    Tactic::of(logic) != Tactic::Specialist
                        || !checker.logic.unknown && !checker.logic.quantifiers,
                )?;
                2
            }
            ("push", 1) if stage == 2 && rlimit.is_none() => {
                checker.push(arg(0), assertions)?;
                2
            }
            ("pop", 1) if stage == 2 && rlimit.is_none() => {
                checker.pop(arg(0), &mut assertions)?;
                2
            }
            ("reset-assertions", 0) if stage == 2 && rlimit.is_none() => {
                checker.reset_assertions(&mut assertions);
                2
            }
            ("check-sat-assuming", 1) if stage == 2 && rlimit.is_none() => {
                checker.check_assumptions(args[0], &mut assertions)?;
                3
            }
            ("check-sat", 0) if stage == 2 => 3,
            (
                "get-model"
                | "get-unsat-core"
                | "get-proof"
                | "get-assignment"
                | "get-unsat-assumptions",
                0,
            ) if stage == 3 => 3,
            ("get-value", 1)
                if stage == 3 && checker.list(args[0]).is_some_and(|terms| !terms.is_empty()) =>
            {
                3
            }
            ("get-info" | "get-option", 1)
                if stage == 3 && arg(0).is_some_and(|key| key.starts_with(':')) =>
            {
                3
            }
            ("exit", 0) if stage == 3 && index + 1 == commands.len() => 4,
            _ => return Err(format!("the command {name}")),
        };
        if first_query && stage == 3 {
            break;
        }
    }
    if stage < 3 {
        return Err("a script without check-sat".into());
    }
    if logic != "UFNIA" {
        if rlimit.is_some() {
            return Err("an rlimit under a logic Z3 runs through another tactic".into());
        }
        if Tactic::of(logic) == Tactic::Specialist
            && (checker.logic.unknown || checker.logic.quantifiers)
            && assertions.kept > 0
            && assertions.quantified
            && assertions.arithmetic
        {
            return Err("a logic Z3 runs through another tactic".into());
        }
    }
    if first_query && checker.logic.unknown {
        dropped.clear();
    }
    let mut filtered = without_commands(text, &dropped);
    if checker.check_expanded_logic {
        let rejected = raw_logic::rejected_assertions(&filtered)?;
        if !rejected.is_empty() {
            let mut omitted = dropped.iter().peekable();
            let kept: Vec<_> = commands
                .iter()
                .map(|(_, span)| span)
                .filter(|span| omitted.next_if(|next| next.start == span.start).is_none())
                .collect();
            for command in rejected {
                let span = kept[command];
                if referenced_assertions.contains(&span.start) {
                    return Err("a reference to the name of a rejected assertion".into());
                }
                dropped.push(span.clone());
            }
            dropped.sort_by_key(|span| span.start);
            filtered = without_commands(text, &dropped);
        }
    }
    if rlimit.is_some() && !dropped.is_empty() {
        return Err("rlimit for a script with rejected commands".into());
    }
    Ok(Script {
        ignored_logic,
        rlimit,
        text: filtered,
        dropped,
        quantified_uf_search: matches!(Tactic::of(logic), Tactic::Auflia | Tactic::Quantified)
            && assertions.quantified
            && !assertions.arithmetic,
    })
}

fn without_commands<'a>(text: &'a str, dropped: &[Range<usize>]) -> Cow<'a, str> {
    if dropped.is_empty() {
        return Cow::Borrowed(text);
    }
    let mut kept_text = String::with_capacity(text.len());
    let mut position = 0;
    for span in dropped {
        kept_text.push_str(&text[position..span.start]);
        position = span.end;
    }
    kept_text.push_str(&text[position..]);
    Cow::Owned(kept_text)
}
