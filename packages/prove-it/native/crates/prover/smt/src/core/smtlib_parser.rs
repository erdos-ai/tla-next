//! Ported from Z3 (src/parsers/smt2/smt2parser.cpp), MIT license.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use prove_num::{Int, Rational};

use crate::core::ast::{
    AstManager, Decl, Expr, FAMILY_ARITH, FAMILY_BASIC, KIND_QUANTIFIER, KIND_VAR, OP_ABS, OP_ADD,
    OP_AND, OP_DISTINCT, OP_DIV, OP_EQ, OP_FALSE, OP_GE, OP_GT, OP_IDIV, OP_IMPLIES, OP_IS_INT,
    OP_ITE, OP_LE, OP_LT, OP_MOD, OP_MUL, OP_NOT, OP_OR, OP_REM, OP_SUB, OP_TO_INT, OP_TO_REAL,
    OP_TRUE, OP_UMINUS, OP_UNINTERPRETED, OP_XOR, QuantifierData, SORT_BOOL, SORT_INT, SORT_REAL,
    SmtSymbol, Sort, is_arith_sort,
};
use crate::core::var_subst::{FreeVarChange, map_free_vars, replace_free_vars};
use crate::util::error::SmtError;

mod sorts;

use super::smtlib_sorts::SortDecl;

type SExprId = usize;

#[derive(Clone)]
enum Function {
    Decl(Decl),
    Definition {
        domain: Vec<Sort>,
        range: Sort,
        body: Option<Expr>,
        declaration: OnceCell<Decl>,
    },
}

impl Function {
    fn definition(domain: Vec<Sort>, range: Sort, body: Expr) -> Self {
        Self::Definition {
            domain,
            range,
            body: Some(body),
            declaration: OnceCell::new(),
        }
    }

    fn declaration(&self, m: &mut AstManager, name: &str) -> Decl {
        match self {
            Self::Decl(decl) => *decl,
            Self::Definition {
                domain,
                range,
                declaration,
                ..
            } => *declaration.get_or_init(|| {
                m.mk_func_decl(SmtSymbol::Name(name.into()), domain, *range, false)
            }),
        }
    }

    fn signature<'a>(&'a self, m: &'a AstManager) -> (&'a [Sort], Sort) {
        match self {
            Function::Decl(d) => {
                let decl = &m.func_decls[*d as usize];
                (&decl.domain, decl.range)
            }
            Function::Definition { domain, range, .. } => (domain, *range),
        }
    }
}

#[derive(Default)]
struct CommandScope<'a> {
    level: usize,
    sorts: HashMap<&'a str, SortDecl<'a, Sort>>,
    funcs: HashMap<&'a str, Vec<Function>>,
    macro_names: Vec<&'a str>,
}

enum SExpr<'a> {
    Symbol(&'a str),
    List(Vec<SExprId>),
}

#[derive(Clone, Copy)]
enum Binding {
    Var { depth: i32, sort: Sort },
    Let { depth: i32, expr: Expr },
}

pub struct SmtProblem {
    pub(super) unmetered_annotations: bool,
    pub(super) has_rlimit: bool,
    pub assertions: Vec<Expr>,
    pub(super) rejected_assertions: Vec<usize>,
    pub(super) fd_scope_boundary: bool,
    pub(super) tactic: super::script_subset::Tactic,
    // Z3 prints no answer for a script without check-sat.
    pub has_check_sat: bool,
}

const BUILTIN_OPS: [(&str, i32); 16] = [
    ("and", OP_AND),
    ("or", OP_OR),
    ("not", OP_NOT),
    ("=>", OP_IMPLIES),
    ("xor", OP_XOR),
    ("ite", OP_ITE),
    ("distinct", OP_DISTINCT),
    ("+", OP_ADD),
    ("*", OP_MUL),
    ("/", OP_DIV),
    ("div", OP_IDIV),
    ("mod", OP_MOD),
    ("abs", OP_ABS),
    ("to_real", OP_TO_REAL),
    ("to_int", OP_TO_INT),
    ("is_int", OP_IS_INT),
];

// arith_decl_plugin's use_coercion: the operators that are Real when any argument is Real.
const COERCING_OPS: [i32; 8] = [
    OP_ADD, OP_SUB, OP_UMINUS, OP_MUL, OP_LE, OP_GE, OP_LT, OP_GT,
];

const CHAINABLE_OPS: [(&str, i32); 5] = [
    ("=", OP_EQ),
    ("<=", OP_LE),
    (">=", OP_GE),
    ("<", OP_LT),
    (">", OP_GT),
];

fn get_op(ops: &[(&str, i32)], name: &str) -> Option<i32> {
    ops.iter()
        .find(|entry| entry.0 == name)
        .map(|entry| entry.1)
}

fn find_byte(bytes: &[u8], byte: u8, from: usize) -> Option<usize> {
    bytes
        .get(from..)
        .and_then(|rest| rest.iter().position(|current| *current == byte))
        .map(|offset| from + offset)
}

fn tokenize(text: &str) -> Result<Vec<&str>, SmtError> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut position = 0;
    while position < bytes.len() {
        let char = bytes[position];
        if char == b';' {
            position = find_byte(bytes, b'\n', position).map_or(bytes.len(), |end| end + 1);
        } else if char == b'(' || char == b')' {
            tokens.push(&text[position..position + 1]);
            position += 1;
        } else if char == b' ' || char == b'\n' || char == b'\t' || char == b'\r' {
            position += 1;
        } else if char == b'|' {
            let end = find_byte(bytes, b'|', position + 1)
                .ok_or_else(|| SmtError::Parse("unterminated quoted symbol".into()))?;
            tokens.push(&text[position..=end]);
            position = end + 1;
        } else if char == b'"' {
            let mut end = position + 1;
            while end < bytes.len() && (bytes[end] != b'"' || bytes.get(end + 1) == Some(&b'"')) {
                end += if bytes[end] == b'"' { 2 } else { 1 };
            }
            if end == bytes.len() {
                return Err(SmtError::Parse("unterminated string".into()));
            }
            tokens.push(&text[position..=end]);
            position = end + 1;
        } else {
            let mut end = position;
            while end < bytes.len() && !b" \n\t\r();|\"".contains(&bytes[end]) {
                end += 1;
            }
            tokens.push(&text[position..end]);
            position = end;
        }
    }
    Ok(tokens)
}

fn read_sexprs<'a>(tokens: &[&'a str]) -> Result<(Vec<SExpr<'a>>, Vec<SExprId>), SmtError> {
    let mut nodes = Vec::new();
    let mut stack: Vec<Vec<SExprId>> = vec![Vec::new()];
    for token in tokens {
        if *token == "(" {
            stack.push(Vec::new());
        } else if *token == ")" {
            let list = stack.pop();
            let (Some(list), Some(top)) = (list, stack.last_mut()) else {
                return Err(SmtError::Parse("unbalanced parentheses".into()));
            };
            top.push(nodes.len());
            nodes.push(SExpr::List(list));
        } else if let Some(top) = stack.last_mut() {
            top.push(nodes.len());
            nodes.push(SExpr::Symbol(token));
        }
    }
    match stack.pop() {
        Some(commands) if stack.is_empty() => Ok((nodes, commands)),
        _ => Err(SmtError::Parse("unbalanced parentheses".into())),
    }
}

fn is_digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit())
}

fn parse_int(digits: &str) -> Result<Int, SmtError> {
    digits
        .parse()
        .map_err(|_| SmtError::Invariant(format!("{digits} is not a numeral")))
}

// basic_decl_plugin::join: Int and Real join to Real. Other sorts join only with themselves.
fn get_join(m: &AstManager, args: &[Expr]) -> Option<Sort> {
    let arg_sorts: Vec<Sort> = args.iter().map(|arg| m.sorts[*arg as usize]).collect();
    if !arg_sorts.iter().all(|sort| is_arith_sort(*sort)) {
        return arg_sorts.first().copied();
    }
    Some(if arg_sorts.contains(&SORT_REAL) {
        SORT_REAL
    } else {
        SORT_INT
    })
}

fn get_domain_sort(m: &AstManager, op: i32, args: &[Expr]) -> Option<Sort> {
    if op == OP_ITE {
        return get_join(m, args.get(1..).unwrap_or_default());
    }
    if op == OP_EQ || op == OP_DISTINCT {
        return get_join(m, args);
    }
    if COERCING_OPS.contains(&op) {
        return Some(if get_join(m, args) == Some(SORT_REAL) {
            SORT_REAL
        } else {
            SORT_INT
        });
    }
    if op == OP_ABS {
        return args.first().map(|arg| m.sorts[*arg as usize]);
    }
    if matches!(op, OP_IDIV | OP_MOD | OP_REM | OP_TO_REAL) {
        return Some(SORT_INT);
    }
    if op == OP_DIV || op == OP_IS_INT || op == OP_TO_INT {
        return Some(SORT_REAL);
    }
    Some(SORT_BOOL)
}

fn get_range(op: i32, domain_sort: Sort) -> Sort {
    if op == OP_TO_REAL || op == OP_DIV {
        SORT_REAL
    } else if matches!(op, OP_TO_INT | OP_IDIV | OP_MOD | OP_REM) {
        SORT_INT
    } else if op == OP_ITE
        || op == OP_ABS
        || op == OP_ADD
        || op == OP_SUB
        || op == OP_UMINUS
        || op == OP_MUL
    {
        domain_sort
    } else {
        SORT_BOOL
    }
}

// ast_manager::coerce_to: an Int argument of a Real position becomes to_real, and a Real argument
// of an Int position to_int.
fn coerce(m: &mut AstManager, arg: Expr, sort: Sort) -> Result<Expr, SmtError> {
    let arg_sort = m.sorts[arg as usize];
    if arg_sort == sort || !is_arith_sort(arg_sort) || !is_arith_sort(sort) {
        return Ok(arg);
    }
    if sort == SORT_REAL {
        m.mk_app(OP_TO_REAL, &[arg], SORT_REAL)
    } else {
        m.mk_app(OP_TO_INT, &[arg], SORT_INT)
    }
}

// Coerces the arguments of an application to the sorts of its declaration, as Z3 does with its
// default int_real_coercions, then checks their sorts and number, so the solver only sees
// well-sorted terms, and that quantifiers occur only under Boolean connectives.
fn mk_app(
    m: &mut AstManager,
    decl: Decl,
    input_args: &[Expr],
    domain_sort: Option<Sort>,
) -> Result<Expr, SmtError> {
    let func_decl = &m.func_decls[decl as usize];
    let op = func_decl.op;
    let is_uninterpreted = op == OP_UNINTERPRETED;
    let domain = func_decl.domain.clone();
    let range = func_decl.range;
    let is_builtin_arith = func_decl.family == FAMILY_ARITH;
    let builtin_sort = if is_uninterpreted {
        Some(-1)
    } else {
        domain_sort.or_else(|| get_domain_sort(m, op, input_args))
    };
    let get_expected = |index: usize| {
        if is_uninterpreted {
            domain.get(index).copied()
        } else if op == OP_ITE && index == 0 {
            Some(SORT_BOOL)
        } else {
            builtin_sort
        }
    };
    let mut args = Vec::with_capacity(input_args.len());
    for (index, arg) in input_args.iter().enumerate() {
        args.push(match get_expected(index) {
            None => *arg,
            Some(expected) => coerce(m, *arg, expected)?,
        });
    }
    let is_arity = |min: usize, max: usize| args.len() >= min && args.len() <= max;
    let is_arity_ok = if is_uninterpreted {
        args.len() == domain.len()
    } else if op == OP_AND || op == OP_OR {
        !args.is_empty()
    } else if op == OP_ITE {
        is_arity(3, 3)
    } else if op == OP_EQ || op == OP_DISTINCT {
        is_arity(2, usize::MAX)
    } else if op == OP_NOT
        || op == OP_UMINUS
        || op == OP_ABS
        || op == OP_TO_REAL
        || op == OP_TO_INT
        || op == OP_IS_INT
    {
        is_arity(1, 1)
    } else if op == OP_IMPLIES
        || op == OP_XOR
        || op == OP_IDIV
        || op == OP_MOD
        || op == OP_REM
        || op == OP_DIV
        || op == OP_LE
        || op == OP_GE
        || op == OP_LT
        || op == OP_GT
    {
        is_arity(2, 2)
    } else {
        is_arity(1, usize::MAX)
    };
    let is_well_sorted = is_arity_ok
        && (!is_builtin_arith || builtin_sort.is_some_and(is_arith_sort))
        && args
            .iter()
            .enumerate()
            .all(|(index, arg)| Some(m.sorts[*arg as usize]) == get_expected(index));
    if !is_well_sorted {
        return Err(SmtError::Parse(format!(
            "ill-sorted application of {}",
            m.func_decls[decl as usize].name
        )));
    }
    let sort = if is_uninterpreted {
        range
    } else {
        get_range(op, builtin_sort.unwrap_or(-1))
    };
    m.mk_app(decl, &args, sort)
}

fn mk_chain(m: &mut AstManager, op: i32, args: &[Expr]) -> Result<Expr, SmtError> {
    if args.len() == 1 && op != OP_EQ {
        return Ok(m.true_expr);
    }
    if args.len() < 2 {
        return Err(SmtError::Parse(format!(
            "ill-sorted application of {}",
            m.func_decls[op as usize].name
        )));
    }
    let domain_sort = get_domain_sort(m, op, args);
    let mut pairs = Vec::new();
    let mut index = 0;
    while index + 1 < args.len() {
        pairs.push(mk_app(m, op, &[args[index], args[index + 1]], domain_sort)?);
        index += 1;
    }
    if pairs.len() == 1 {
        Ok(pairs[0])
    } else {
        mk_app(m, OP_AND, &pairs, None)
    }
}

fn expect_bool(m: &AstManager, expr: Expr) -> Result<Expr, SmtError> {
    if m.sorts[expr as usize] != SORT_BOOL {
        return Err(SmtError::Parse("expected a formula".into()));
    }
    Ok(expr)
}

fn is_valid_pattern(m: &AstManager, pattern: Expr, num_decls: usize) -> Result<bool, SmtError> {
    let mut visited = HashSet::new();
    let mut found = HashSet::new();
    let mut todo: Vec<Expr> = m.get_args(pattern).into_iter().rev().collect();
    while let Some(expr) = todo.pop() {
        if !visited.insert(expr) {
            continue;
        }
        if visited.len().is_multiple_of(256) {
            m.limit.check_time()?;
        }
        let kind = m.kinds[expr as usize];
        if kind == KIND_QUANTIFIER {
            return Ok(false);
        }
        if kind == KIND_VAR {
            let index = m.values[expr as usize];
            if (index as i64) < num_decls as i64 {
                found.insert(index);
            }
            continue;
        }
        let func_decl = &m.func_decls[m.decls[expr as usize] as usize];
        if func_decl.family == FAMILY_BASIC
            && func_decl.op != OP_EQ
            && func_decl.op != OP_TRUE
            && func_decl.op != OP_FALSE
        {
            return Ok(false);
        }
        todo.extend(m.get_arg_slice(expr).iter().rev());
    }
    Ok(found.len() == num_decls)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Labels {
    Horn,
    Application,
    Nnf,
    Unsupported,
}

impl Labels {
    pub(super) fn for_logic(logic: &str) -> Self {
        match logic {
            "HORN" => Self::Horn,
            "QF_LRA" | "QF_FD" => Self::Application,
            _ => Self::Unsupported,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParserMode {
    Default,
    ValidateLogic,
    Tlapm,
}

struct SmtlibParser<'a> {
    nodes: &'a [SExpr<'a>],
    commands: Vec<CommandScope<'a>>,
    sort_instances: HashMap<(SExprId, Vec<Sort>), Sort>,
    scopes: Vec<Vec<&'a str>>,
    bindings: HashMap<&'a str, Vec<Binding>>,
    depth: i32,
    numeral_as_real: bool,
    ints_enabled: bool,
    arith_enabled: bool,
    unmetered_annotations: bool,
    labels: Labels,
    label_decls: HashMap<(&'a str, &'a str), Decl>,
    has_rlimit: bool,
    retired_macros: HashMap<&'a str, Vec<Function>>,
}

impl<'a> SmtlibParser<'a> {
    fn get_list(&self, sexpr: Option<SExprId>) -> Option<&'a [SExprId]> {
        let nodes = self.nodes;
        match sexpr.map(|id| &nodes[id]) {
            Some(SExpr::List(list)) => Some(list),
            _ => None,
        }
    }

    fn get_symbol(&self, sexpr: Option<SExprId>) -> Option<&'a str> {
        let nodes = self.nodes;
        match sexpr.map(|id| &nodes[id]) {
            Some(SExpr::Symbol(text)) => Some(
                text.strip_prefix('|')
                    .and_then(|s| s.strip_suffix('|'))
                    .unwrap_or(text),
            ),
            _ => None,
        }
    }

    fn expect_list(&self, sexpr: Option<SExprId>) -> Result<&'a [SExprId], SmtError> {
        self.get_list(sexpr)
            .ok_or_else(|| SmtError::Parse("expected a list".into()))
    }

    fn expect_symbol(&self, sexpr: Option<SExprId>) -> Result<&'a str, SmtError> {
        self.get_symbol(sexpr)
            .ok_or_else(|| SmtError::Parse("expected a symbol".into()))
    }

    fn lookup(&self, name: &str) -> Option<Binding> {
        self.bindings.get(name)?.last().copied()
    }

    fn push_scope(&mut self, names: Vec<&'a str>, bindings: impl IntoIterator<Item = Binding>) {
        for (name, binding) in names.iter().zip(bindings) {
            self.bindings.entry(name).or_default().push(binding);
        }
        self.scopes.push(names);
    }

    fn pop_scope(&mut self) {
        for name in self.scopes.pop().unwrap() {
            self.bindings.get_mut(name).unwrap().pop();
        }
    }

    fn identifier(&self, id: Option<SExprId>) -> Result<&'a str, SmtError> {
        let name = self.expect_symbol(id)?;
        let Some(SExpr::Symbol(token)) = id.map(|id| &self.nodes[id]) else {
            unreachable!()
        };
        if matches!(name, "as" | "_")
            || token.starts_with(|c: char| c.is_ascii_digit() || matches!(c, ':' | '"' | '#'))
        {
            return Err(SmtError::Parse("expected an identifier".into()));
        }
        Ok(name)
    }

    fn expect_usize(&self, id: SExprId) -> Result<usize, SmtError> {
        let SExpr::Symbol(text) = self.nodes[id] else {
            return Err(SmtError::Parse("expected a numeral".into()));
        };
        text.parse()
            .ok()
            .filter(|_| is_digits(text))
            .ok_or_else(|| SmtError::Parse("expected a numeral".into()))
    }

    fn sorted_vars(
        &mut self,
        m: &mut AstManager,
        id: Option<SExprId>,
    ) -> Result<(Vec<&'a str>, Vec<Sort>), SmtError> {
        let mut names = Vec::new();
        let mut sorts = Vec::new();
        for declaration in self.expect_list(id)? {
            let pair = self.expect_list(Some(*declaration))?;
            let name = self.identifier(pair.first().copied())?;
            let sort = self.parse_sort(m, pair.get(1).copied())?;
            if pair.len() != 2 {
                return Err(SmtError::Parse("invalid sorted variable".into()));
            }
            names.push(name);
            sorts.push(sort);
        }
        let outer = self.depth;
        self.push_scope(
            names.clone(),
            sorts.iter().enumerate().map(|(i, sort)| Binding::Var {
                depth: outer + i as i32,
                sort: *sort,
            }),
        );
        self.depth += sorts.len() as i32;
        Ok((names, sorts))
    }

    fn leave_vars(&mut self, count: usize) {
        self.depth -= count as i32;
        self.pop_scope();
    }

    fn functions(&self, name: &str) -> impl Iterator<Item = &Function> {
        self.commands
            .iter()
            .flat_map(move |scope| scope.funcs.get(name).into_iter().flatten())
            .chain(self.retired_macros.get(name).into_iter().flatten())
    }

    fn declare_function(
        &mut self,
        m: &AstManager,
        name: &'a str,
        function: Function,
    ) -> Result<(), SmtError> {
        if self.functions(name).any(|f| {
            let (domain, range) = f.signature(m);
            let (new_domain, new_range) = function.signature(m);
            domain == new_domain
                && (range == new_range || matches!(f, Function::Definition { body: Some(_), .. }))
        }) {
            return Err(SmtError::Parse(format!("{name} is already declared")));
        }
        if matches!(function, Function::Definition { .. }) {
            self.commands.last_mut().unwrap().macro_names.push(name);
        }

        self.commands
            .last_mut()
            .unwrap()
            .funcs
            .entry(name)
            .or_default()
            .push(function);
        Ok(())
    }

    fn parse_app(&self, m: &mut AstManager, name: &str, args: &[Expr]) -> Result<Expr, SmtError> {
        if self.lookup(name).is_some() {
            return Err(SmtError::Parse(format!(
                "bound variable {name} is not a function"
            )));
        }
        if self.functions(name).next().is_some() {
            return self.user_application(m, name, args, None);
        }
        self.builtin_application(m, name, args)
    }

    fn builtin_application(
        &self,
        m: &mut AstManager,
        name: &str,
        args: &[Expr],
    ) -> Result<Expr, SmtError> {
        if !self.arith_enabled
            && matches!(
                name,
                "+" | "-"
                    | "*"
                    | "/"
                    | "div"
                    | "mod"
                    | "rem"
                    | "abs"
                    | "<"
                    | "<="
                    | ">"
                    | ">="
                    | "to_real"
                    | "to_int"
                    | "is_int"
            )
        {
            return Err(SmtError::Parse(
                "arithmetic is unavailable in this logic".into(),
            ));
        }
        if name == "rem" {
            let decl = m.rem_decl();
            return mk_app(m, decl, args, None);
        }
        if let Some(chainable) = get_op(&CHAINABLE_OPS, name) {
            return mk_chain(m, chainable, args);
        }
        if name == "-" {
            return mk_app(
                m,
                if args.len() == 1 { OP_UMINUS } else { OP_SUB },
                args,
                None,
            );
        }
        if name == "=>" && args.len() > 2 {
            let mut consequent = *args.last().unwrap();
            for premise in args[..args.len() - 1].iter().rev() {
                consequent = mk_app(m, OP_IMPLIES, &[*premise, consequent], None)?;
            }
            return Ok(consequent);
        }
        if matches!(name, "/" | "div" | "xor") && args.len() > 2 {
            let op = get_op(&BUILTIN_OPS, name).unwrap();
            let mut dividend = args[0];
            for divisor in &args[1..] {
                dividend = mk_app(m, op, &[dividend, *divisor], None)?;
            }
            return Ok(dividend);
        }
        if name == "xor" && args.len() == 1 {
            return expect_bool(m, args[0]);
        }
        if name == "distinct"
            && args
                .windows(2)
                .any(|pair| m.sorts[pair[0] as usize] != m.sorts[pair[1] as usize])
        {
            return Err(SmtError::Parse("ill-sorted application of distinct".into()));
        }
        if name == "distinct" && args.len() == 1 {
            return Ok(m.true_expr);
        }
        if let Some(op) = get_op(&BUILTIN_OPS, name) {
            return mk_app(m, op, args, None);
        }
        match name {
            "true" if args.is_empty() => Ok(m.true_expr),
            "false" if args.is_empty() => Ok(m.false_expr),
            _ => Err(SmtError::Parse(format!("unknown function {name}"))),
        }
    }

    fn user_application(
        &self,
        m: &mut AstManager,
        name: &str,
        args: &[Expr],
        range: Option<Sort>,
    ) -> Result<Expr, SmtError> {
        if let Some(binding) = self.lookup(name) {
            if !args.is_empty() {
                return Err(SmtError::Parse(format!(
                    "bound variable {name} is not a function"
                )));
            }
            let expr = self.bound_expr(m, binding)?;
            if range.is_some_and(|sort| sort != m.sorts[expr as usize]) {
                return Err(SmtError::Parse(format!("sort mismatch for {name}")));
            }
            return Ok(expr);
        }
        let mut count = 0;
        let mut exact = None;
        let mut single = None;
        for function in self.functions(name) {
            count += 1;
            let (domain, result) = function.signature(m);
            if let Function::Definition {
                domain,
                body: Some(body),
                ..
            } = function
                && domain.len() == args.len()
                && domain.iter().zip(args).all(|(sort, arg)| {
                    let actual = m.sorts[*arg as usize];
                    *sort == actual || (*sort == SORT_REAL && actual == SORT_INT)
                })
            {
                let args: Vec<_> = args
                    .iter()
                    .zip(domain)
                    .map(|(arg, sort)| coerce(m, *arg, *sort))
                    .collect::<Result<_, _>>()?;
                return map_free_vars(m, *body, FreeVarChange::Substitute, |m, _, index, shift| {
                    let arg = args[args.len() - 1 - index as usize];
                    if shift == 0 {
                        return Ok(arg);
                    }
                    replace_free_vars(m, arg, |m, var, idx, nested| {
                        Ok(m.mk_var(idx + nested + shift, m.sorts[var as usize]))
                    })
                });
            }
            if range.is_none_or(|sort| sort == result) {
                single = Some(function);
                if domain.len() == args.len()
                    && domain
                        .iter()
                        .zip(args)
                        .all(|(sort, arg)| *sort == m.sorts[*arg as usize])
                    && exact.replace(function).is_some()
                {
                    return Err(SmtError::Parse(format!("ambiguous application of {name}")));
                }
            }
        }
        if args.is_empty() && range.is_none() && count > 1 {
            return Err(SmtError::Parse(format!("ambiguous application of {name}")));
        }
        if let Some(function) = exact.or(single.filter(|_| count == 1)) {
            let decl = function.declaration(m, name);
            return mk_app(m, decl, args, None);
        }
        if count == 0 {
            self.builtin_application(m, name, args)
        } else {
            Err(SmtError::Parse(format!("ill-sorted application of {name}")))
        }
    }

    fn bound_expr(&self, m: &mut AstManager, binding: Binding) -> Result<Expr, SmtError> {
        let depth = self.depth;
        match binding {
            Binding::Var {
                depth: binding_depth,
                sort,
            } => Ok(m.mk_var(depth - 1 - binding_depth, sort)),
            Binding::Let {
                depth: binding_depth,
                expr,
            } => {
                if depth == binding_depth {
                    Ok(expr)
                } else {
                    replace_free_vars(m, expr, |m, variable, index, shift| {
                        let sort = m.sorts[variable as usize];
                        Ok(m.mk_var(index + shift + depth - binding_depth, sort))
                    })
                }
            }
        }
    }

    fn parse_symbol(&mut self, m: &mut AstManager, text: &str) -> Result<Expr, SmtError> {
        if is_digits(text) {
            let n = parse_int(text)?;
            return Ok(if self.numeral_as_real {
                m.mk_real_numeral(&Rational::from(n))
            } else {
                m.mk_numeral(&n)
            });
        }
        if let Some((integer, fraction)) = text.split_once('.')
            && is_digits(integer)
            && is_digits(fraction)
        {
            let value = Rational::of(
                parse_int(&format!("{integer}{fraction}"))?,
                Int::from(10u64).pow(fraction.len() as u32),
            );
            return Ok(m.mk_real_numeral(&value));
        }
        let text = text
            .strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(text);
        match self.lookup(text) {
            Some(binding) => self.bound_expr(m, binding),
            None => self.parse_app(m, text, &[]),
        }
    }
}

mod terms;

/// Parses the first query. For monotone scripts assertions reach the callback immediately, as in
/// Z3's cmd_context. When commands can retract assertions, only the surviving ones are delivered.
pub fn parse_smtlib(
    text: &str,
    m: &mut AstManager,
    assert_expr: impl FnMut(&mut AstManager, Expr) -> Result<(), SmtError>,
) -> Result<SmtProblem, SmtError> {
    parse_solver_script(text, m, ParserMode::Default, assert_expr)
}

pub(super) fn parse_solver_script(
    text: &str,
    m: &mut AstManager,
    mode: ParserMode,
    mut assert_expr: impl FnMut(&mut AstManager, Expr) -> Result<(), SmtError>,
) -> Result<SmtProblem, SmtError> {
    let mut raw_logic = None;
    let mut rejected_assertions = Vec::new();
    let tokens = tokenize(text)?;
    let (nodes, commands) = read_sexprs(&tokens)?;
    let mut parser = SmtlibParser {
        nodes: &nodes,
        commands: vec![CommandScope::default()],
        sort_instances: HashMap::new(),
        scopes: Vec::new(),
        bindings: HashMap::new(),
        depth: 0,
        numeral_as_real: false,
        ints_enabled: true,
        arith_enabled: true,
        unmetered_annotations: false,
        labels: Labels::Unsupported,
        label_decls: HashMap::new(),
        has_rlimit: false,
        retired_macros: HashMap::new(),
    };
    let mut assertions = Vec::new();
    let mut assertion_levels = Vec::new();
    let mut first_flush = None;
    let mut level: usize = 0;
    let defer_assertions = commands
        .iter()
        .filter_map(|cmd| parser.get_symbol(parser.get_list(Some(*cmd))?.first().copied()))
        .take_while(|cmd| !matches!(*cmd, "check-sat" | "check-sat-assuming" | "exit"))
        .any(|cmd| matches!(cmd, "pop" | "reset-assertions" | "reset"));
    let mut logic_name = "UFNIA";
    let mut has_check_sat = false;
    let mut can_set_logic = true;
    let mut initialized = false;
    let mut proofs = false;
    for (command_index, command) in commands.into_iter().enumerate() {
        m.limit.check_time()?;
        let list = parser.expect_list(Some(command))?;
        let name = parser.expect_symbol(list.first().copied())?;
        let first_logic = can_set_logic;
        if !matches!(
            name,
            "set-option" | "set-logic" | "set-info" | "get-option" | "get-info" | "echo" | "reset"
        ) {
            initialized = true;
        }
        if !matches!(
            name,
            "set-option" | "set-info" | "echo" | "get-option" | "get-info"
        ) {
            can_set_logic = name == "reset";
        }
        match name {
            "set-logic" if list.len() == 2 && first_logic => {
                let logic = parser.expect_symbol(list.get(1).copied())?;
                raw_logic = (mode == ParserMode::ValidateLogic)
                    .then(|| super::script_subset::Logic::of(logic))
                    .filter(super::script_subset::Logic::restricts_terms);
                logic_name = logic;
                parser.labels = match (mode, logic) {
                    (ParserMode::Tlapm, "QF_LRA") => Labels::Nnf,
                    _ => Labels::for_logic(logic),
                };
                parser.arith_enabled = super::script_subset::has_arithmetic_names(logic);
                parser.ints_enabled = super::script_subset::has_int_name(logic);
                parser.numeral_as_real = super::script_subset::numeral_as_real(logic);
            }
            "declare-sort" if list.len() <= 3 => {
                let arity = list
                    .get(2)
                    .map(|s| parser.expect_usize(*s))
                    .transpose()?
                    .unwrap_or(0);
                let name = parser.identifier(list.get(1).copied())?;
                let decl = if arity == 0 {
                    SortDecl::Fixed(m.mk_sort(name))
                } else {
                    SortDecl::Constructor { id: command, arity }
                };
                parser.add_sort(name, decl)?;
            }
            "define-sort" => parser.define_sort(command, list)?,
            "define-fun" => {
                let [_, name, params, range, body] = *list else {
                    return Err(SmtError::Parse("invalid function definition".into()));
                };
                let name = parser.identifier(Some(name))?;
                let (_, domain) = parser.sorted_vars(m, Some(params))?;
                let range = parser.parse_sort(m, Some(range))?;
                let body = parser.parse_term(m, Some(body))?;
                parser.leave_vars(domain.len());
                if m.sorts[body as usize] != range {
                    return Err(SmtError::Parse("ill-sorted function definition".into()));
                }
                m.inc_ref(body);
                parser.declare_function(m, name, Function::definition(domain, range, body))?;
            }
            "declare-fun" | "declare-const" => {
                if list.len() > if name == "declare-fun" { 4 } else { 3 } {
                    return Err(SmtError::Parse(format!("invalid {name} command")));
                }
                let mut domain = Vec::new();
                if name == "declare-fun" {
                    for sort in parser.expect_list(list.get(2).copied())? {
                        domain.push(parser.parse_sort(m, Some(*sort))?);
                    }
                }
                let range = parser.parse_sort(
                    m,
                    list.get(if name == "declare-fun" { 3 } else { 2 }).copied(),
                )?;
                if let Some(logic) = &raw_logic {
                    logic.validate_declaration(&domain, range)?;
                }
                // builtin_signature_collides and is_transcendental_shadow_decl each apply the builtin
                // of that name to fresh variables, which they then release.
                for _ in 0..2 {
                    let vars: Vec<Expr> = domain
                        .iter()
                        .enumerate()
                        .map(|(index, sort)| m.mk_var(index as i32, *sort))
                        .collect();
                    for domain_var in &vars {
                        m.inc_ref(*domain_var);
                    }
                    for domain_var in vars {
                        m.dec_ref(domain_var)?;
                    }
                }
                let func_name = parser.identifier(list.get(1).copied())?;
                let decl = m.mk_func_decl(SmtSymbol::Name(func_name.into()), &domain, range, false);
                parser.declare_function(m, func_name, Function::Decl(decl))?;
            }
            "push" | "pop" => {
                let count = match list {
                    [_, n] => parser.expect_usize(*n)?,
                    [_] => 1,
                    _ => return Err(SmtError::Parse(format!("invalid {name} command"))),
                };
                if count == 0 {
                    continue;
                }
                level = if name == "push" {
                    if logic_name == "QF_FD" && !assertions.is_empty() {
                        first_flush.get_or_insert(assertions.len());
                    }
                    level
                        .checked_add(count)
                        .ok_or_else(|| SmtError::Parse("scope overflow".into()))?
                } else {
                    let level = level
                        .checked_sub(count)
                        .ok_or_else(|| SmtError::Parse("scope underflow".into()))?;
                    while parser.commands.last().unwrap().level > level {
                        let mut removed = parser.commands.pop().unwrap();
                        for name in removed.macro_names {
                            for mut function in removed.funcs.remove(name).unwrap_or_default() {
                                if let Function::Definition { body, .. } = &mut function {
                                    m.dec_ref(body.take().unwrap())?;
                                    parser
                                        .retired_macros
                                        .entry(name)
                                        .or_default()
                                        .push(function);
                                }
                            }
                        }
                    }
                    while assertion_levels.last().is_some_and(|l| *l > level) {
                        assertion_levels.pop();
                        m.dec_ref(assertions.pop().unwrap())?;
                    }
                    first_flush = first_flush
                        .map(|n| n.min(assertions.len()))
                        .filter(|n| *n > 0);
                    level
                };
                if parser.commands.last().unwrap().level < level {
                    parser.commands.push(CommandScope {
                        level,
                        ..Default::default()
                    });
                }
            }
            "reset" | "reset-assertions" if list.len() == 1 => {
                while let Some(expr) = assertions.pop() {
                    m.dec_ref(expr)?;
                }
                assertion_levels.clear();
                first_flush = None;
                if name == "reset" {
                    raw_logic = None;
                    parser.commands.clear();
                    parser.commands.push(CommandScope::default());
                    level = 0;
                    logic_name = "UFNIA";
                    initialized = false;
                    parser.numeral_as_real = false;
                    parser.ints_enabled = true;
                    parser.arith_enabled = true;
                    parser.unmetered_annotations = false;
                    parser.labels = Labels::Unsupported;
                    parser.label_decls.clear();
                    parser.retired_macros.clear();
                }
            }
            "assert" | "check-sat-assuming" => {
                if name == "check-sat-assuming" && list.len() != 2 {
                    return Err(SmtError::Parse("invalid assumptions".into()));
                }
                let terms = if name == "assert" {
                    &list[1..]
                } else {
                    parser.expect_list(list.get(1).copied())?
                };
                if name == "assert" && terms.len() != 1 {
                    return Err(SmtError::Parse("expected a term".into()));
                }
                for term in terms {
                    let assertion = parser.parse_term(m, Some(*term))?;
                    expect_bool(m, assertion)?;
                    if let Some(logic) = &raw_logic
                        && !logic.allows_expr(m, assertion)?
                    {
                        if name != "assert" {
                            return Err(SmtError::Unsupported(
                                "an assumption outside the selected logic".into(),
                            ));
                        }
                        rejected_assertions.push(command_index);
                        continue;
                    }
                    m.inc_ref(assertion);
                    assertions.push(assertion);
                    assertion_levels.push(level);
                    if !defer_assertions {
                        assert_expr(m, assertion)?;
                    }
                }
                if name == "check-sat-assuming" {
                    has_check_sat = true;
                    break;
                }
            }
            "check-sat" if list.len() == 1 => {
                has_check_sat = true;
                break;
            }
            "exit" if list.len() == 1 => break,
            "set-info" | "get-info" | "get-option" | "echo" => {}
            "set-option" if parser.get_symbol(list.get(1).copied()) == Some(":produce-proofs") => {
                if !initialized {
                    match parser.get_symbol(list.get(2).copied()) {
                        Some("true") => proofs = true,
                        Some("false") => proofs = false,
                        _ => return Err(SmtError::Parse("invalid :produce-proofs option".into())),
                    }
                }
            }
            "set-option" if parser.get_symbol(list.get(1).copied()) == Some(":rlimit") => {
                parser.has_rlimit = parser.get_symbol(list.get(2).copied()) != Some("0");
            }
            "set-option"
                if matches!(
                    parser.get_symbol(list.get(1).copied()),
                    Some(":print-success" | ":produce-models" | ":produce-unsat-cores")
                ) => {}
            _ => {
                return Err(SmtError::Unsupported(format!(
                    "the command {name} is not supported"
                )));
            }
        }
    }
    if defer_assertions {
        for expr in &assertions {
            assert_expr(m, *expr)?;
        }
    }
    Ok(SmtProblem {
        has_rlimit: parser.has_rlimit,
        unmetered_annotations: parser.unmetered_annotations,
        fd_scope_boundary: first_flush.is_some_and(|n| n < assertions.len()),
        assertions,
        rejected_assertions,
        tactic: if proofs && logic_name == "QF_FD" {
            super::script_subset::Tactic::Default
        } else {
            super::script_subset::Tactic::of(logic_name)
        },
        has_check_sat,
    })
}

#[cfg(test)]
mod tests {
    use prove_decide::Limits;

    use super::parse_smtlib;
    use crate::core::ast::AstManager;
    use crate::util::error::SmtError;
    use crate::util::rlimit::ResourceLimit;

    fn parse(text: &str) -> Result<usize, SmtError> {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut manager = AstManager::new(ResourceLimit::new(&limits));
        parse_smtlib(text, &mut manager, |_, _| Ok(())).map(|problem| problem.assertions.len())
    }

    fn get_nested_lets(count: usize) -> String {
        format!(
            "(assert {}(> x 0){})",
            "(let ((x 1)) ".repeat(count),
            ")".repeat(count)
        )
    }

    #[test]
    fn validates_unsigned_weights() {
        for weight in ["1.5", "(1 2)", "((7))", "4294967296"] {
            let text = format!("(assert (forall ((x Int)) (! (> x 0) :weight {weight})))");
            assert!(matches!(parse(&text), Err(SmtError::Parse(_))), "{weight}");
        }
        assert_eq!(
            parse("(assert (forall ((x Int)) (! (> x 0) :weight 7)))"),
            Ok(1)
        );
    }

    #[test]
    fn parses_deep_applications_without_recursion() {
        let count = 100_000;
        let text = format!(
            "(assert {}true{})",
            "(not ".repeat(count),
            ")".repeat(count)
        );
        assert_eq!(parse(&text), Ok(1));
    }

    #[test]
    fn parses_deep_binders_without_recursion() {
        assert_eq!(parse(&get_nested_lets(20_000)), Ok(1));
    }

    #[test]
    fn refuses_a_missing_term() {
        for text in [
            "(assert)",
            "(assert (!))",
            "(assert (let ((x 1))))",
            "(assert (forall ((y Int))))",
        ] {
            assert_eq!(
                parse(text),
                Err(SmtError::Parse("expected a term".into())),
                "{text}"
            );
        }
    }
}
