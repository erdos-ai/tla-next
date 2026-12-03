use std::collections::HashSet;

use crate::errors::Result;
use crate::smt::axioms::TYPED_OPERATORS;
use crate::smt::context::get_tokens;
use crate::smt::data::{CollectState, SymbolSpec, get_symbol_spec};
use crate::smt::format::{declare, tla};

pub(super) fn symbol_spec(name: &str, state: &mut CollectState) -> Result<SymbolSpec> {
    if let Some(untyped) = name.strip_prefix('T')
        && let Some((_, _, arity)) = TYPED_OPERATORS.iter().find(|op| op.0 == untyped)
    {
        return Ok(SymbolSpec {
            declaration: Some(declare(
                &tla(name),
                *arity,
                if untyped == "IntLteq" { "Bool" } else { "Int" },
                "Int",
            )),
            deps: vec![untyped.to_owned()],
            axioms: Vec::new(),
        });
    }
    let mut spec = get_symbol_spec(name, state)?;
    if name.starts_with("TIntLit_") {
        spec.declaration = Some(declare(&tla(name), 0, "Int", "Int"));
    } else if TYPED_OPERATORS.iter().any(|op| op.0 == name) {
        spec.deps.push(format!("T{name}"));
    } else if let Some(arity) = name
        .strip_prefix("Product_")
        .and_then(|n| n.parse::<usize>().ok())
    {
        spec.deps
            .extend((1..=arity).map(|i| format!("TIntLit_{i}")));
    }
    Ok(spec)
}

pub(super) fn is_numeral(token: &str) -> bool {
    let digits = token.strip_prefix('-').unwrap_or(token);
    !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
}

fn is_unary(args: &[(usize, &str)]) -> bool {
    let mut depth = 0;
    for (index, (_, token)) in args.iter().enumerate() {
        match *token {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return args.get(index + 1).is_some_and(|t| t.1 == ")");
        }
    }
    false
}

// Axiomatize.bind replaces only collected symbols. An arithmetic operator introduced
// solely by an axiom can therefore still be printed as a native SMT operator.
pub(super) fn bind_arithmetic(line: &str, symbols: &HashSet<String>) -> String {
    if !line.starts_with("(assert ") {
        return line.to_owned();
    }
    let tokens = get_tokens(line);
    let mut output = String::new();
    let mut start = 0;
    for (index, &(offset, token)) in tokens.iter().enumerate() {
        let name = if is_numeral(token) {
            format!("TIntLit_{token}")
        } else if let Some((name, _, _)) = TYPED_OPERATORS.iter().find(|op| op.1 == token) {
            if token == "-" && is_unary(&tokens[index + 1..]) {
                "TIntUminus".to_owned()
            } else {
                format!("T{name}")
            }
        } else {
            continue;
        };
        if symbols.contains(&name) {
            output.push_str(&line[start..offset]);
            output.push_str(&tla(&name));
            start = offset + token.len();
        }
    }
    output.push_str(&line[start..]);
    output
}
