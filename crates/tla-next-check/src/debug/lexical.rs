use std::rc::Rc;

use tla_dap::Location;
use tla_front::ast::{Definition, DefinitionKind, Expr, ExpressionKind, Name};
use tla_front::parser::parse_module;
use tla_front::resolve::get_bound_names;

use super::condition::byte_offset;

fn parameters(def: &Definition) -> Vec<Name> {
    match &def.kind {
        DefinitionKind::Operator { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
        DefinitionKind::Function { bounds } => get_bound_names(bounds),
    }
}

fn encloses(expr: &Expr, at: &Location) -> bool {
    expr.location.range.as_ref().is_some_and(|range| {
        (range.start.line, range.start.column) <= (at.begin_line, at.begin_column)
            && (at.end_line, at.end_column) <= (range.end.line, range.end.column)
    })
}

fn body_bindings(expr: &Expr, child: &Expr) -> Vec<Name> {
    match &expr.kind {
        ExpressionKind::Let { definitions, .. } => definitions
            .iter()
            .find(|def| Rc::ptr_eq(&def.body, child))
            .map_or_else(Vec::new, |def| parameters(def)),
        ExpressionKind::Lambda { params, body, .. }
        | ExpressionKind::Label { params, body, .. }
            if Rc::ptr_eq(body, child) =>
        {
            params.clone()
        }
        ExpressionKind::Quantified { bounds, body, .. }
        | ExpressionKind::FunctionConstruction { bounds, body }
        | ExpressionKind::SetMap {
            bounds,
            expression: body,
        } if Rc::ptr_eq(body, child) => get_bound_names(bounds),
        ExpressionKind::SetFilter { bound, predicate } if Rc::ptr_eq(predicate, child) => {
            bound.pattern.names().to_vec()
        }
        ExpressionKind::Choose { pattern, body, .. } if Rc::ptr_eq(body, child) => {
            pattern.names().to_vec()
        }
        ExpressionKind::UnboundedQuantifier { names, body, .. } if Rc::ptr_eq(body, child) => {
            names.clone()
        }
        _ => Vec::new(),
    }
}

/// Source preceding a watch in this frame. Copy LET headers with their original indentation:
/// a definition's body can itself be a bulleted conjunction or disjunction.
pub(super) fn prefix(source: &str, at: &Location, captured: &[(&str, &str)]) -> String {
    let mut result = String::new();
    let mut remaining = captured.to_vec();
    let mut bind = |result: &mut String, names: &[Name]| {
        remaining.retain(|&(name, argument)| {
            if names.iter().any(|n| n.as_ref() == name) {
                result.push_str(&format!("LET {name} == {argument} IN\n"));
                false
            } else {
                true
            }
        });
    };
    let module = source
        .contains("LET")
        .then(|| parse_module(source).ok())
        .flatten();
    let mut root = module.as_ref().and_then(|module| {
        module
            .definitions
            .iter()
            .find(|d| encloses(&d.body, at))
            .map(|d| (d.body.clone(), parameters(d)))
            .or_else(|| {
                module
                    .assumptions
                    .iter()
                    .find(|a| encloses(&a.expression, at))
                    .map(|a| (a.expression.clone(), Vec::new()))
            })
    });
    while let Some((expr, names)) = root {
        bind(&mut result, &names);
        if let ExpressionKind::Let { body, .. } = &expr.kind
            && let Some(range) = &body.location.range
            && let Some(start) = byte_offset(source, expr.location.line, expr.location.column)
            && let Some(end) = byte_offset(source, range.start.line, range.start.column)
            && let Some(header) = source.get(start..end)
        {
            result.push_str(&" ".repeat(expr.location.column.saturating_sub(1) as usize));
            result.push_str(header);
            result.push('\n');
        }
        root = expr
            .children()
            .into_iter()
            .find(|child| encloses(child, at))
            .map(|child| {
                let bindings = body_bindings(&expr, &child);
                (child, bindings)
            });
    }
    for (name, argument) in remaining {
        result.push_str(&format!("LET {name} == {argument} IN\n"));
    }
    result
}
