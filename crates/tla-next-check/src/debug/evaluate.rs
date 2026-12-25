mod constants;

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use tla_dap::{Evaluator, Location, Variable};
use tla_engine::compile::{Compiler, Options, Root};
use tla_engine::debug::Frame;
use tla_engine::search::JsonFiles;
use tla_engine::{Machine, UNASSIGNED};
use tla_front::ast::ModuleUnit;
use tla_front::errors::FrontError;
use tla_front::model::{
    ClassOrigin, JavaProfile, ModelOptions, ModelOrigin, ModelSources, ParentRuntime,
    lower_front_ranking_with_origin,
};
use tla_front::parser::parse_module;
use tla_ir::{Ir, NodeKind};
use tla_values::transfer::{EncodedStates, StateEncoder, decode_states};
use tla_values::{Id, Store};

use crate::front::insert_before_module_end;
use crate::host::decode_text;
use crate::stack::on_search_stack;

use super::value::variable;

pub struct Sources {
    pub(super) path: PathBuf,
    pub(super) modules: HashMap<String, (PathBuf, String)>,
    pub(super) expressions: HashMap<String, tla_dap::Module>,
    source: String,
    config: String,
}

impl Sources {
    pub fn read(path: &str, directories: &[String], config: &str, appended: &str) -> Self {
        let path = std::path::absolute(path).unwrap_or_else(|_| PathBuf::from(path));
        let source = std::fs::read(&path).map(decode_text).unwrap_or_default();
        let source = if appended.is_empty() {
            source
        } else {
            insert_before_module_end(&source, appended).map_or(source, |(s, _)| s)
        };
        let mut modules = HashMap::new();
        let mut expressions = HashMap::<String, tla_dap::Module>::new();
        let mut pending = vec![(path.clone(), source.clone())];
        while let Some((path, text)) = pending.pop() {
            let Some(name) = path.file_stem().and_then(|s| s.to_str()).map(str::to_owned) else {
                continue;
            };
            if modules.contains_key(&name) {
                continue;
            }
            if let Ok(parsed) = parse_module(&text) {
                let mut parts = vec![&parsed];
                while let Some(part) = parts.pop() {
                    let module = expressions.entry(part.name.to_string()).or_default();
                    let mut nodes = part
                        .definitions
                        .iter()
                        .map(|d| d.body.clone())
                        .collect::<Vec<_>>();
                    while let Some(node) = nodes.pop() {
                        if let Some(range) = &node.location.range
                            && range.start.line == range.end.line
                        {
                            module.one_line_expressions.push(range.start.line);
                        }
                        nodes.extend(node.children());
                    }
                    for dependency in part
                        .extends
                        .iter()
                        .chain(part.instances.iter().map(|i| &i.module))
                    {
                        if modules.contains_key(dependency.as_ref()) {
                            continue;
                        }
                        let file = format!("{dependency}.tla");
                        if let Some((path, text)) = directories
                            .iter()
                            .map(|dir| Path::new(dir).join(&file))
                            .find_map(|p| {
                                Some((
                                    std::path::absolute(&p).ok()?,
                                    std::fs::read(p).ok().map(decode_text)?,
                                ))
                            })
                        {
                            pending.push((path, text));
                        }
                    }
                    parts.extend(part.modules.iter().map(AsRef::as_ref));
                }
            }
            modules.insert(name, (path, text));
        }
        Self {
            path,
            modules,
            expressions,
            source,
            config: config.to_owned(),
        }
    }

    pub(super) fn module_path(&self, name: &str) -> PathBuf {
        self.modules
            .get(name)
            .map(|(path, _)| path.clone())
            .unwrap_or_else(|| self.path.with_file_name(format!("{name}.tla")))
    }

    pub(super) fn evaluator(
        self: &Arc<Self>,
        ir: &Arc<Ir>,
        frame: &Frame<'_>,
        at: &Location,
    ) -> Evaluator {
        let levels = frame
            .level
            .map(|level| (level.saturating_sub(usize::from(frame.is_action)), level));
        self.evaluator_at_levels(ir, frame, at, levels)
    }

    pub(super) fn evaluator_at_levels(
        self: &Arc<Self>,
        ir: &Arc<Ir>,
        frame: &Frame<'_>,
        at: &Location,
        levels: Option<(usize, usize)>,
    ) -> Evaluator {
        let bindings = Bindings::capture(ir, frame, levels);
        let at = at.clone();
        let sources = Arc::clone(self);
        let ir = Arc::clone(ir);
        Arc::new(move |expression| {
            on_search_stack(|| {
                let expression = if expression.starts_with("tlaplus://") {
                    hover_expression(&ir, expression)?
                } else {
                    expression.to_owned()
                };
                sources.evaluate(&bindings, &at, &expression)
            })
        })
    }

    fn evaluate(&self, bindings: &Bindings, at: &Location, expression: &str) -> Option<Variable> {
        if expression.trim().is_empty() {
            return None;
        }
        if validate(expression).is_err() {
            return Some(diagnostic(
                expression,
                format!("Syntax error while parsing breakpoint expression \"{expression}\""),
            ));
        }
        let mut prefix = "__DebuggerExpr__".to_owned();
        while self.source.contains(&prefix) || expression.contains(&prefix) {
            prefix.push('_');
        }
        let mut declarations = String::new();
        let args = (0..bindings.locals.len())
            .map(|i| format!("{prefix}Arg{i}"))
            .collect::<Vec<_>>();
        for arg in &args {
            declarations.push_str(&format!("VARIABLE {arg}\n"));
        }
        let captured = bindings
            .locals
            .iter()
            .zip(&args)
            .map(|((name, _), arg)| (name.as_str(), arg.as_str()))
            .collect::<Vec<_>>();
        let module_source = self
            .modules
            .get(&at.module)
            .map_or("", |(_, text)| text.as_str());
        let lexical = super::lexical::prefix(module_source, at, &captured);
        declarations.push_str(&format!("{prefix} == (\n{lexical}(\n{expression}\n)\n)\n"));
        let (source, _) = insert_before_module_end(&self.source, &declarations)?;
        let config = format!("{}\nPOSTCONDITION {prefix}\n", self.config);
        let sources = ModelSources {
            source: &source,
            load_module: &|name| self.modules.get(name).map(|(_, text)| text.clone()),
            load_class: &|_| None,
        };
        let options = ModelOptions {
            libraries: &[],
            version: None,
            is_warning_enabled: false,
            is_spec_described: false,
            random_seed: 0,
            root_extendees: &[],
        };
        let mut origin = ModelOrigin::new(JavaProfile::Default, &|_| ClassOrigin::Absent);
        origin.parent_runtime = ParentRuntime::ModeledTlcMasterJdk21;
        let model = match lower_front_ranking_with_origin(
            &sources,
            &config,
            &options,
            &|_, _, _| Vec::new(),
            Some(&origin),
        ) {
            Ok(model) => model,
            Err(FrontError::Syntax(_)) => {
                return Some(diagnostic(
                    expression,
                    format!(
                        "{}\n\nSemantic error while parsing breakpoint expression \"{expression}\"",
                        super::describe(at)
                    ),
                ));
            }
            Err(_) => return None,
        };
        let ir = tla_ir::decode(&model.ir).ok()?;
        let root = ir
            .model
            .postconditions
            .iter()
            .find(|p| ir.texts[p.name as usize].as_ref() == prefix)?
            .definition?;
        let mut store = Store::new();
        let ranked = (0..ir.ranked_count)
            .map(|i| ir.get_text_units(i))
            .collect::<Vec<_>>();
        store.reset(ranked.iter().map(Vec::as_slice));
        let mut compiler = Compiler::new(&ir, &mut store, Options::default());
        compiler.json_files = JsonFiles::Declined;
        let expr = compiler.compile_root(Root::Definition(root)).ok()?;
        let program = compiler.finish();
        let mut machine = Machine::new(&program, store);
        let mut current = Vec::new();
        let mut next = Vec::new();
        for &var in &ir.variables {
            let name = &*ir.texts[var as usize];
            let (s, t) = if let Some((s, t)) = bindings.variables.get(name) {
                (s.decode(&mut machine.store), t.decode(&mut machine.store))
            } else if let Some(i) = args.iter().position(|n| n == name) {
                let arg = bindings.locals[i].1.decode(&mut machine.store);
                (arg, arg)
            } else {
                (UNASSIGNED, UNASSIGNED)
            };
            current.push(s);
            next.push(t);
        }
        if let Some((current, next)) = bindings.levels {
            let s = machine.store.int(current as i64).ok()?;
            let t = machine.store.int(next as i64).ok()?;
            machine.set_slot(tla_engine::compile::LEVEL_SLOT, s);
            machine.set_slot(tla_engine::compile::NEXT_LEVEL_SLOT, t);
        }
        machine.set_current(&current, 1);
        machine.set_next(&next);
        match machine.evaluate(expr.eval()) {
            Ok(value) => Some(variable(&machine.store, value, expression.to_owned())),
            Err(error) => Some(Variable {
                name: expression.to_owned(),
                value: error.0.to_owned(),
                type_name: "StringValue: a string".to_owned(),
                children: Vec::new(),
            }),
        }
    }
}

fn diagnostic(expression: &str, message: String) -> Variable {
    let mut store = Store::new();
    let value = store.str(&message.encode_utf16().collect::<Vec<_>>());
    variable(&store, value, expression.to_owned())
}

pub(super) fn validate(expression: &str) -> Result<(), String> {
    let source = format!("---- MODULE Debugger ----\nWatch == (\n{expression}\n)\n====");
    let module = parse_module(&source).map_err(|error| error.message)?;
    if matches!(module.units.as_slice(), [ModuleUnit::Definition(_)]) {
        Ok(())
    } else {
        Err("Expected a TLA+ expression".to_owned())
    }
}

struct Snapshot(Option<EncodedStates>);

impl Snapshot {
    fn new(store: &Store, id: Id) -> Self {
        let mut encoder = StateEncoder::new();
        Self((id != UNASSIGNED && encoder.encode(store, &[id]).is_ok()).then(|| encoder.finish()))
    }

    fn decode(&self, store: &mut Store) -> Id {
        self.0
            .as_ref()
            .and_then(|v| decode_states(store, v, 1).ok())
            .map_or(UNASSIGNED, |v| v[0])
    }
}

struct Bindings {
    levels: Option<(usize, usize)>,
    variables: HashMap<String, (Snapshot, Snapshot)>,
    locals: Vec<(String, Snapshot)>,
}

impl Bindings {
    fn capture(ir: &Ir, frame: &Frame<'_>, levels: Option<(usize, usize)>) -> Self {
        let variables = ir
            .variables
            .iter()
            .enumerate()
            .map(|(i, &name)| {
                let s = frame.current.get(i).copied().unwrap_or(UNASSIGNED);
                let t = if frame.is_action {
                    frame.next.get(i).copied().unwrap_or(UNASSIGNED)
                } else {
                    s
                };
                (
                    ir.texts[name as usize].to_string(),
                    (Snapshot::new(frame.store, s), Snapshot::new(frame.store, t)),
                )
            })
            .collect();
        let mut locals = Vec::new();
        for (name, id) in frame.locals {
            if !locals.iter().any(|(n, _)| n == name) {
                locals.push((name.clone(), Snapshot::new(frame.store, *id)));
            }
        }
        Self {
            variables,
            locals,
            levels,
        }
    }
}

// VS Code encodes the selected token's SANY source coordinates in the fragment.
fn hover_expression(ir: &Ir, uri: &str) -> Option<String> {
    let (resource, fragment) = uri.strip_prefix("tlaplus://")?.split_once('#')?;
    let path = resource.split('?').next()?;
    let module = Path::new(path).file_stem()?.to_str()?;
    let coords = fragment
        .replace("%20", " ")
        .split_whitespace()
        .map(str::parse::<i32>)
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let &[l, c, el, ec] = coords.as_slice() else {
        return None;
    };
    ir.nodes
        .arena
        .iter()
        .filter_map(|n| Some((n, n.range?)))
        .filter(|(_, r)| {
            ir.texts[r.module as usize].as_ref() == module
                && (r.start_line, r.start_column) <= (l, c)
                && (r.end_line, r.end_column) >= (el, ec)
        })
        .filter_map(|(n, r)| match &n.kind {
            NodeKind::Identifier(name) | NodeKind::OperatorReference(name) => Some((
                (r.end_line - r.start_line, r.end_column - r.start_column),
                ir.texts[name.text as usize].to_string(),
            )),
            NodeKind::Prime(inner) => {
                let inner = *inner;
                let NodeKind::Identifier(name) = &ir.nodes.arena[inner as usize].kind else {
                    return None;
                };
                Some((
                    (r.end_line - r.start_line, r.end_column - r.start_column),
                    format!("{}'", ir.texts[name.text as usize]),
                ))
            }
            _ => None,
        })
        .min_by_key(|(range, _)| *range)
        .map(|(_, expr)| expr)
}
