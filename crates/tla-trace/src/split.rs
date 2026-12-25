use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use tla_ir::{
    Action, AtomKind, Bound, Builtin, Definition, DefinitionForm, EnabledActions, Index,
    InstanceAction, Ir, Name, Node, NodeId, NodeKind, Pattern, Resolution, Scope, ScopeBinding,
    SourceRange, TextId,
};

use crate::Unsupported;
use crate::eval::{Context, Evaluator};
use crate::print::format_value;
use crate::rebuild::run;
use crate::sets::as_tuple;
use crate::value::{Class, Evaluated, Value, elements, is_same, set_of};

struct SplitAction {
    expression: NodeId,
    place: Place,
    /// The operator the action is the body of, or none: TLC's `UnnamedAction`.
    name: Option<TextId>,
    location: Located,
    definition: Option<Index>,
    parameters: Vec<Value>,
}

struct Labelled {
    expression: NodeId,
    scope: Option<Index>,
    label: String,
    name: String,
    location: Option<SourceRange>,
    definition: Option<Index>,
}

#[derive(Clone, Copy)]
enum Located {
    Node(NodeId),
    Instance(Option<SourceRange>),
}

#[derive(Clone)]
struct Place {
    context: Context,
    scope: Option<Index>,
}

#[derive(Clone)]
struct Closure {
    name: TextId,
    definition: Option<Index>,
    parameters: Vec<Value>,
}

struct Splitter<'e, 'ir> {
    evaluator: &'e mut Evaluator<'ir>,
    effects: Option<tla_ir::SplitEffects<String>>,
    has_effects: bool,
    drew_argument: bool,
    /// Whether an application took whole where its split threw holds an action split of it
    /// before, which steps of both take.
    is_overlapping: bool,
    scopes: Vec<(Option<Index>, TextId, Added)>,
    nodes: Vec<Node>,
}

/// Where the split stops: at what it doesn't follow, or at what `Tool.getActions` throws inside
/// an operator's application or an \E, which catches it, with the actions it split there before.
enum Stop {
    Unsupported(Unsupported),
    Thrown(Vec<SplitAction>),
}

impl From<Unsupported> for Stop {
    fn from(error: Unsupported) -> Stop {
        Stop::Unsupported(error)
    }
}

impl Stop {
    fn into_unsupported(self) -> Unsupported {
        match self {
            Stop::Unsupported(error) => error,
            Stop::Thrown(_) => Unsupported("an exception outside what catches it".into()),
        }
    }
}

enum Added {
    Value(Value),
    Binding(ScopeBinding),
}

const SPLIT_EFFECTS: &str = "TLC's actions whose split prints, draws or sets a register";

/// Why the split refuses an \E's bound that has an effect, which TLC evaluates once as it splits
/// the relation and the engine, taking the relation whole, would evaluate at each state.
pub const SPLIT_BOUND_EFFECTS: &str =
    "TLC's actions whose split prints, draws or sets a register in an \\E's bound";

fn split_error(error: Unsupported, had_effects: bool) -> Unsupported {
    if had_effects {
        Unsupported(SPLIT_BOUND_EFFECTS.into())
    } else {
        error
    }
}

pub fn add_actions(ir: &Ir) -> Result<Ir, Unsupported> {
    let mut ir = ir.clone();
    // A spec without variables has no behaviors, and the IR's next-state relation stands for none.
    if !ir.model.actions.is_empty() || ir.model.is_labelled || ir.variables.is_empty() {
        return Ok(ir);
    }
    let (split, is_skipped_read) = split_actions(&ir, unread_startup(&ir));
    let split = if is_skipped_read {
        split_actions(&ir, HashSet::new()).0
    } else {
        split
    };
    let Split {
        actions,
        enabled,
        scopes,
        nodes,
        effects,
        is_overlapping,
    } = split?;
    let mut writer = Writer::new(&mut ir);
    let scopes: Vec<Scope> = scopes
        .into_iter()
        .map(|(parent, name, bound)| {
            Ok(Scope {
                parent,
                name,
                binding: match bound {
                    Added::Value(value) => ScopeBinding::Value(Some(writer.value(&value)?)),
                    Added::Binding(binding) => binding,
                },
            })
        })
        .collect::<Result<_, Unsupported>>()
        .map_err(|error| split_error(error, effects.is_some()))?;
    let actions = actions
        .into_iter()
        .map(|action| Action {
            expression: action.expression,
            scope: action.scope,
            label: writer.text(&action.label),
            name: writer.text(&action.name),
            location: action.location,
            definition: action.definition,
        })
        .collect();
    let effects = effects.map(|effects| tla_ir::SplitEffects {
        random_before: effects.random_before,
        random_after: effects.random_after,
        printed: effects
            .printed
            .iter()
            .map(|text| writer.text(text))
            .collect(),
    });
    let first = ir.nodes.arena.len() as NodeId;
    ir.nodes.top.extend(first..first + nodes.len() as NodeId);
    ir.nodes.arena.extend(nodes);
    ir.scopes.extend(scopes);
    ir.model.actions = actions;
    ir.model.startup.split_effects = effects;
    ir.model.startup.has_overlapping_actions = is_overlapping;
    for (atom, actions) in ir.model.atoms.iter_mut().zip(enabled) {
        if let AtomKind::Enabled { .. } = atom.kind {
            ir.model.is_labelled |= matches!(actions, EnabledActions::Some(_));
            atom.kind = AtomKind::Enabled { actions };
        }
    }
    Ok(ir)
}

/// What the split of the next-state relation adds to the IR.
struct Split {
    actions: Vec<Labelled>,
    enabled: Vec<EnabledActions>,
    scopes: Vec<(Option<Index>, TextId, Added)>,
    nodes: Vec<Node>,
    effects: Option<tla_ir::SplitEffects<String>>,
    is_overlapping: bool,
}

/// The startup definitions the split can leave uncomputed: those named neither by the next-state
/// relation, the liveness checker's atoms and the scopes they are read in, nor by a definition
/// these name. TLC computes each constant definition once, where computing them all for the split
/// would do so a second time.
///
/// None where one may do more than warn, which the split has no use for. TLC evaluates one that
/// fails again inside each that names it, where it draws again, so that leaving out another could
/// move the generator the split starts from.
fn unread_startup(ir: &Ir) -> HashSet<NodeId> {
    let startup = &ir.model.startup;
    let mut unread: HashSet<NodeId> = startup
        .definitions
        .iter()
        .map(|&index| ir.definitions[index as usize])
        .collect();
    let may_only_warn = |&node: &NodeId| {
        matches!(&ir.nodes.arena[node as usize].kind, NodeKind::Definition(definition)
            if definition.flags & Definition::STARTUP_WARNING_ONLY != 0)
    };
    if unread.is_empty() || !startup.substitutes.is_empty() || !unread.iter().all(may_only_warn) {
        return HashSet::new();
    }
    let mut pending: Vec<NodeId> = ir.model.next.into_iter().collect();
    pending.extend(ir.model.atoms.iter().map(|atom| atom.expression));
    for scope in &ir.scopes {
        match scope.binding {
            ScopeBinding::Thunk { expression, .. } => pending.push(expression),
            ScopeBinding::Closure { body, .. } => pending.push(body),
            ScopeBinding::Value(_) | ScopeBinding::Opaque => {}
        }
    }
    let mut visited = HashSet::new();
    while let Some(node) = pending.pop() {
        if !visited.insert(node) {
            continue;
        }
        unread.remove(&node);
        let kind = &ir.nodes.arena[node as usize].kind;
        match kind {
            NodeKind::Reference(target) => pending.push(*target),
            NodeKind::Identifier(name)
            | NodeKind::OperatorReference(name)
            | NodeKind::Apply { name, .. } => {
                if let Resolution::Definition(index) = name.resolution {
                    pending.push(ir.definitions[index as usize]);
                }
            }
            NodeKind::SetFilter { bound, .. } => pending.push(bound.set),
            _ => {}
        }
        pending.extend(kind.children());
    }
    unread
}

/// The split of the next-state relation with the startup definitions but `skipped` computed, and
/// whether it read one of those, in which case it isn't TLC's.
fn split_actions(ir: &Ir, skipped: HashSet<NodeId>) -> (Result<Split, Unsupported>, bool) {
    let mut evaluator = Evaluator::new(ir);
    evaluator.skipped_startup = skipped;
    let split = split_computed(&mut evaluator);
    (split, evaluator.is_skipped_startup_read.get())
}

fn split_computed(evaluator: &mut Evaluator<'_>) -> Result<Split, Unsupported> {
    let ir = evaluator.ir;
    if let Err(error) = evaluator.compute_startup_drawing() {
        return Err(Unsupported(format!(
            "TLC's actions of a model whose startup fails: {}",
            error.reason
        )));
    }
    let random = evaluator
        .random
        .take()
        .expect("the startup generator")
        .state();
    let mut splitter = Splitter {
        effects: Some(tla_ir::SplitEffects {
            printed: Vec::new(),
            random_before: random,
            random_after: random,
        }),
        evaluator,
        has_effects: false,
        drew_argument: false,
        is_overlapping: false,
        scopes: Vec::new(),
        nodes: Vec::new(),
    };
    let actions = splitter.split_next();
    if ir.model.startup.drawn_action_argument.is_some() && !splitter.drew_argument {
        return Err(Unsupported(
            "an action argument whose startup draw was not observed".into(),
        ));
    }
    let effects = splitter.effects.take().filter(|_| splitter.has_effects);
    let actions = actions.map_err(|error| split_error(error, effects.is_some()))?;
    let is_overlapping = splitter.is_overlapping;
    let enabled: Vec<EnabledActions> = ir
        .model
        .atoms
        .iter()
        .map(|atom| splitter.find_enabled_actions(atom, &actions))
        .collect();
    let actions: Vec<Labelled> = actions
        .iter()
        .map(|action| {
            let name = action
                .name
                .map_or(UNNAMED_ACTION, |name| splitter.evaluator.name(name));
            let location = match action.location {
                Located::Node(node) => {
                    ir.nodes.arena[splitter.evaluator.resolved(node) as usize].range
                }
                Located::Instance(range) => range,
            };
            Labelled {
                expression: action.expression,
                scope: action.place.scope,
                label: splitter.label(action),
                name: name.to_owned(),
                location,
                definition: action.definition,
            }
        })
        .collect();
    Ok(Split {
        actions,
        enabled,
        scopes: splitter.scopes,
        nodes: splitter.nodes,
        effects,
        is_overlapping,
    })
}

/// A part of the specification as TLC processed it, which TLCGet("spec") records: its name and
/// where it is written, or none for TLC's built-in range.
pub struct Described {
    pub name: String,
    pub range: Option<SourceRange>,
}

#[derive(Default)]
pub struct SpecDescription {
    pub inits: Vec<Described>,
    pub temporals: Vec<Described>,
    pub invariants: Vec<Described>,
    pub implied_inits: Vec<Described>,
    pub implied_actions: Vec<Described>,
    pub implied_temporals: Vec<Described>,
    pub variables: Vec<Described>,
    pub action_constraints: Vec<Described>,
    pub constraints: Vec<Described>,
}

/// The IR with TLCGet("spec"), the record of the specification as TLC processed it
/// (`TLCGetSet.TLCGetStringValue`), of the description and TLC's actions, split as
/// [`add_actions`] splits them.
pub fn add_spec(ir: &Ir, description: &SpecDescription) -> Result<Ir, Unsupported> {
    let mut ir = ir.clone();
    let record = {
        let mut evaluator = Evaluator::new(&ir);
        if let Err(error) = evaluator.compute_startup() {
            return Err(Unsupported(format!(
                "TLCGet(\"spec\") of a model whose startup fails: {}",
                error.reason
            )));
        }
        let mut splitter = Splitter {
            effects: None,
            evaluator: &mut evaluator,
            has_effects: false,
            drew_argument: false,
            is_overlapping: false,
            scopes: Vec::new(),
            nodes: Vec::new(),
        };
        let actions = splitter.split_next()?;
        let actions = actions
            .iter()
            .map(|action| splitter.action_record(action))
            .collect::<Result<Vec<_>, _>>()?;
        let evaluator = &*splitter.evaluator;
        let field = |name: &str| evaluator.text_of(name.encode_utf16().collect());
        let fields = [
            ("inits", &description.inits),
            ("temporals", &description.temporals),
            ("invariants", &description.invariants),
            ("impliedinits", &description.implied_inits),
            ("impliedactions", &description.implied_actions),
            ("impliedtemporals", &description.implied_temporals),
            ("variables", &description.variables),
            ("actionconstraints", &description.action_constraints),
            ("constraints", &description.constraints),
        ];
        let mut record = vec![(field("actions"), run(set_of(actions))?)];
        for (name, described) in fields {
            let entries = described
                .iter()
                .map(|described| {
                    let name = text_value(evaluator, &described.name);
                    let location = location_record(evaluator, described.range)?;
                    run(Value::record(vec![
                        (field("name"), name),
                        (field("location"), location),
                    ]))
                })
                .collect::<Result<Vec<_>, Unsupported>>()?;
            record.push((field(name), run(set_of(entries))?));
        }
        run(Value::record(record))?
    };
    let mut writer = Writer::new(&mut ir);
    let value = writer.value(&record)?;
    ir.model.tlc_spec = Some(value);
    Ok(ir)
}

fn text_value(evaluator: &Evaluator<'_>, text: &str) -> Value {
    Value::Str(evaluator.text_of(text.encode_utf16().collect()))
}

// TLC's record of where something is written (`RecordValue(Location)`), its built-in range for
// what has none.
fn location_record(
    evaluator: &Evaluator<'_>,
    range: Option<SourceRange>,
) -> Result<Value, Unsupported> {
    let ir = evaluator.ir;
    let (module, start_line, start_column, end_line, end_column) = match range {
        Some(range) => (
            &*ir.texts[range.module as usize],
            range.start_line,
            range.start_column,
            range.end_line,
            range.end_column,
        ),
        None => ("--TLA+ BUILTINS--", 0, 0, 0, 0),
    };
    let field = |name: &str| evaluator.text_of(name.encode_utf16().collect());
    run(Value::record(vec![
        (field("beginLine"), Value::Int(start_line)),
        (field("beginColumn"), Value::Int(start_column)),
        (field("endLine"), Value::Int(end_line)),
        (field("endColumn"), Value::Int(end_column)),
        (field("module"), text_value(evaluator, module)),
    ]))
}

impl Splitter<'_, '_> {
    fn action_record(&mut self, action: &SplitAction) -> Result<Value, Unsupported> {
        let ir = self.evaluator.ir;
        let name = action
            .name
            .map_or(UNNAMED_ACTION, |name| self.evaluator.name(name))
            .to_owned();
        let range = match action.location {
            Located::Node(node) => ir.nodes.arena[self.evaluator.resolved(node) as usize].range,
            Located::Instance(range) => range,
        };
        let evaluator = &*self.evaluator;
        let field = |name: &str| evaluator.text_of(name.encode_utf16().collect());
        let mut fields = vec![
            (field("name"), text_value(evaluator, &name)),
            (field("location"), location_record(evaluator, range)?),
        ];
        if !action.parameters.is_empty() {
            let params = action
                .definition
                .map(|index| &evaluator.definition(ir.definitions[index as usize]).form);
            let Some(DefinitionForm::Operator(params)) = params else {
                return Err(Unsupported("an action's parameters of no operator".into()));
            };
            // An INSTANCE's copy of a parameter keeps its name.
            let names: Vec<Value> = params
                .iter()
                .map(|param| {
                    let name = evaluator.name(param.name);
                    let name = name.rsplit_once('#').filter(|(_, suffix)| {
                        !suffix.is_empty() && suffix.chars().all(|digit| digit.is_ascii_digit())
                    });
                    text_value(
                        evaluator,
                        name.map_or(evaluator.name(param.name), |(name, _)| name),
                    )
                })
                .collect();
            let context = names
                .iter()
                .zip(&action.parameters)
                .map(|(name, value)| match name {
                    Value::Str(text) => (text.clone(), value.clone()),
                    _ => unreachable!("a parameter's name"),
                })
                .collect();
            fields.push((field("context"), run(Value::record(context))?));
            fields.push((field("parameters"), Value::tuple(names)));
        }
        run(Value::record(fields))
    }

    // The next-state relation split into TLC's actions. One that comes through an INSTANCE with
    // substitutions is one action, named at the INSTANCE.
    fn split_next(&mut self) -> Result<Vec<SplitAction>, Unsupported> {
        let ir = self.evaluator.ir;
        let Some((next, scope)) = next_state_relation(ir) else {
            return Err(Unsupported(
                "TLC's actions of a model without a next-state relation".into(),
            ));
        };
        let context = self.evaluator.scope_context(scope).map_err(|error| {
            Unsupported(format!(
                "TLC's actions of a next-state relation in a scope: {}",
                error.reason
            ))
        })?;
        let place = Place { context, scope };
        match ir.model.next_substitution {
            Some(range) => Ok(vec![SplitAction {
                expression: next,
                place,
                name: None,
                location: Located::Instance(Some(range)),
                definition: None,
                parameters: Vec::new(),
            }]),
            None => self
                .split(next, &place, None, false)
                .map_err(Stop::into_unsupported),
        }
    }

    // `is_caught`: whether an application or an \E being split catches what TLC throws, where
    // it casts the declaration of a name it doesn't look up to a definition, or fails on a
    // literal; outside any, TLC fails as it starts, which the engine follows otherwise.
    fn split(
        &mut self,
        expression: NodeId,
        place: &Place,
        closure: Option<&Closure>,
        is_caught: bool,
    ) -> Result<Vec<SplitAction>, Stop> {
        let whole = || SplitAction {
            expression,
            place: place.clone(),
            name: closure.map(|closure| closure.name),
            location: Located::Node(expression),
            definition: closure.and_then(|closure| closure.definition),
            parameters: closure.map_or_else(Vec::new, |closure| closure.parameters.clone()),
        };
        let ir = self.evaluator.ir;
        match &ir.nodes.arena[expression as usize].kind {
            NodeKind::Reference(target) => {
                return self.split(*target, place, closure, is_caught);
            }
            NodeKind::Let {
                definitions, body, ..
            } => {
                let bound = self.bind_let(definitions, place)?;
                return self.split(*body, &bound, closure, is_caught);
            }
            NodeKind::Label { body, .. } => return self.split(*body, place, closure, is_caught),
            NodeKind::Or(operands) => {
                let mut actions = Vec::new();
                for &operand in operands {
                    match self.split(operand, place, closure, is_caught) {
                        Ok(split) => actions.extend(split),
                        Err(Stop::Thrown(before)) => {
                            actions.extend(before);
                            return Err(Stop::Thrown(actions));
                        }
                        Err(stop) => return Err(stop),
                    }
                }
                return Ok(actions);
            }
            NodeKind::Exists { bounds, body } => {
                let actions = self.split_exists(bounds, *body, place, closure)?;
                return Ok(actions.unwrap_or_else(|| vec![whole()]));
            }
            _ => {}
        }
        let (name, args): (&Name, &[NodeId]) = match &ir.nodes.arena[expression as usize].kind {
            NodeKind::Identifier(name) => (name, &[]),
            NodeKind::Apply { name, args } => (name, args),
            // `getActions` fails on a literal as TLC starts, before it computes a state.
            NodeKind::Number(_)
            | NodeKind::WideNumber(_)
            | NodeKind::Decimal(_)
            | NodeKind::String(_) => {
                if is_caught {
                    return Err(Stop::Thrown(Vec::new()));
                }
                return Err(Unsupported(
                    "a next-state relation TLC fails on as it starts, an action of which is a literal"
                        .into(),
                )
                .into());
            }
            _ => return Ok(vec![whole()]),
        };
        // Composition, ~> and -+-> are SANY builtins even though the IR has no builtin
        // implementation of them. `getActionsAppl` keeps each whole, and `getNextStates` rejects
        // it before its operands.
        if name.resolution == Resolution::None
            && matches!(self.evaluator.name(name.text), "\\cdot" | "~>" | "-+->")
            && args.len() == 2
        {
            return Ok(vec![whole()]);
        }
        if name.is_local {
            // A parameter or a bound name, whose FormalParamNode `getActionsAppl` casts.
            if is_caught && self.is_bound_value(place.scope, name.text) {
                return Err(Stop::Thrown(Vec::new()));
            }
            // An operator a LET defines without parameters, such as one an INSTANCE in the LET
            // copies, splits into its body, named as the LET names it.
            let Some(body) = self
                .get_let_operator(place.scope, name.text)
                .filter(|_| args.is_empty())
            else {
                return Err(
                    Unsupported("TLC's actions through an operator bound locally".into()).into(),
                );
            };
            let applied = SplitAction {
                expression,
                place: place.clone(),
                name: Some(name.text),
                location: Located::Node(expression),
                definition: None,
                parameters: Vec::new(),
            };
            let closure = Closure {
                name: name.text,
                definition: None,
                parameters: Vec::new(),
            };
            // A name an INSTANCE in the LET exports is SANY's copy of the instancee's definition
            // (`Generator.processModuleDefinition`). Where the INSTANCE substitutes something, the
            // copy's body is a `SubstInNode`, which `getActions` keeps as one action, named after
            // the copy and written at the INSTANCE; otherwise the body is the definition's own,
            // which `getActions` splits on, still named after the copy. The IR's name forwards to
            // the copy with the substitutes put in, at the INSTANCE, or to the definition itself,
            // written nowhere.
            let target = self.evaluator.resolved(body);
            if let NodeKind::Identifier(forwarded) = &ir.nodes.arena[target as usize].kind {
                if forwarded.is_local && is_let_instance_copy(self.evaluator.name(forwarded.text)) {
                    return Ok(vec![SplitAction {
                        expression: body,
                        place: place.clone(),
                        name: Some(name.text),
                        location: Located::Node(body),
                        definition: None,
                        parameters: Vec::new(),
                    }]);
                }
                if let Resolution::Definition(index) = forwarded.resolution
                    && !forwarded.is_local
                    && ir.nodes.arena[target as usize].range.is_none()
                {
                    let definition = self.evaluator.definition(ir.definitions[index as usize]);
                    if matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                    {
                        let global = Place {
                            context: Context::default(),
                            scope: None,
                        };
                        let split = self.split(definition.body, &global, Some(&closure), true);
                        return self.catch(split, applied);
                    }
                }
            }
            let split = self.split(body, place, Some(&closure), true);
            return self.catch(split, applied);
        }
        let Resolution::Definition(index) = name.resolution else {
            // A variable's or a constant's declaration, which `getActionsAppl` casts.
            if is_caught
                && matches!(
                    name.resolution,
                    Resolution::Variable(_) | Resolution::Constant(_)
                )
            {
                return Err(Stop::Thrown(Vec::new()));
            }
            return Ok(vec![whole()]);
        };
        let node = ir.definitions[index as usize];
        let definition = self.evaluator.definition(node);
        let DefinitionForm::Operator(params) = &definition.form else {
            return Ok(vec![whole()]);
        };
        if let Some(instance) = ir
            .model
            .instance_actions
            .iter()
            .find(|instance| instance.definition == index)
        {
            return Ok(self.split_instance(expression, args, place, instance)?);
        }
        if params.len() != args.len() {
            return Ok(vec![whole()]);
        }
        let called = ir
            .model
            .instance_names
            .iter()
            .find(|&&(named, _)| named == index)
            .map_or(definition.name, |&(_, name)| name);
        let call = SplitAction {
            expression,
            place: place.clone(),
            name: Some(called),
            location: Located::Node(expression),
            definition: Some(index),
            parameters: Vec::new(),
        };
        if self.is_constant_definition(definition)?
            || args
                .iter()
                .any(|&arg| self.evaluator.can_read(arg, &place.context))
        {
            return Ok(vec![call]);
        }
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            match self.evaluate(arg, &place.context)? {
                Ok(value) => values.push(value),
                Err(_) => return Ok(vec![call]),
            }
        }
        let mut bound = Place {
            context: Context::default(),
            scope: None,
        };
        for (param, value) in params.iter().zip(&values) {
            bound = self.bind(&bound, param.name, value.clone());
        }
        let closure = Closure {
            name: called,
            definition: Some(index),
            parameters: values,
        };
        let body = definition.body;
        let split = self.split(body, &bound, Some(&closure), true);
        self.catch(split, call)
    }

    // `getActionsAppl`'s catch of what the split of an application's body throws: it keeps the
    // actions split before and takes the application whole after them.
    fn catch(
        &mut self,
        split: Result<Vec<SplitAction>, Stop>,
        applied: SplitAction,
    ) -> Result<Vec<SplitAction>, Stop> {
        match split {
            Err(Stop::Thrown(mut before)) => {
                self.is_overlapping |= !before.is_empty();
                before.push(applied);
                Ok(before)
            }
            split => split,
        }
    }

    // `getInstanceActions`: an operator an INSTANCE with substitutions copies is one action, named
    // as the instance exports it, at the INSTANCE, and with the values of constant arguments; or
    // at the application, where an argument isn't constant.
    fn split_instance(
        &mut self,
        expression: NodeId,
        args: &[NodeId],
        place: &Place,
        instance: &InstanceAction,
    ) -> Result<Vec<SplitAction>, Unsupported> {
        let at_instance = |parameters| SplitAction {
            expression,
            place: place.clone(),
            name: Some(instance.name),
            location: Located::Instance(instance.location),
            definition: Some(instance.definition),
            parameters,
        };
        let call = SplitAction {
            location: Located::Node(expression),
            ..at_instance(Vec::new())
        };
        if args
            .iter()
            .any(|&arg| self.evaluator.can_read(arg, &place.context))
        {
            return Ok(vec![call]);
        }
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            match self.evaluate(arg, &place.context)? {
                Ok(value) => values.push(value),
                Err(_) => return Ok(vec![call]),
            }
        }
        Ok(vec![at_instance(values)])
    }

    // The actions of `\E` over constant sets: one set of actions for each binding, in TLC's order,
    // or none where a set can't be evaluated or no binding gives an action.
    fn split_exists(
        &mut self,
        bounds: &[Bound],
        body: NodeId,
        place: &Place,
        closure: Option<&Closure>,
    ) -> Result<Option<Vec<SplitAction>>, Unsupported> {
        let mut sets: Vec<Rc<Vec<Value>>> = Vec::with_capacity(bounds.len());
        for (index, bound) in bounds.iter().enumerate() {
            if index > 0
                && self.evaluator.resolved(bound.set)
                    == self.evaluator.resolved(bounds[index - 1].set)
            {
                sets.push(sets[index - 1].clone());
                continue;
            }
            let Ok(set) = self
                .evaluate_bound(bound.set, &place.context)?
                .and_then(|set| elements(&set))
            else {
                return Ok(None);
            };
            sets.push(set);
        }
        if sets.iter().any(|set| set.is_empty()) {
            return Ok(None);
        }
        let mut actions = Vec::new();
        // The first bound varies fastest, as TLC's ContextEnumerator gives the bindings.
        let mut positions = vec![0; bounds.len()];
        loop {
            // TLC binds the last bound first.
            let mut inner = place.clone();
            for (level, bound) in bounds.iter().enumerate().rev() {
                let element = &sets[level][positions[level]];
                match &bound.pattern {
                    Pattern::Name(name) => inner = self.bind(&inner, *name, element.clone()),
                    Pattern::Tuple(names) => {
                        let Some(tuple) =
                            as_tuple(element).filter(|tuple| tuple.len() == names.len())
                        else {
                            return Ok(None);
                        };
                        for (&name, value) in names.iter().zip(tuple) {
                            inner = self.bind(&inner, name, value.clone());
                        }
                    }
                }
            }
            match self.split(body, &inner, closure, true) {
                Ok(split) => actions.extend(split),
                Err(Stop::Thrown(_)) => return Ok(None),
                Err(Stop::Unsupported(error)) => return Err(error),
            }
            let mut level = 0;
            while level < positions.len() {
                positions[level] += 1;
                if positions[level] < sets[level].len() {
                    break;
                }
                positions[level] = 0;
                level += 1;
            }
            if level == positions.len() {
                break;
            }
        }
        Ok((!actions.is_empty()).then_some(actions))
    }

    // `findActionPositions`: the positions among TLC's actions of the actions an ENABLED <<A>>_v
    // atom's A splits into, each the same expression with the same bindings as one of them and in
    // TLC's order, or unknown. ENABLED is then true of a state where a step the search took through
    // one of them changes v, which holds only where the search keeps every step those actions
    // take: TLC's ENABLED ignores a CONSTRAINT or ACTION_CONSTRAINT, which drops steps
    // (`ModelChecker.java`'s `isInModel` and `isInActions`), and a VIEW or SYMMETRY leaves the
    // step at a state the search saw before, not the one A takes it to. Where A or the next-state
    // relation may have an effect, such as printing, TLC shows it as it runs A, so A runs.
    fn find_enabled_actions(
        &mut self,
        atom: &tla_ir::Atom,
        actions: &[SplitAction],
    ) -> EnabledActions {
        let ir = self.evaluator.ir;
        let model = &ir.model;
        let NodeKind::AngleAction { action, .. } =
            &ir.nodes.arena[self.evaluator.resolved(atom.expression) as usize].kind
        else {
            return EnabledActions::Unknown;
        };
        let is_kept = model.constraints.is_empty()
            && model.action_constraints.is_empty()
            && model.view.is_none()
            && model.startup.symmetry.is_none()
            && model
                .next
                .is_none_or(|next| !may_have_effect(self.evaluator, next, &mut HashSet::new()))
            && !may_have_effect(self.evaluator, atom.expression, &mut HashSet::new());
        if !is_kept {
            return EnabledActions::Unknown;
        }
        let Ok(context) = self.evaluator.scope_context(atom.scope) else {
            return EnabledActions::Unknown;
        };
        let place = Place {
            context,
            scope: atom.scope,
        };
        let Some(splits) = self
            .split(*action, &place, None, false)
            .ok()
            .filter(|splits| !splits.is_empty())
        else {
            return EnabledActions::Unknown;
        };
        let mut positions: Vec<i32> = Vec::with_capacity(splits.len());
        for split in &splits {
            let start = positions.last().map_or(0, |&last| last as usize + 1);
            let found = (start..actions.len()).find(|&position| {
                actions[position].expression == split.expression
                    && self.is_same_scope(actions[position].place.scope, split.place.scope)
            });
            let Some(position) = found else {
                return EnabledActions::Unknown;
            };
            positions.push(position as i32);
        }
        if positions.len() == actions.len() {
            EnabledActions::All
        } else {
            EnabledActions::Some(positions)
        }
    }

    fn is_same_scope(&self, scope: Option<Index>, other: Option<Index>) -> bool {
        if scope == other {
            return true;
        }
        let own = self.evaluator.ir.scopes.len();
        let added = |scope: Option<Index>| {
            scope
                .and_then(|index| (index as usize).checked_sub(own))
                .map(|index| &self.scopes[index])
        };
        match (added(scope), added(other)) {
            (
                Some((parent, name, Added::Value(value))),
                Some((other_parent, other_name, Added::Value(other_value))),
            ) => {
                name == other_name
                    && is_same(value, other_value)
                    && self.is_same_scope(*parent, *other_parent)
            }
            _ => false,
        }
    }

    fn bind(&mut self, place: &Place, name: TextId, value: Value) -> Place {
        let index = (self.evaluator.ir.scopes.len() + self.scopes.len()) as Index;
        self.scopes
            .push((place.scope, name, Added::Value(value.clone())));
        Place {
            context: place.context.bind_value(name, value),
            scope: Some(index),
        }
    }

    fn bind_let(&mut self, definitions: &[NodeId], place: &Place) -> Result<Place, Unsupported> {
        let context = self
            .evaluator
            .bind_let(definitions, &place.context)
            .map_err(|error| {
                Unsupported(format!("TLC's actions through a LET: {}", error.reason))
            })?;
        // `getActions` doesn't add a LET's definitions to TLC's `Context`.
        context.mark_walked(&place.context);
        let ir = self.evaluator.ir;
        let mut scope = place.scope;
        for &node in definitions {
            let index = (ir.scopes.len() + self.scopes.len()) as Index;
            let definition = self.evaluator.definition(node);
            let binding = match &definition.form {
                DefinitionForm::Function(bounds) => {
                    let written = &ir.nodes.arena[node as usize];
                    let construction = (ir.nodes.arena.len() + self.nodes.len()) as NodeId;
                    self.nodes.push(Node {
                        line: written.line,
                        column: written.column,
                        range: written.range,
                        kind: NodeKind::FunctionConstruction {
                            is_recursive: true,
                            bounds: bounds.clone(),
                            body: definition.body,
                        },
                    });
                    ScopeBinding::Thunk {
                        expression: construction,
                        scope: Some(index),
                    }
                }
                DefinitionForm::Operator(params) if !params.is_empty() => ScopeBinding::Closure {
                    name: definition.name,
                    params: params.clone(),
                    body: definition.body,
                    scope: Some(index),
                },
                DefinitionForm::Operator(_) => ScopeBinding::Thunk {
                    expression: definition.body,
                    scope: Some(index),
                },
            };
            self.scopes
                .push((scope, definition.name, Added::Binding(binding)));
            scope = Some(index);
        }
        Ok(Place { context, scope })
    }

    fn is_bound_value(&self, scope: Option<Index>, name: TextId) -> bool {
        let own = self.evaluator.ir.scopes.len();
        let mut scope = scope;
        while let Some(index) = scope.and_then(|index| (index as usize).checked_sub(own)) {
            let (parent, bound, added) = &self.scopes[index];
            if *bound == name {
                return matches!(added, Added::Value(_));
            }
            scope = *parent;
        }
        false
    }

    fn get_let_operator(&self, scope: Option<Index>, name: TextId) -> Option<NodeId> {
        let own = self.evaluator.ir.scopes.len();
        let mut scope = scope;
        while let Some(index) = scope.and_then(|index| (index as usize).checked_sub(own)) {
            let (parent, bound, added) = &self.scopes[index];
            if *bound == name {
                return match added {
                    Added::Binding(ScopeBinding::Thunk { expression, .. }) => Some(*expression),
                    _ => None,
                };
            }
            scope = *parent;
        }
        None
    }

    // `isConstantDefinition`: a definition of constant level without parameters whose body isn't a
    // literal and evaluates, which TLC computed when it started and takes as one action.
    fn is_constant_definition(&mut self, definition: &Definition) -> Result<bool, Unsupported> {
        let DefinitionForm::Operator(params) = &definition.form else {
            return Ok(false);
        };
        Ok(params.is_empty()
            && !matches!(
                self.evaluator.ir.nodes.arena[definition.body as usize].kind,
                NodeKind::Number(_) | NodeKind::String(_)
            )
            && !self
                .evaluator
                .can_read(definition.body, &Context::default())
            && self
                .evaluator
                .evaluate(definition.body, &Context::default())
                .is_ok())
    }

    fn evaluate_bound(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Result<Evaluated<Value>, Unsupported> {
        use tla_values::random::JavaRandom;
        let evaluator = &mut self.evaluator;
        let generator = self.effects.as_ref().map_or_else(
            || JavaRandom::seeded(evaluator.ir.model.random_seed),
            |effects| JavaRandom::from_state(effects.random_after),
        );
        let random = evaluator.random.replace(generator);
        let printed = evaluator.printed.len();
        let reads = evaluator.varying_tlc_gets;
        let writes = evaluator.register_writes;
        evaluator.is_splitting_bound = true;
        let value = evaluator.evaluate(node, context);
        evaluator.is_splitting_bound = false;
        let after = std::mem::replace(&mut evaluator.random, random)
            .expect("the bound's generator")
            .state();
        let had_effects = evaluator.printed.len() != printed || after != generator.state();
        let wrote = evaluator.register_writes != writes;
        if evaluator.varying_tlc_gets != reads
            || wrote && !evaluator.registers.properties.is_empty()
        {
            return Err(Unsupported(SPLIT_BOUND_EFFECTS.into()));
        }
        if (had_effects || wrote) && value.as_ref().is_err_and(|error| error.message.is_none()) {
            return Err(Unsupported(SPLIT_BOUND_EFFECTS.into()));
        }
        if had_effects || wrote && value.is_ok() {
            self.has_effects = true;
            let Some(effects) = &mut self.effects else {
                return Err(Unsupported(SPLIT_BOUND_EFFECTS.into()));
            };
            for event in evaluator.printed.drain(printed..) {
                match event {
                    crate::OutputEvent::Print(values) => {
                        effects.printed.push(crate::format_print(&values))
                    }
                    crate::OutputEvent::Warning(_) => {
                        return Err(Unsupported(SPLIT_BOUND_EFFECTS.into()));
                    }
                }
            }
            effects.random_after = after;
        }
        Ok(value)
    }

    fn evaluate(
        &mut self,
        node: NodeId,
        context: &Context,
    ) -> Result<Evaluated<Value>, Unsupported> {
        let ir = self.evaluator.ir;
        if ir.model.startup.drawn_action_argument.is_some_and(|range| {
            ir.nodes.arena[self.evaluator.resolved(node) as usize].range == Some(range)
        }) {
            if self.drew_argument {
                return Err(Unsupported(
                    "a drawn action argument reached twice during the split".into(),
                ));
            }
            let value = self.evaluate_bound(node, context)?;
            if value.is_err() {
                return Err(Unsupported(
                    "an action argument that failed to draw at startup".into(),
                ));
            }
            self.drew_argument = true;
            self.has_effects = true;
            return Ok(value);
        }
        if may_have_effect(self.evaluator, node, &mut HashSet::new()) {
            return Err(Unsupported(SPLIT_EFFECTS.into()));
        }
        Ok(self.evaluator.evaluate(node, context))
    }

    // `getActionLabel`: the action's name, the values of its parameters but in TLC 1.7.4, and its
    // location.
    fn label(&mut self, action: &SplitAction) -> String {
        // TLC names an action of no operator `Action`.
        let name = action
            .name
            .map_or("Action", |name| self.evaluator.name(name));
        let parameters = if action.parameters.is_empty() || self.evaluator.is_174() {
            String::new()
        } else {
            let values: Vec<String> = action.parameters.iter().map(format_value).collect();
            format!("({})", values.join(","))
        };
        let location = match action.location {
            Located::Node(node) => self.evaluator.describe_range(node),
            Located::Instance(range) => describe_instance(self.evaluator, range),
        };
        format!("{name}{parameters} {location}")
    }
}

const UNNAMED_ACTION: &str = "UnnamedAction";

// Where an INSTANCE is written, as TLC's messages say it, or TLC's built-in range for one the IR
// has none of.
fn describe_instance(evaluator: &Evaluator<'_>, range: Option<SourceRange>) -> String {
    match range {
        Some(range) => format!(
            "line {}, col {} to line {}, col {} of module {}",
            range.start_line,
            range.start_column,
            range.end_line,
            range.end_column,
            evaluator.name(range.module)
        ),
        None => "line 0, col 0 to line 0, col 0 of module --TLA+ BUILTINS--".to_owned(),
    }
}

fn next_state_relation(ir: &Ir) -> Option<(NodeId, Option<Index>)> {
    let model = &ir.model;
    let next = model.next?;
    let NodeKind::Identifier(name) = &ir.nodes.arena[next as usize].kind else {
        return Some((next, model.scope));
    };
    let mut scope = model.scope;
    while let Some(index) = scope.filter(|_| name.is_local) {
        let entry = &ir.scopes[index as usize];
        if entry.name == name.text {
            return Some(match entry.binding {
                ScopeBinding::Thunk { expression, scope } => (expression, scope),
                _ => (next, model.scope),
            });
        }
        scope = entry.parent;
    }
    Some((next, model.scope))
}

pub(crate) fn may_have_effect(
    evaluator: &Evaluator<'_>,
    node: NodeId,
    seen: &mut HashSet<NodeId>,
) -> bool {
    if !seen.insert(node) {
        return false;
    }
    let ir = evaluator.ir;
    let kind = &ir.nodes.arena[node as usize].kind;
    let named = match kind {
        NodeKind::Reference(target) => return may_have_effect(evaluator, *target, seen),
        NodeKind::Identifier(name) | NodeKind::Apply { name, .. } if !name.is_local => {
            match name.resolution {
                Resolution::Builtin(index) => {
                    let builtin = &ir.builtins[index as usize];
                    builtin.flags & Builtin::STATE_LEVEL != 0
                        || matches!(
                            &*ir.texts[builtin.name as usize],
                            "Print"
                                | "PrintT"
                                | "Assert"
                                | "AssertEq"
                                | "JavaTime"
                                | "RandomElement"
                                | "RandomSubset"
                                | "RandomSetOfSubsets"
                                | "RandomSubsetSet"
                                | "TestRandomSetOfSubsets"
                                | "TLCGet"
                                | "TLCGetOrDefault"
                                | "TLCGetAndSet"
                                | "TLCSet"
                                | "_Track"
                        )
                }
                Resolution::Definition(index) => {
                    let node = ir.definitions[index as usize];
                    let definition = evaluator.definition(node);
                    let is_evaluated_once = matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                        && !evaluator.can_read(definition.body, &Context::default());
                    !is_evaluated_once && may_have_effect(evaluator, node, seen)
                }
                _ => false,
            }
        }
        _ => false,
    };
    named
        || kind
            .children()
            .into_iter()
            .any(|child| may_have_effect(evaluator, child, seen))
}

struct Writer<'i> {
    ir: &'i mut Ir,
    texts: HashMap<String, TextId>,
    strings: HashMap<TextId, u32>,
}

impl<'i> Writer<'i> {
    fn new(ir: &'i mut Ir) -> Writer<'i> {
        let texts = ir
            .texts
            .iter()
            .enumerate()
            .map(|(index, text)| (text.to_string(), index as TextId))
            .collect();
        let strings = ir
            .values
            .strings
            .iter()
            .enumerate()
            .map(|(index, &text)| (text, index as u32))
            .collect();
        Writer { ir, texts, strings }
    }

    fn text(&mut self, text: &str) -> TextId {
        if let Some(&id) = self.texts.get(text) {
            return id;
        }
        let id = self.ir.texts.len() as TextId;
        self.ir.texts.push(text.into());
        self.texts.insert(text.to_owned(), id);
        id
    }

    fn string(&mut self, units: &[u16]) -> u32 {
        let text = self.text(&String::from_utf16_lossy(units));
        if let Some(&index) = self.strings.get(&text) {
            return index;
        }
        let index = self.ir.values.strings.len() as u32;
        self.ir.values.strings.push(text);
        self.strings.insert(text, index);
        index
    }

    fn value(&mut self, value: &Value) -> Result<u32, Unsupported> {
        let encoded = self.encode(value)?;
        self.ir.values.list.push(encoded);
        Ok(self.ir.values.list.len() as u32 - 1)
    }

    fn encode(&mut self, value: &Value) -> Result<tla_ir::Value, Unsupported> {
        let class = |class: Class| match class {
            Class::Plain => 0,
            Class::Lambda => 1,
            Class::Tuple => 2,
            Class::Record => 3,
        };
        Ok(match value {
            Value::Null => return Err(Unsupported("a null literal in an encoded value".into())),
            Value::Bool(value) => tla_ir::Value::Bool(*value),
            Value::Int(value) => tla_ir::Value::Int(*value),
            Value::Str(text) => tla_ir::Value::String(self.string(&text.units)),
            Value::Model(text) => tla_ir::Value::ModelValue(self.string(&text.units)),
            Value::Set(_) | Value::Interval(..) => {
                let elements = elements(value).map_err(|error| Unsupported(error.reason))?;
                tla_ir::Value::Set(
                    elements
                        .iter()
                        .map(|element| self.encode(element))
                        .collect::<Result<_, _>>()?,
                )
            }
            Value::Unsorted(_) => return Err(Unsupported("a set TLC leaves unnormalized".into())),
            Value::Lambda(_) => {
                return Err(Unsupported(
                    "a function over a set TLC doesn't enumerate".into(),
                ));
            }
            Value::Function(function) => {
                let range = function
                    .range
                    .iter()
                    .map(|element| self.encode(element))
                    .collect::<Result<_, _>>()?;
                match function.interval {
                    Some((low, _)) => tla_ir::Value::IntervalFunction {
                        class: class(function.class.get()),
                        low,
                        range,
                    },
                    None => tla_ir::Value::Function {
                        class: class(function.class.get()),
                        domain: function
                            .domain
                            .iter()
                            .map(|element| self.encode(element))
                            .collect::<Result<_, _>>()?,
                        range,
                    },
                }
            }
            Value::Lazy(_) => {
                return Err(Unsupported(
                    "an action's parameter TLC keeps as a lazy set".into(),
                ));
            }
        })
    }
}

fn is_let_instance_copy(name: &str) -> bool {
    name.split_once('@')
        .and_then(|(_, module)| module.rsplit_once('#'))
        .is_some_and(|(_, number)| {
            number.split_once('.').is_some_and(|(copy, definition)| {
                [copy, definition].iter().all(|digits| {
                    !digits.is_empty() && digits.chars().all(|digit| digit.is_ascii_digit())
                })
            })
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn golden_irs(directory: &std::path::Path, found: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(directory).expect("the golden IRs") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                golden_irs(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "ir") {
                found.push(path);
            }
        }
    }

    fn describe(split: &Result<Split, Unsupported>) -> String {
        let split = match split {
            Ok(split) => split,
            Err(error) => return error.0.clone(),
        };
        let actions: Vec<_> = split
            .actions
            .iter()
            .map(|action| (action.expression, action.scope, &action.label, &action.name))
            .collect();
        format!(
            "{actions:?} {:?} {:?} {} {}",
            split.enabled,
            split.effects,
            split.scopes.len(),
            split.is_overlapping
        )
    }

    // Marks each startup definition as one that may only warn, as if its EXCEPTs were what the
    // startup computes it for, wherever it has no other effect.
    fn mark_startup(ir: &mut Ir) {
        let evaluator = Evaluator::new(ir);
        let constant: Vec<Index> = (0..ir.definitions.len() as Index)
            .filter(|&index| {
                let node = ir.definitions[index as usize];
                let definition = evaluator.definition(node);
                matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty())
                    && !evaluator.can_read(node, &Context::default())
                    && !may_have_effect(&evaluator, node, &mut HashSet::new())
            })
            .collect();
        drop(evaluator);
        for &index in &constant {
            let node = ir.definitions[index as usize];
            if let NodeKind::Definition(definition) = &mut ir.nodes.arena[node as usize].kind {
                definition.flags |= Definition::STARTUP_WARNING_ONLY;
            }
        }
        ir.model.startup.definitions = constant;
    }

    #[test]
    fn splits_alike_without_the_startup_definitions_it_does_not_read() {
        let directory =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/conformance/ir");
        let mut paths = Vec::new();
        golden_irs(&directory, &mut paths);
        let (mut skipped_some, mut read_some) = (0, 0);
        for path in &paths {
            let mut ir = tla_ir::decode(&std::fs::read(path).expect("a golden IR"))
                .expect("an IR that decodes");
            mark_startup(&mut ir);
            tla_values::on_nesting_stack(|| {
                let unread = unread_startup(&ir);
                skipped_some += usize::from(!unread.is_empty());
                read_some += usize::from(unread.len() < ir.model.startup.definitions.len());
                let (split, is_skipped_read) = split_actions(&ir, unread);
                assert!(!is_skipped_read, "{}", path.display());
                let (whole, _) = split_actions(&ir, HashSet::new());
                assert_eq!(describe(&split), describe(&whole), "{}", path.display());
            });
        }
        assert!(
            skipped_some > 10 && read_some > 10,
            "{skipped_some} {read_some}"
        );
    }
}
