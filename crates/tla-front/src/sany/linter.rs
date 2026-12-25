//! A port of SANY's `tla2sany.linter.Linter`, which warns about a record field named like a
//! definition or declaration of the module.

use std::rc::Rc;

use crate::errors::SanyError;
use crate::hash::{FastMap, FastSet};
use crate::sany::nodes::{Graph, MessageLocation, NodeId, NodeKind, format_sany_location};
use crate::sany::{Result, not_yet};

fn get_children(graph: &Graph, node: NodeId) -> Vec<NodeId> {
    match &graph.node(node).kind {
        NodeKind::OpAppl(node) => node
            .ranges
            .iter()
            .copied()
            .chain(node.operands.iter().flatten().copied())
            .collect(),
        NodeKind::OpDef(node) => node.body.into_iter().collect(),
        NodeKind::ThmOrAssumpDef(node) => vec![node.body],
        NodeKind::Label(node) => vec![node.body],
        NodeKind::LetIn(node) => node
            .op_defs
            .iter()
            .chain(&node.instances)
            .copied()
            .chain([node.body])
            .collect(),
        NodeKind::SubstIn(node) => [node.body]
            .into_iter()
            .chain(node.substs.iter().map(|subst| subst.expr))
            .collect(),
        NodeKind::Instance(node) => node.substs.iter().map(|subst| subst.expr).collect(),
        NodeKind::AssumeProve(node) => node
            .assumptions
            .iter()
            .copied()
            .chain([node.goal])
            .collect(),
        NodeKind::NewSymb { set, .. } => set.iter().copied().collect(),
        NodeKind::Assume { body, .. } => vec![*body],
        NodeKind::Theorem(node) => [node.body].into_iter().chain(node.proof).collect(),
        NodeKind::DefStep { defs, .. } => defs.clone(),
        NodeKind::LeafProof(node) => node.facts.clone(),
        NodeKind::NonLeafProof(node) => node.steps.clone(),
        NodeKind::UseOrHide(node) => node.facts.clone(),
        NodeKind::FormalParam(_)
        | NodeKind::OpDecl(_)
        | NodeKind::Module(_)
        | NodeKind::Numeral { .. }
        | NodeKind::String { .. }
        | NodeKind::Decimal(_)
        | NodeKind::OpArg { .. }
        | NodeKind::At { .. } => Vec::new(),
    }
}

const SET_OPERATORS: &[(&str, &str)] =
    &[("Integers", "Int"), ("Naturals", "Nat"), ("Reals", "Reals")];

struct Walk<'a> {
    graph: &'a Graph,
    found: bool,
    /// The definitions being walked: SANY's walk of a definition that applies itself never ends.
    walking: Vec<NodeId>,
    unfound: FastSet<NodeId>,
}

impl Walk<'_> {
    fn walk(&mut self, node: NodeId) -> Result<()> {
        self.pre_visit(node)?;
        for child in get_children(self.graph, node) {
            if self.found {
                continue;
            }
            self.walk(child)?;
        }
        Ok(())
    }

    fn pre_visit(&mut self, node: NodeId) -> Result<()> {
        let NodeKind::OpAppl(application) = &self.graph.node(node).kind else {
            return Ok(());
        };
        let operator = application.operator;
        match &self.graph.node(operator).kind {
            NodeKind::OpDecl(_) | NodeKind::FormalParam(_) => self.found = true,
            NodeKind::OpDef(definition) => {
                if &*definition.name == "BOOLEAN" {
                    self.found = true;
                    return Ok(());
                }
                let module = definition
                    .module
                    .and_then(|module| self.graph.node(module).symbol_name());
                if module
                    .is_some_and(|module| SET_OPERATORS.contains(&(&**module, &*definition.name)))
                {
                    self.found = true;
                    return Ok(());
                }
                if self.unfound.contains(&operator) {
                    return Ok(());
                }
                if self.walking.contains(&operator) {
                    return not_yet("SANY's linter following a definition that applies itself");
                }
                self.walking.push(operator);
                self.walk(operator)?;
                self.walking.pop();
                if !self.found {
                    self.unfound.insert(operator);
                }
            }
            _ => {}
        }
        Ok(())
    }
}

fn is_built_from_declarations(graph: &Graph, expression: NodeId) -> Result<bool> {
    let mut walk = Walk {
        graph,
        found: false,
        walking: Vec::new(),
        unfound: FastSet::default(),
    };
    walk.walk(expression)?;
    Ok(walk.found)
}

fn get_field_pairs(graph: &Graph, record: NodeId) -> Vec<NodeId> {
    match &graph.node(record).kind {
        NodeKind::OpAppl(record) => record
            .operands
            .iter()
            .flatten()
            .copied()
            .filter(|&pair| matches!(graph.node(pair).kind, NodeKind::OpAppl(_)))
            .collect(),
        _ => Vec::new(),
    }
}

fn get_pair_operands(graph: &Graph, pair: NodeId) -> (Option<NodeId>, Option<NodeId>) {
    match &graph.node(pair).kind {
        NodeKind::OpAppl(pair) => (
            pair.operands.first().copied().flatten(),
            pair.operands.get(1).copied().flatten(),
        ),
        _ => (None, None),
    }
}

fn get_field_name(graph: &Graph, pair: NodeId) -> Option<NodeId> {
    get_pair_operands(graph, pair)
        .0
        .filter(|&name| matches!(graph.node(name).kind, NodeKind::String { .. }))
}

fn get_string(graph: &Graph, node: Option<NodeId>) -> Option<&str> {
    match &graph.node(node?).kind {
        NodeKind::String { value, .. } => Some(value),
        _ => None,
    }
}

/// A record constructor's fields.
struct Record<'a> {
    node: NodeId,
    pairs: Vec<NodeId>,
    names: Vec<Option<&'a str>>,
    /// Its names in order, where each is a string and none repeats: SANY compares domains by how
    /// many fields they have and whether each of one's names is in the other, which only between
    /// such records is an equivalence.
    domain: Option<Rc<[&'a str]>>,
}

impl<'a> Record<'a> {
    fn new(graph: &'a Graph, node: NodeId) -> Self {
        let pairs = get_field_pairs(graph, node);
        let names: Vec<Option<&str>> = pairs
            .iter()
            .map(|&pair| get_string(graph, get_field_name(graph, pair)))
            .collect();
        let domain = names.iter().copied().collect::<Option<Vec<&str>>>();
        let domain = domain.and_then(|mut names| {
            names.sort_unstable();
            let is_distinct = names.windows(2).all(|pair| pair[0] != pair[1]);
            is_distinct.then(|| Rc::from(names))
        });
        Self {
            node,
            pairs,
            names,
            domain,
        }
    }

    fn is_same_domain(&self, other: &Record) -> bool {
        if let (Some(domain), Some(other)) = (&self.domain, &other.domain) {
            return domain == other;
        }
        self.node == other.node
            || self.names.len() == other.names.len()
                && self.names.iter().all(|name| other.names.contains(name))
    }
}

/// The records whose fields may exempt a record, and what is known of them.
struct Exemptions<'a> {
    graph: &'a Graph,
    records: Vec<Record<'a>>,
    values: FastMap<NodeId, bool>,
    domains: FastMap<Rc<[&'a str]>, bool>,
}

impl Exemptions<'_> {
    fn is_pair_exempt(&mut self, pair: NodeId) -> Result<bool> {
        let Some(value) = get_pair_operands(self.graph, pair).1 else {
            return Ok(false);
        };
        if let Some(&is_exempt) = self.values.get(&value) {
            return Ok(is_exempt);
        }
        let is_exempt = is_built_from_declarations(self.graph, value)?;
        self.values.insert(value, is_exempt);
        Ok(is_exempt)
    }

    /// Whether a field of a record with the same domain as the one at `index` exempts it.
    fn is_domain_exempt(&mut self, index: usize) -> Result<bool> {
        let domain = self.records[index].domain.clone();
        if let Some(&is_exempt) = domain.as_ref().and_then(|domain| self.domains.get(domain)) {
            return Ok(is_exempt);
        }
        let mut is_exempt = false;
        'records: for other in 0..self.records.len() {
            if !self.records[other].is_same_domain(&self.records[index]) {
                continue;
            }
            for position in 0..self.records[other].pairs.len() {
                if self.is_pair_exempt(self.records[other].pairs[position])? {
                    is_exempt = true;
                    break 'records;
                }
            }
        }
        if let Some(domain) = domain {
            self.domains.insert(domain, is_exempt);
        }
        Ok(is_exempt)
    }
}

fn get_extended_modules(graph: &Graph, module: NodeId, found: &mut Vec<NodeId>) {
    let NodeKind::Module(node) = &graph.node(module).kind else {
        return;
    };
    for &extendee in &node.extendees {
        if found.contains(&extendee) {
            continue;
        }
        found.push(extendee);
        get_extended_modules(graph, extendee, found);
    }
}

fn get_records(graph: &Graph, module: NodeId) -> &[NodeId] {
    match &graph.node(module).kind {
        NodeKind::Module(node) => &node.records,
        _ => &[],
    }
}

/// `Linter.lintRecords`: the warnings for the records of a module.
pub fn lint_sany_module(graph: &Graph, module: NodeId) -> Result<Vec<SanyError>> {
    let NodeKind::Module(node) = &graph.node(module).kind else {
        return Ok(Vec::new());
    };
    let is_clashing = |pair| {
        get_string(graph, get_field_name(graph, pair))
            .is_some_and(|name| node.context.get_symbol(name).is_some())
    };
    let mut fields = node
        .records
        .iter()
        .flat_map(|&record| get_field_pairs(graph, record));
    if !fields.any(is_clashing) {
        return Ok(Vec::new());
    }
    let mut extended = Vec::new();
    get_extended_modules(graph, module, &mut extended);
    let mut exemptions = Exemptions {
        graph,
        records: extended
            .iter()
            .flat_map(|&extended| get_records(graph, extended))
            .chain(&node.records)
            .map(|&record| Record::new(graph, record))
            .collect(),
        values: FastMap::default(),
        domains: FastMap::default(),
    };
    let first_own = exemptions.records.len() - node.records.len();
    let mut warnings = Vec::new();
    for index in first_own..exemptions.records.len() {
        let pairs = exemptions.records[index].pairs.clone();
        for &pair in &pairs {
            let Some(name) = get_field_name(graph, pair) else {
                continue;
            };
            let NodeKind::String { value, location } = &graph.node(name).kind else {
                continue;
            };
            let Some(symbol) = node.context.get_symbol(value) else {
                continue;
            };
            // SANY checks the field's value, the record's fields and the fields of every record
            // with the same domain, which includes the record itself.
            let mut is_exempt = false;
            for &other in [pair].iter().chain(&pairs) {
                if exemptions.is_pair_exempt(other)? {
                    is_exempt = true;
                    break;
                }
            }
            if is_exempt || exemptions.is_domain_exempt(index)? {
                continue;
            }
            let Some(located) = graph.node(symbol).location() else {
                return not_yet("a field named like a symbol without a location");
            };
            let located = format_sany_location(&MessageLocation::At(located.clone()));
            warnings.push(SanyError {
                location: format_sany_location(&MessageLocation::At(location.clone())),
                message: format!(
                    "The field name \"{value}\" in the record constructor is identical to the existing definition or declaration\nnamed {value}, located at {located}.\nThe field in the record will not take the value of the {value} definition or declaration.\nIn TLA+, field names in records are strings, regardless of any similarly named declarations or definitions.\nTherefore, DOMAIN [{value} |-> ...] = {{\"{value}\"}} holds true."
                ),
            });
        }
    }
    Ok(warnings)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sany::generator::{GenerationOptions, generate_sany_specification};

    fn is_same_domain(graph: &Graph, record: NodeId, other: NodeId) -> bool {
        let names = |record| -> Vec<Option<&str>> {
            get_field_pairs(graph, record)
                .iter()
                .map(|&pair| get_string(graph, get_field_name(graph, pair)))
                .collect()
        };
        let (names, others) = (names(record), names(other));
        record == other
            || names.len() == others.len() && names.iter().all(|name| others.contains(name))
    }

    /// The fields to warn of, found as SANY finds them, field by field and record by record.
    fn lint_as_sany(graph: &Graph, module: NodeId) -> Result<Vec<String>> {
        let NodeKind::Module(node) = &graph.node(module).kind else {
            unreachable!();
        };
        let mut extended = Vec::new();
        get_extended_modules(graph, module, &mut extended);
        extended.push(module);
        let all_records: Vec<NodeId> = extended
            .iter()
            .flat_map(|&module| get_records(graph, module))
            .copied()
            .collect();
        let mut fields = Vec::new();
        for &record in &node.records {
            let pairs = get_field_pairs(graph, record);
            'fields: for &pair in &pairs {
                let name = get_field_name(graph, pair);
                let Some(name) = get_string(graph, name) else {
                    continue;
                };
                if node.context.get_symbol(name).is_none() {
                    continue;
                }
                let of_domain = all_records
                    .iter()
                    .filter(|&&other| is_same_domain(graph, other, record))
                    .flat_map(|&other| get_field_pairs(graph, other));
                for other in [pair].into_iter().chain(pairs.clone()).chain(of_domain) {
                    if let Some(value) = get_pair_operands(graph, other).1
                        && is_built_from_declarations(graph, value)?
                    {
                        continue 'fields;
                    }
                }
                fields.push(name.to_owned());
            }
        }
        Ok(fields)
    }

    #[test]
    fn warns_of_the_fields_that_a_scan_of_every_record_for_each_field_warns_of() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut draw = |count: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state >> 33).unwrap() % count
        };
        let names = ["x", "y", "D", "free", "other"];
        let values = ["1", "1", "2", "\"s\"", "D", "x", "BOOLEAN", "R(1)", "P(2)"];
        let (mut warned, mut failed) = (0, 0);
        for _ in 0..1500 {
            let value_count = [4, 5, 7, values.len()][draw(4)];
            let mut write_records = |prefix: &str| -> String {
                (0..draw(6))
                    .map(|index| {
                        let fields: Vec<String> = (0..1 + draw(3))
                            .map(|_| {
                                let (name, value) =
                                    (names[draw(names.len())], values[draw(value_count)]);
                                format!("{name} |-> {value}")
                            })
                            .collect();
                        format!("{prefix}{index} == [{}]\n", fields.join(", "))
                    })
                    .collect()
            };
            let base = format!(
                "---- MODULE Base ----\nVARIABLES x, y\nD == 3\nP(n) == n\nRECURSIVE R(_)\nR(n) == R(n)\n{}====\n",
                write_records("b")
            );
            let source = format!(
                "---- MODULE M ----\nEXTENDS Base\n{}====\n",
                write_records("m")
            );
            let specification = generate_sany_specification(
                &source,
                &|name| (name == "Base").then(|| base.clone()),
                &GenerationOptions {
                    root_file_name: None,
                    root_file_path: None,
                    root_extendees: None,
                    on_module: None,
                },
            )
            .unwrap_or_else(|_| panic!("{base}{source}"));
            let graph = &specification.graph;
            for &module in &specification.modules {
                let expected = lint_as_sany(graph, module);
                let found = lint_sany_module(graph, module);
                assert_eq!(found.is_err(), expected.is_err(), "{base}{source}");
                failed += usize::from(expected.is_err());
                let (Ok(found), Ok(expected)) = (found, expected) else {
                    continue;
                };
                warned += expected.len();
                assert_eq!(found.len(), expected.len(), "{base}{source}");
                for (warning, name) in found.iter().zip(expected) {
                    let start = format!("The field name \"{name}\"");
                    assert!(warning.message.starts_with(&start), "{base}{source}");
                }
            }
        }
        assert!(warned > 500 && failed > 50, "{warned} {failed}");
    }
}
