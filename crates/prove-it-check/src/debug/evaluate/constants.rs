//! Constant operators that TLC's SpecProcessor evaluates even when no model expression uses them.

use std::collections::HashSet;

use super::{Sources, variable};

use tla_dap::Variable;
use tla_engine::compile::{Compiler, Options, Root};
use tla_engine::machine::Machine;
use tla_engine::search::JsonFiles;
use tla_front::model::{
    ClassOrigin, JavaProfile, ModelOptions, ModelOrigin, ModelSources, ParentRuntime,
    debugger_constant_names, lower_front_ranking_with_origin,
};
use tla_values::Store;

impl Sources {
    pub(crate) fn constant_values(&self, known: &[Variable]) -> Vec<Variable> {
        let Some(module) = self.path.file_stem().and_then(|s| s.to_str()) else {
            return Vec::new();
        };
        let sources = ModelSources {
            source: &self.source,
            load_module: &|name| self.modules.get(name).map(|(_, text)| text.clone()),
            load_class: &|_| None,
        };
        let mut names: HashSet<_> = debugger_constant_names(&sources, &self.config, module)
            .into_iter()
            .collect();
        for variable in known {
            names.remove(&variable.name);
        }
        if names.is_empty() {
            return Vec::new();
        }
        let config = format!("{}\nPOSTCONDITION {}\n", self.config, {
            let mut names: Vec<_> = names.iter().map(String::as_str).collect();
            names.sort_unstable();
            names.join(" ")
        });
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
        let Ok(model) = lower_front_ranking_with_origin(
            &sources,
            &config,
            &options,
            &|_, _, _| Vec::new(),
            Some(&origin),
        ) else {
            return Vec::new();
        };
        let Ok(ir) = tla_ir::decode(&model.ir) else {
            return Vec::new();
        };
        let ranked: Vec<_> = (0..ir.ranked_count).map(|i| ir.get_text_units(i)).collect();
        let mut store = Store::new();
        store.reset(ranked.iter().map(Vec::as_slice));
        let mut compiler = Compiler::new(&ir, &mut store, Options::default());
        compiler.json_files = JsonFiles::Declined;
        let expressions: Vec<_> = ir
            .model
            .postconditions
            .iter()
            .filter_map(|root| {
                let name = ir.texts[root.name as usize].as_ref();
                if !names.remove(name) {
                    return None;
                }
                let expr = compiler
                    .compile_root(Root::Definition(root.definition?))
                    .ok()?;
                if expr.reads_search()
                    || !expr.footprint.vars.is_empty()
                    || !expr.footprint.primes.is_empty()
                {
                    return None;
                }
                Some((name, expr))
            })
            .collect();
        let program = compiler.finish();
        let mut machine = Machine::new(&program, store);
        expressions
            .into_iter()
            .filter_map(|(name, expr)| {
                let value = machine.evaluate(expr.eval()).ok()?;
                Some(variable(&machine.store, value, name.to_owned()))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn selects_successful_pure_constant_definitions_for_inspection() {
        let source = r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
CONSTANT Limit
Lit == 7
B == TRUE
S == {1, 2}
F == [i \in 1..2 |-> i]
W == 1 \div 0
AtState == x
P(i) == i
C == Limit + 1
D == PrintT(42)
Init == x = 0
Next == x' = 1
====";
        let sources = Sources {
            path: "/M.tla".into(),
            modules: HashMap::new(),
            expressions: HashMap::new(),
            source: source.to_owned(),
            config: "CONSTANT Limit = 5\nINIT Init\nNEXT Next".to_owned(),
        };
        let values = crate::stack::on_search_stack(|| sources.constant_values(&[]));
        let mut observed: Vec<_> = values
            .iter()
            .map(|v| (v.name.as_str(), v.value.as_str(), v.type_name.as_str()))
            .collect();
        observed.sort_unstable();
        assert_eq!(
            observed,
            [
                ("B", "TRUE", "BoolValue: a Boolean value"),
                ("C", "6", "IntValue: an integer"),
                (
                    "F",
                    "<<1, 2>>",
                    "FcnRcdValue: a function  of the form (d1 :> e1 @@ ... @@ dN :> eN)"
                ),
                (
                    "S",
                    "{1, 2}",
                    "SetEnumValue: a set of the form {e1, ... ,eN}"
                ),
            ]
        );
    }
}
