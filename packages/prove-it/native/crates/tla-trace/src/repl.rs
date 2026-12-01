//! What TLC's REPL prints of an expression (`tlc2.REPL.processInput`): the REPL defines the
//! expression in a module of its own, builds a tool for it, which computes the constant
//! definitions as any run's start does, and then evaluates the definition's body once more with
//! no state.

use tla_ir::DefinitionForm;

use crate::Unsupported;
use crate::eval::Context;
use crate::print::{
    format_value, holds_any_expansion, holds_install, holds_unknown_key, null_prints,
    unexpanded_prints, unsorted_prints,
};
use crate::rebuild::{Rebuilder, run};
use crate::value::RuntimeException;

/// What the REPL prints of an expression after `Error evaluating expression: '<expression>'`, or
/// the value's text (`Value.toString`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    Value(String),
    Failed(String),
}

/// A reply, and the values each Print and PrintT of the evaluation printed, which the REPL
/// writes once the evaluation ends: before the value, and after a failure's text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replied {
    pub reply: Reply,
    pub printed: Vec<Vec<String>>,
}

/// The operators of the modules the REPL extends that read or change what TLC holds beyond the
/// expression: its registers, a clock, a generator the REPL doesn't seed, and the counts of a
/// run, which the REPL has none of.
const OUTSIDE: [&str; 8] = [
    "JavaTime",
    "TLCGet",
    "TLCSet",
    "RandomElement",
    "RandomSubset",
    "RandomSetOfSubsets",
    "RandomSubsetSet",
    "TestRandomSetOfSubsets",
];

fn unsupported<T>(reason: &str) -> Result<T, Unsupported> {
    Err(Unsupported(format!("the REPL on {reason}")))
}

// A TLCRuntimeException's message as the REPL prints it: trimmed, without the place in the REPL's
// module that ends it, and on one line.
fn flatten(message: &str) -> String {
    let message = message.trim();
    let message = match message.rfind("\nline ") {
        Some(start) if is_place(&message[start + 1..]) => &message[..start],
        _ => message,
    };
    message.replace('\n', " ").trim().to_owned()
}

// `line [0-9]+, col [0-9]+ to line [0-9]+, col [0-9]+ of module tlarepl`.
fn is_place(text: &str) -> bool {
    fn number<'t>(text: &'t str, before: &str, after: &str) -> Option<&'t str> {
        let text = text.strip_prefix(before)?;
        let end = text.find(|character: char| !character.is_ascii_digit())?;
        (end > 0).then_some(())?;
        text[end..].strip_prefix(after)
    }
    number(text, "line ", ", col ")
        .and_then(|rest| number(rest, "", " to line "))
        .and_then(|rest| number(rest, "", ", col "))
        .and_then(|rest| number(rest, "", " of module tlarepl"))
        .is_some_and(str::is_empty)
}

impl Rebuilder<'_> {
    /// Evaluates the body of the definition at `index` of the IR's definitions as the REPL does,
    /// after the startup. `Err` where the evaluator doesn't follow TLC, or TLC's text isn't the
    /// REPL's to word: an effect, whose text the REPL writes itself, or an exception the REPL
    /// doesn't catch.
    pub fn reply(&mut self, index: u32) -> Result<Replied, Unsupported> {
        let evaluator = self.evaluator();
        let ir = evaluator.ir;
        let Some(&node) = ir.definitions.get(index as usize) else {
            return unsupported("a definition the IR doesn't have");
        };
        if let Some(name) = ir
            .builtins
            .iter()
            .map(|builtin| &*ir.texts[builtin.name as usize])
            .find(|name| OUTSIDE.contains(name))
        {
            return unsupported(&format!(
                "{name}, which reads or changes what the REPL holds"
            ));
        }
        let definition = evaluator.definition(node).clone();
        if !matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty()) {
            return unsupported("a definition with parameters");
        }
        let width = ir.variables.len();
        evaluator.current = vec![None; width];
        evaluator.next = vec![None; width];
        evaluator.level = 0;
        evaluator.is_tool = Some(false);
        evaluator.start_ranking();
        let started = run(evaluator.compute_startup_drawing());
        if let Err(unsupported) = started {
            evaluator.stop_ranking();
            return Err(unsupported);
        }
        evaluator.printed.clear();
        let writes = evaluator.register_writes;
        let random = evaluator.random.as_ref().map(|random| random.state());
        let counts = (null_prints(), unsorted_prints(), unexpanded_prints());
        let value = evaluator.evaluate(definition.body, &Context::default());
        evaluator.stop_ranking();
        if evaluator.register_writes != writes
            || evaluator.random.as_ref().map(|random| random.state()) != random
        {
            return unsupported("an expression that draws or sets a register");
        }
        let mut printed = Vec::new();
        for event in std::mem::take(&mut evaluator.printed) {
            match event {
                crate::OutputEvent::Print(values) => printed.push(values),
                crate::OutputEvent::Warning(_) => {
                    return unsupported("an expression TLC warns about");
                }
            }
        }
        let reply = self.word_reply(value, counts)?;
        Ok(Replied { reply, printed })
    }

    fn word_reply(
        &mut self,
        value: crate::value::Evaluated<crate::Value>,
        counts: (usize, usize, usize),
    ) -> Result<Reply, Unsupported> {
        match value {
            Ok(value) => {
                if holds_unknown_key(&value) || holds_any_expansion(&value) || holds_install(&value)
                {
                    return unsupported("a value whose text the evaluator doesn't know");
                }
                let text = format_value(&value);
                if (null_prints(), unsorted_prints(), unexpanded_prints()) != counts {
                    return unsupported("a value TLC fails to print");
                }
                Ok(Reply::Value(text))
            }
            Err(error) => {
                let Some(message) = &error.message else {
                    return Err(Unsupported(format!("the REPL: {}", error.reason)));
                };
                if error.runtime_exception != RuntimeException::Runtime
                    || error.is_set_normalization
                    || error.is_set_reduction
                    || error.is_named_normalization
                {
                    return unsupported("a failure the REPL doesn't catch or may not meet");
                }
                if message.is_eval_exception {
                    return Ok(Reply::Failed(format!(
                        "tlc2.tool.EvalException: {}",
                        message.text
                    )));
                }
                // `Arrays.toString(exc.parameters)`, which the message doesn't keep.
                if message.code.is_some() {
                    return unsupported("a failure TLC reports by its parameters");
                }
                Ok(Reply::Failed(flatten(&message.text)))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::flatten;

    #[test]
    fn a_message_loses_its_place_in_the_repl_module_and_its_line_ends() {
        assert_eq!(
            flatten(
                "Attempted to check equality of integer 23 with non-integer:\nTRUE\nline 6, col 14 to line 6, col 22 of module tlarepl\n"
            ),
            "Attempted to check equality of integer 23 with non-integer: TRUE"
        );
    }

    #[test]
    fn a_place_in_another_module_stays() {
        let message = "It failed\nline 6, col 14 to line 6, col 22 of module Sequences";
        assert_eq!(flatten(message), message.replace('\n', " "));
    }
}
