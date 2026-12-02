//! What TLC's REPL prints of an expression (`tlc2.REPL.processInput`): the REPL defines the
//! expression in a module of its own, builds a tool for it, which computes the constant
//! definitions as any run's start does, and then evaluates the definition's body once more with
//! no state.

use tla_ir::DefinitionForm;

use crate::Unsupported;
use crate::eval::{Context, JAVA_METHOD_FAILED, ReplLine};
use crate::print::{format_repl_value, null_prints, unexpanded_prints, unsorted_prints};
use crate::rebuild::{Rebuilder, run};
use crate::value::{RuntimeException, TlcMessage, Value, print_failure};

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

#[derive(Clone, Debug, Default)]
pub struct Held {
    random: Option<u64>,
    is_random_lost: bool,
    properties: Vec<(Vec<u16>, Vec<u16>)>,
    command_line: Vec<Vec<u16>>,
}

impl Held {
    pub fn new(command_line: &[String]) -> Held {
        Held {
            command_line: command_line
                .iter()
                .map(|name| name.encode_utf16().collect())
                .collect(),
            ..Held::default()
        }
    }
}

/// `EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, which TLC reports of the REPL's variable.
const UNDEFINED_IDENTIFIER: u32 = 2280;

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

fn find_unsorted(value: &Value) -> Option<&Value> {
    match value {
        Value::Unsorted(_) => Some(value),
        Value::Set(set) => set.iter().find_map(find_unsorted),
        Value::Function(function) => function
            .domain
            .iter()
            .chain(&function.range)
            .find_map(find_unsorted),
        _ => None,
    }
}

// The REPL prints Java override failures as `Arrays.toString(exc.parameters)`.
fn method_parameters(message: &TlcMessage) -> Option<String> {
    let inner = message.inner.as_deref()?;
    let signature = message
        .text
        .strip_prefix("Attempted to apply the operator overridden by the Java method\n")?
        .strip_suffix(&format!(
            ",\nbut it produced the following error:\n{}",
            inner.text
        ))?;
    Some(format!("[{signature}, {}]", inner.text))
}

// TLC prints EvalException with its Java class name and TLCRuntimeException without it.
fn word_failure(message: &TlcMessage) -> Result<Reply, Unsupported> {
    if message.is_eval_exception {
        return Ok(Reply::Failed(format!(
            "tlc2.tool.EvalException: {}",
            message.text
        )));
    }
    match message.code {
        None => Ok(Reply::Failed(flatten(&message.text))),
        Some(JAVA_METHOD_FAILED) => match method_parameters(message) {
            Some(text) => Ok(Reply::Failed(text)),
            None => unsupported("a failure TLC reports by its parameters"),
        },
        Some(UNDEFINED_IDENTIFIER) => match message
            .text
            .strip_prefix("In evaluation, the identifier ")
            .and_then(|text| text.split_once(" is either undefined or not an operator.\n"))
        {
            Some((name, place)) => Ok(Reply::Failed(format!("[{name}, {place}]"))),
            None => unsupported("a failure TLC reports by its parameters"),
        },
        Some(_) => unsupported("a failure TLC reports by its parameters"),
    }
}

impl Rebuilder<'_> {
    /// Evaluates the expression retained as the IR's alias as the REPL does,
    /// `is_first` accounts for names SANY interned on earlier lines. `java_time` is the
    /// epoch seconds with the sign bit cleared. Returns `Err` for unsupported evaluations
    /// or exceptions that escape the REPL.
    pub fn reply(
        &mut self,
        held: &mut Held,
        java_time: i32,
        is_first: bool,
    ) -> Result<Replied, Unsupported> {
        let evaluator = self.evaluator();
        let ir = evaluator.ir;
        let Some(&node) = ir
            .model
            .alias
            .as_ref()
            .and_then(|alias| alias.definition)
            .and_then(|index| ir.definitions.get(index as usize))
        else {
            return unsupported("an expression the model doesn't hold");
        };
        let definition = evaluator.definition(node);
        if !matches!(&definition.form, DefinitionForm::Operator(params) if params.is_empty()) {
            return unsupported("a definition with parameters");
        }
        evaluator.repl = Some(ReplLine {
            random: held.random,
            java_time,
            is_first,
            command_line: held.command_line.as_slice().into(),
        });
        for (name, text) in &held.properties {
            let text = evaluator.text_of(text.clone().into_boxed_slice());
            (evaluator.registers.properties).push((name.clone(), Value::Str(text)));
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
        let counts = (null_prints(), unsorted_prints(), unexpanded_prints());
        let value = evaluator.evaluate(definition.body, &Context::default());
        evaluator.stop_ranking();
        let state = evaluator.random.as_ref().map(|random| random.state());
        if held.is_random_lost && state != held.random {
            return unsupported("a draw after a line whose draws the evaluator doesn't follow");
        }
        match state {
            Some(state) if !held.is_random_lost => held.random = Some(state),
            Some(_) => {}
            // Later lines can proceed only if they leave the unknown RNG state untouched.
            None => {
                held.is_random_lost = true;
                held.random = Some(0);
            }
        }
        held.properties = (evaluator.registers.properties.iter())
            .map(|(name, value)| match value {
                Value::Str(text) => (name.clone(), text.units.to_vec()),
                _ => unreachable!("TLCSet sets a property to a string"),
            })
            .collect();
        // TLC's tool mode keeps its warnings in `ToolIO`, which the REPL never prints.
        let printed = std::mem::take(&mut evaluator.printed)
            .into_iter()
            .filter_map(|event| match event {
                crate::OutputEvent::Print(values) => Some(values),
                crate::OutputEvent::Warning(_) => None,
            })
            .collect();
        let reply = self.word_reply(value, counts)?;
        Ok(Replied { reply, printed })
    }

    fn word_reply(
        &mut self,
        value: crate::value::Evaluated<Value>,
        counts: (usize, usize, usize),
    ) -> Result<Reply, Unsupported> {
        match value {
            Ok(value) => {
                let Some(text) = format_repl_value(&value) else {
                    return unsupported("a value whose text the evaluator doesn't know");
                };
                let (nulls, unsorted, unexpanded) = counts;
                if (null_prints(), unexpanded_prints()) != (nulls, unexpanded) {
                    return unsupported("a value TLC fails to print");
                }
                if unsorted_prints() == unsorted {
                    return Ok(Reply::Value(text));
                }
                match (unsorted_prints() - unsorted == 1)
                    .then(|| find_unsorted(&value).and_then(print_failure))
                    .flatten()
                {
                    Some(error) => word_failure(error.message.as_ref().expect("a message")),
                    None => unsupported("a value TLC fails to print"),
                }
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
                word_failure(message)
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
