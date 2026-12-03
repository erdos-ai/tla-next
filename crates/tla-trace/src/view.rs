use crate::eval::{Context, Evaluator};
use crate::rebuild::run;
use crate::{Unsupported, Value};
use tla_values::random::JavaRandom;

impl Evaluator<'_> {
    pub(crate) fn printed_view(
        &mut self,
        state: &[Option<Value>],
        level: i32,
    ) -> Result<Option<String>, Unsupported> {
        let Some(layout) = &self.ir.model.print_view else {
            return Ok(None);
        };
        let Some(index) = self.ir.model.view.as_ref().and_then(|view| view.definition) else {
            return Ok(None);
        };
        let body = self.definition(self.ir.definitions[index as usize]).body;
        let previous = std::mem::replace(&mut self.current, state.to_vec());
        let next = std::mem::replace(&mut self.next, vec![None; state.len()]);
        let previous_level = std::mem::replace(&mut self.level, level);
        let next_level = self.next_level.take();
        let print_count = self.printed.len();
        let accesses = (self.register_reads, self.register_writes);
        let random = self.random.as_ref().map(JavaRandom::state);
        let value = self.evaluate(body, &Context::default());
        self.current = previous;
        self.next = next;
        self.level = previous_level;
        self.next_level = next_level;
        if print_count != self.printed.len()
            || accesses != (self.register_reads, self.register_writes)
            || random != self.random.as_ref().map(JavaRandom::state)
        {
            return Err(Unsupported(
                "a printed VIEW with output, register access or random draws during trace replay"
                    .into(),
            ));
        }
        let value = run(value)?;
        run(crate::eval::check_to_string(&value, true))?;
        if crate::eval::holds_unknown_function_order(&value) {
            return Err(Unsupported(
                "a printed VIEW containing a function of unknown key order".into(),
            ));
        }
        let pretty = |value| crate::pretty_print(&crate::format_units(value));
        if let Value::Function(function) = &value {
            match (function.java_class.get(), layout) {
                (Some(crate::value::Class::Tuple), tla_ir::ViewLayout::Parameters(names))
                    if names.len() == function.range.len() =>
                {
                    let ir = self.ir;
                    if names
                        .iter()
                        .take_while(|name| {
                            !ir.variables
                                .iter()
                                .any(|&id| ir.texts[id as usize].as_ref() == name.as_str())
                        })
                        .count()
                        > 1
                    {
                        return Err(Unsupported(
                            "a tuple VIEW with multiple parameters at the same variable location"
                                .into(),
                        ));
                    }
                    let mut text = String::new();
                    for (name, element) in names.iter().zip(&function.range) {
                        text.push_str(&format!("/\\ {name} = {}\n", pretty(element)));
                    }
                    return Ok(Some(text));
                }
                (None | Some(crate::value::Class::Tuple), tla_ir::ViewLayout::Unknown) => {
                    return Err(Unsupported(
                        "a tuple VIEW whose SANY parameter names are unavailable".into(),
                    ));
                }
                (None, tla_ir::ViewLayout::Parameters(names))
                    if names.len() == function.range.len() =>
                {
                    return Err(Unsupported(
                        "a VIEW whose Java tuple class was not retained".into(),
                    ));
                }
                _ => {}
            }
        }
        Ok(Some(pretty(&value)))
    }
}
