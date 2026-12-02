use super::{
    Algorithm, AlgorithmBody, Generator, PcalError, get_java_length, spaces, to_string_vector,
};
use crate::pcal::ast::Process;
use crate::pcal::translate::ExplodedAlgorithm;

const AND: &str = " /\\ ";

struct FormulaPair {
    action: String,
    labels: Option<String>,
}

impl FormulaPair {
    fn new(
        fairness: &str,
        name: &str,
        argument: &str,
        index: &str,
        minus: &[String],
        plus: &[String],
    ) -> Self {
        let guard = match minus {
            [] => String::new(),
            [label] => format!("(pc[{index}] # \"{label}\"){AND}"),
            labels => format!(
                "(pc[{index}] \\notin {{\"{}\"}}){AND}",
                labels.join("\", \"")
            ),
        };
        let labels = (fairness == "WF" && !plus.is_empty()).then(|| {
            plus.iter()
                .map(|label| format!("SF_vars({label}{argument})"))
                .collect::<Vec<_>>()
                .join(AND)
        });
        Self {
            action: format!("{fairness}_vars({guard}{name}{argument})"),
            labels,
        }
    }

    fn single_line(&self) -> String {
        match &self.labels {
            Some(labels) => format!("{}{AND}{labels}", self.action),
            None => self.action.clone(),
        }
    }

    fn append_conjunction(&self, output: &mut String, col: i64, width: i64) -> bool {
        let line = self.single_line();
        let fits = col + 3 + get_java_length(&line) <= width;
        output.push_str("/\\ ");
        if fits {
            output.push_str(&line);
        } else {
            output.push_str(&self.action);
            if let Some(labels) = &self.labels {
                output.push_str(&format!("\n{}/\\ {labels}", spaces(col)));
            }
        }
        fits
    }
}

fn process_fairness(
    process: &Process,
    ast: &Algorithm,
    exploded: &ExplodedAlgorithm,
    col: i64,
    width: i64,
) -> Result<String, PcalError> {
    let fairness = if process.fairness == 1 { "WF" } else { "SF" };
    let id = to_string_vector(&process.id);
    let mut prefix = Vec::new();
    let mut index = "self";
    if process.is_eq && id.len() == 1 {
        index = &id[0];
    } else {
        let start = if process.is_eq {
            "LET self == "
        } else {
            "\\A self \\in "
        };
        let padding = spaces(get_java_length(start));
        for (i, line) in id.iter().enumerate() {
            let leading = if i == 0 { start } else { &padding };
            prefix.push(format!("{leading}{line}"));
        }
        if process.is_eq {
            prefix.push("IN ".to_owned());
        } else if let Some(last) = prefix.last_mut() {
            last.push_str(" : ");
        }
    }
    let body = FormulaPair::new(
        fairness,
        &process.name,
        if process.is_eq { "" } else { "(self)" },
        index,
        &process.minus_labels,
        &process.plus_labels,
    );
    let mut callees = Vec::new();
    let argument = format!("({index})");
    for name in &process.procedures_called {
        let procedure = exploded.procedure(ast, name)?;
        callees.push(FormulaPair::new(
            fairness,
            &procedure.name,
            &argument,
            index,
            &procedure.minus_labels,
            &procedure.plus_labels,
        ));
    }

    Ok(format_conjunction(&prefix, body, callees, col, width))
}

fn format_conjunction(
    prefix: &[String],
    body: FormulaPair,
    callees: Vec<FormulaPair>,
    col: i64,
    width: i64,
) -> String {
    // ProcessFairness.singleLineWidth counts the final prefix only for a multiline prefix.
    // It also excludes the conjunction separators between the body and procedure pairs.
    let final_prefix_width = prefix.last().map_or(0, |line| get_java_length(line));
    let (earlier_width, initial_width) = if prefix.len() > 1 {
        (
            prefix[..prefix.len() - 1]
                .iter()
                .map(|line| get_java_length(line))
                .max()
                .unwrap_or(0),
            final_prefix_width,
        )
    } else {
        (0, 0)
    };
    let single_width = initial_width
        + get_java_length(&body.action)
        + body.labels.as_deref().map_or(0, get_java_length)
        + callees
            .iter()
            .map(|pair| get_java_length(&pair.single_line()))
            .sum::<i64>();
    let mut output = prefix.join(&format!("\n{}", spaces(col)));
    if col + earlier_width.max(single_width) <= width
        || (body.labels.is_none() && callees.is_empty())
    {
        output.push_str(&body.single_line());
        for pair in callees {
            output.push_str(AND);
            output.push_str(&pair.single_line());
        }
    } else {
        let cur_col = col + final_prefix_width;
        body.append_conjunction(&mut output, cur_col, width);
        if !callees.is_empty() {
            output.push('\n');
        }
        for pair in callees {
            output.push_str(&spaces(cur_col));
            // The oracle appends a newline only when the entire procedure pair fits.
            if pair.append_conjunction(&mut output, cur_col, width) {
                output.push('\n');
            }
        }
    }
    output
}

impl Generator<'_> {
    pub(super) fn gen_spec(
        &mut self,
        ast: &Algorithm,
        exploded: &ExplodedAlgorithm,
    ) -> Result<(), PcalError> {
        let option = self.options.fairness_option;
        let uniprocess = matches!(ast.body, AlgorithmBody::Uniprocess(_));
        let has_next_fairness = option == "wfNext"
            || self.options.fair_algorithm
            || (uniprocess && matches!(option, "wf" | "sf"));
        let mut conjuncts = Vec::new();
        if option != "nof" && !(uniprocess && option.is_empty()) {
            if has_next_fairness {
                conjuncts.push("WF_vars(Next)".to_owned());
            }
            if let AlgorithmBody::Multiprocess(processes) = &ast.body {
                for process in processes.iter().filter(|p| p.fairness != 0) {
                    conjuncts.push(process_fairness(
                        process,
                        ast,
                        exploded,
                        get_java_length("Spec == /\\ "),
                        self.options.wrap_column,
                    )?);
                }
            }
        }
        let safety = "Init /\\ [][Next]_vars";
        if conjuncts.is_empty() {
            self.add_line(&format!("Spec == {safety}"));
        } else {
            self.add_line(&format!("Spec == /\\ {safety}"));
            for formula in conjuncts {
                for line in format!("        /\\ {formula}").lines() {
                    self.add_line(line);
                }
            }
        }
        self.add_line("");
        Ok(())
    }
}
