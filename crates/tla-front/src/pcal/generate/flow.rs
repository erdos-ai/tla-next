use super::super::ast::{Algorithm, AlgorithmBody, StmtRef, get_java_length, get_label};
use super::{Generator, spaces};

fn wrap_disjunction(steps: impl IntoIterator<Item = String>, width: i64) -> Vec<String> {
    let mut lines = Vec::new();
    let mut current = String::new();
    for step in steps {
        if get_java_length(&current) + get_java_length(" \\/ ") + get_java_length(&step) > width {
            lines.push(std::mem::take(&mut current));
        }
        if !current.is_empty() {
            current.push_str(" \\/ ");
        }
        current.push_str(&step);
    }
    if !current.is_empty() {
        lines.push(current);
    }
    lines
}

impl Generator<'_> {
    pub(super) fn gen_action_disjunction(&mut self, name: &str, has_self: bool, body: &[StmtRef]) {
        if self.options.omit_pc {
            return;
        }
        let arg = if has_self { "(self)" } else { "" };
        self.add_token(&format!("{name}{arg} == "));
        let pad = spaces(get_java_length(&self.next_line) + 2);
        for (index, stmt) in body.iter().enumerate() {
            let action = format!("{}{arg}", get_label(stmt));
            if index > 0 {
                if get_java_length(&self.next_line) + 7 + get_java_length(&action)
                    > self.options.wrap_column
                {
                    self.end_line();
                    self.add_token(&pad);
                }
                self.add_token(" \\/ ");
            }
            self.add_token(&action);
        }
        self.add_line("");
    }

    pub(super) fn gen_next(&mut self, ast: &Algorithm, main: &[StmtRef]) {
        let multiprocess = matches!(ast.body, AlgorithmBody::Multiprocess(_));
        if self.options.omit_pc && !multiprocess {
            return;
        }
        let has_done_disjunct =
            !(self.options.no_done_disjunct || self.options.omit_stuttering_when_done);
        if has_done_disjunct {
            self.add_line("(* Allow infinite stuttering to prevent deadlock on termination. *)");
            if multiprocess {
                self.add_line(r#"Terminating == /\ \A self \in ProcSet: pc[self] = "Done""#);
                self.add_line("               /\\ UNCHANGED vars");
            } else {
                self.add_line("Terminating == pc = \"Done\" /\\ UNCHANGED vars");
            }
            self.add_line("");
        }

        let steps: Vec<_> = match &ast.body {
            AlgorithmBody::Uniprocess(_) => ast
                .prcds
                .iter()
                .map(|proc| proc.name.clone())
                .chain(main.iter().map(get_label))
                .collect(),
            AlgorithmBody::Multiprocess(processes) => processes
                .iter()
                .filter(|proc| proc.is_eq)
                .map(|proc| proc.name.clone())
                .collect(),
        };
        let mut prefix = "Next == ";
        let continuation = "           \\/ ";
        let width = self.options.wrap_column - get_java_length("Next == \\/ ");
        for line in wrap_disjunction(steps, width) {
            self.add_line(&format!("{prefix}{line}"));
            prefix = continuation;
        }

        if let AlgorithmBody::Multiprocess(processes) = &ast.body {
            let quantifier = "(\\E self \\in ProcSet: ";
            let width = self.options.wrap_column
                - get_java_length("Next == \\/ (\\E self \\in ProcSet: \\/ ");
            let procedures = ast.prcds.iter().map(|proc| format!("{}(self)", proc.name));
            let mut lines = wrap_disjunction(procedures, width);
            if let Some(last) = lines.last_mut() {
                last.push(')');
                self.add_token(prefix);
                self.add_token(quantifier);
                let pad = spaces(get_java_length(&self.next_line));
                let wrapped = lines.len() > 1;
                for line in lines {
                    if wrapped {
                        if self.next_line.is_empty() {
                            self.add_token(&pad);
                        }
                        self.add_token(" \\/ ");
                    }
                    self.add_token(&line);
                    self.end_line();
                }
                prefix = continuation;
            }
            for process in processes.iter().filter(|proc| !proc.is_eq) {
                self.add_token(prefix);
                self.add_token("(\\E self \\in ");
                self.add_expr(&process.id);
                self.add_token(&format!(": {}(self))", process.name));
                self.end_line();
                prefix = continuation;
            }
        }
        if has_done_disjunct {
            self.add_line(&format!("{prefix}Terminating"));
        }
        self.add_line("");
    }

    pub(super) fn gen_termination(&mut self, ast: &Algorithm) {
        if self.options.omit_pc || self.options.omit_stuttering_when_done {
            return;
        }
        let pc = match &ast.body {
            AlgorithmBody::Uniprocess(_) => "pc",
            AlgorithmBody::Multiprocess(_) => r"\A self \in ProcSet: pc[self]",
        };
        self.add_line(&format!("Termination == <>({pc} = \"Done\")"));
        self.add_line("");
    }
}
