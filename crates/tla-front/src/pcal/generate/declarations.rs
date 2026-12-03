use super::super::ast::{
    Algorithm, AlgorithmBody, BUILTIN, Expr, IDENT, Process, StmtRef, VarDecl, clone_expr,
    create_normalized_expr, create_token, get_java_length, get_label, prepend_expr,
};
use super::super::{PcalError, error};
use super::{
    Changed, Generator, actor_subscript, needs_parentheses, self_expr, spaces, to_string_vector,
};

impl Generator<'_> {
    fn gen_var_decl(&mut self, names: &[String]) {
        if names.is_empty() {
            return;
        }
        let keyword = if names.len() > 1 {
            "VARIABLES "
        } else {
            "VARIABLE "
        };
        self.add_token(keyword);
        for (index, name) in names.iter().enumerate() {
            if index > 0 {
                self.add_token(", ");
            }
            if get_java_length(&self.next_line) + get_java_length(name) + 1
                > self.options.wrap_column
            {
                self.end_line();
                self.next_line.push_str(&spaces(get_java_length(keyword)));
            }
            self.add_token(name);
        }
        self.end_line();
    }

    pub(super) fn gen_vars_and_defs(&mut self, ast: &Algorithm) -> Result<(), PcalError> {
        let names = ast.variable_names(self.options.omit_pc);
        if self.options.has_default_initialization {
            self.add_line("CONSTANT defaultInitValue");
        }
        if ast.defs.tokens.is_empty() {
            self.gen_var_decl(&names);
        } else {
            let global_count = ast.decls.len()
                + usize::from(!self.options.omit_pc)
                + usize::from(!ast.prcds.is_empty());
            self.gen_var_decl(&names[..global_count]);
            self.add_line("");
            self.add_line("(* define statement *)");
            self.add_expr(&ast.defs);
            self.add_line("");
            self.gen_var_decl(&names[global_count..]);
        }
        self.add_line("");
        if names.is_empty() {
            return Err(error("The algorithm has no variables."));
        }
        self.add_token("vars == << ");
        let indent = get_java_length(&self.next_line);
        for (index, name) in names.iter().enumerate() {
            if index > 0 {
                self.add_token(", ");
            }
            if get_java_length(&self.next_line) + get_java_length(name) + 1
                > self.options.wrap_column
            {
                self.end_line();
                self.next_line = spaces(indent);
            }
            self.add_token(name);
        }
        if get_java_length(&self.next_line) + get_java_length(" >>") + 1 > self.options.wrap_column
        {
            self.end_line();
            self.next_line = spaces(get_java_length("vars =="));
        }
        self.add_token(" >>");
        self.add_line("");
        self.vars = names;
        if let AlgorithmBody::Multiprocess(processes) = &ast.body {
            self.gen_proc_set(processes);
        }
        Ok(())
    }

    fn add_var_decl(&mut self, decl: &VarDecl, start: &str) {
        self.add_token(&format!("{start}/\\ "));
        let relation = if decl.is_eq { " = " } else { " \\in " };
        self.add_token(&format!("{}{relation}", decl.var));
        let needs_parens = needs_parentheses(&to_string_vector(&decl.val));
        if needs_parens {
            self.add_token("(");
        }
        self.add_expr(&decl.val);
        if needs_parens {
            self.add_token(")");
        }
        self.end_line();
    }

    fn gen_proc_set(&mut self, processes: &[Process]) {
        if processes.is_empty() {
            return;
        }
        self.add_token("ProcSet == ");
        for (index, process) in processes.iter().enumerate() {
            if index != 0 {
                self.add_token(" \\cup ");
            }
            let (open, close) = if process.is_eq {
                ("{", "}")
            } else {
                ("(", ")")
            };
            self.add_token(open);
            self.add_expr(&process.id);
            self.add_token(close);
        }
        self.add_line("");
    }

    pub(super) fn gen_init(&mut self, ast: &Algorithm) -> Result<(), PcalError> {
        let mut start = "Init == ";
        let indent = "        ";
        if !ast.decls.is_empty() {
            self.add_line(&format!("{start}(* Global variables *)"));
            start = indent;
            for decl in &ast.decls {
                self.add_var_decl(decl, start);
            }
        }
        let multiprocess = matches!(ast.body, AlgorithmBody::Multiprocess(_));
        let unchanged = Changed::new(self.vars.len());
        let subscript = actor_subscript(&self_expr());
        for proc in &ast.prcds {
            if proc.params.is_empty() && proc.decls.is_empty() {
                continue;
            }
            self.add_line(&format!("{start}(* Procedure {} *)", proc.name));
            start = indent;
            for decl in proc.params.iter().chain(&proc.decls) {
                if multiprocess {
                    self.add_token(&format!(
                        "{start}/\\ {} = [ self \\in ProcSet |-> ",
                        decl.var
                    ));
                    let val = self.add_subscripts(&decl.val, Some(&subscript), &unchanged)?;
                    self.add_expr(&val);
                    self.add_token("]");
                    self.end_line();
                } else {
                    self.add_var_decl(decl, start);
                }
            }
        }
        if let AlgorithmBody::Multiprocess(processes) = &ast.body {
            for process in processes {
                if process.decls.is_empty() {
                    continue;
                }
                self.add_line(&format!("{start}(* Process {} *)", process.name));
                start = indent;
                for decl in &process.decls {
                    self.add_process_decl(decl, process, &subscript, &unchanged, start)?;
                }
            }
        }
        if !ast.prcds.is_empty() {
            let stack = if multiprocess {
                "[self \\in ProcSet |-> << >>]"
            } else {
                "<< >>"
            };
            self.add_line(&format!("{start}/\\ stack = {stack}"));
            start = indent;
        }
        if !self.options.omit_pc {
            match &ast.body {
                AlgorithmBody::Uniprocess(body) => {
                    self.add_line(&format!("{start}/\\ pc = \"{}\"", initial_label(body)));
                }
                AlgorithmBody::Multiprocess(processes) => self.gen_process_pc(processes, start),
            }
        }
        self.add_line("");
        Ok(())
    }

    fn add_process_decl(
        &mut self,
        decl: &VarDecl,
        process: &Process,
        subscript: &Expr,
        unchanged: &Changed,
        start: &str,
    ) -> Result<(), PcalError> {
        let relation = if decl.is_eq { " = " } else { " \\in " };
        self.add_token(&format!("{start}/\\ {}{relation}", decl.var));
        if process.is_eq {
            self.add_expr(&decl.val);
        } else {
            let val = if decl.is_eq {
                self.add_token("[self \\in ");
                self.add_expr(&process.id);
                self.add_token(" |-> ");
                self.add_subscripts(&decl.val, Some(subscript), unchanged)?
            } else {
                self.add_token("[");
                self.add_expr(&process.id);
                self.add_token(" -> ");
                let representative = choose_process_subscript(&process.id)?;
                self.add_subscripts(&decl.val, Some(&representative), unchanged)?
            };
            self.add_expr(&val);
            self.add_token("]");
        }
        self.end_line();
        Ok(())
    }

    fn gen_process_pc(&mut self, processes: &[Process], start: &str) {
        self.add_token(&format!("{start}/\\ pc = [self \\in ProcSet |-> "));
        if let [process] = processes {
            self.add_token(&format!("\"{}\"]", initial_label(&process.body)));
        } else {
            self.add_token("CASE ");
            let indent = spaces(get_java_length(&self.next_line) - 3);
            for (index, process) in processes.iter().enumerate() {
                if index != 0 {
                    self.end_line();
                    self.add_token(&format!("{indent}[] "));
                }
                self.add_token(if process.is_eq {
                    "self = "
                } else {
                    "self \\in "
                });
                self.add_expr(&process.id);
                self.add_token(&format!(" -> \"{}\"", initial_label(&process.body)));
            }
            self.add_token("]");
        }
        self.end_line();
    }
}

fn initial_label(body: &[StmtRef]) -> String {
    body.first().map_or_else(|| "null".to_owned(), get_label)
}

fn choose_process_subscript(domain: &Expr) -> Result<Expr, PcalError> {
    let prefix = create_normalized_expr(vec![vec![
        create_token("[", 0, BUILTIN),
        create_token("CHOOSE", 1, BUILTIN),
        create_token("self", 8, IDENT),
        create_token("\\in ", 13, BUILTIN),
    ]]);
    let mut choice = clone_expr(domain);
    prepend_expr(&mut choice, &prefix, 1)?;
    let mut predicate = create_normalized_expr(vec![vec![
        create_token(":", 0, BUILTIN),
        create_token("TRUE", 2, BUILTIN),
        create_token("]", 6, BUILTIN),
    ]]);
    prepend_expr(&mut predicate, &choice, 1)?;
    Ok(predicate)
}
