mod declarations;
mod fairness;
mod flow;

use super::ast::{
    ADDED, Algorithm, AlgorithmBody, BUILTIN, Expr, IDENT, STRING, StmtKind, StmtRef, clone_expr,
    create_normalized_expr, create_token, get_java_length, get_label, get_token_width,
    prepend_expr, substitute_expr,
};
use super::translate::ExplodedAlgorithm;
use super::{PcalError, bug, error_at};

pub struct GenOptions<'a> {
    pub omit_pc: bool,
    pub omit_stuttering_when_done: bool,
    pub has_default_initialization: bool,
    pub no_done_disjunct: bool,
    pub fair_algorithm: bool,
    pub fairness_option: &'a str,
    pub wrap_column: i64,
}

fn spaces(count: i64) -> String {
    " ".repeat(count.max(0) as usize)
}

/// String.substring on UTF-16 code units.
fn java_substring(text: &str, start: i64, end: i64) -> String {
    let units: Vec<u16> = text.encode_utf16().collect();
    let start = start.clamp(0, units.len() as i64) as usize;
    let end = end.clamp(start as i64, units.len() as i64) as usize;
    String::from_utf16_lossy(&units[start..end])
}

fn to_string_vector(expr: &Expr) -> Vec<String> {
    let mut result = Vec::new();
    for (index, line) in expr.tokens.iter().enumerate() {
        let mut current = String::new();
        let anchor = expr
            .anchor_tokens
            .as_ref()
            .and_then(|anchors| anchors.get(index).cloned().flatten());
        if let Some(anchor) = anchor {
            let anchor_column = expr
                .anchor_tok_col
                .as_ref()
                .and_then(|columns| columns.get(index).copied())
                .unwrap_or(0);
            current.push_str(&spaces(anchor.borrow().column - anchor_column));
        }
        let mut last: Option<(i64, i64)> = None;
        for token in line {
            let width = get_token_width(token);
            let token = token.borrow();
            match last {
                None => current.push_str(&spaces(token.column)),
                Some((column, last_width)) => {
                    current.push_str(&spaces(token.column - column - last_width));
                }
            }
            if token.kind == STRING {
                current.push('"');
                current.push_str(&token.string);
                current.push('"');
            } else {
                current.push_str(&token.string);
            }
            last = Some((token.column, width));
        }
        result.push(current);
    }
    result
}

/// PcalTLAGen.NeedsParentheses, which reads only the first line, once per line.
fn needs_parentheses(lines: &[String]) -> bool {
    let Some(first) = lines.first() else {
        return false;
    };
    let chars: Vec<u16> = first.encode_utf16().collect();
    let mut paren_depth = 0;
    let mut in_string = false;
    let mut need_paren = false;
    let mut line_index = 0;
    while line_index < lines.len() && !need_paren {
        let mut index = 0;
        while index < chars.len() && !need_paren {
            let char = chars[index];
            let next = chars.get(index + 1).copied().unwrap_or(u16::from(b' '));
            if in_string {
                if char == u16::from(b'"') {
                    in_string = false;
                } else if char == u16::from(b'\\') {
                    index += 1;
                }
            } else {
                let mut left = false;
                let mut right = false;
                let mut may_need = false;
                match u8::try_from(char).unwrap_or(0) {
                    b'"' => in_string = true,
                    b'=' | b'#' => may_need = true,
                    b'<' => {
                        if next == u16::from(b'<') {
                            index += 1;
                            left = true;
                        } else {
                            may_need = true;
                        }
                    }
                    b'>' => {
                        if next == u16::from(b'>') {
                            index += 1;
                            right = true;
                        } else {
                            may_need = true;
                        }
                    }
                    b'|' => {
                        if next == u16::from(b'-')
                            || (index > 0 && chars[index - 1] == u16::from(b'-'))
                        {
                            may_need = true;
                        }
                    }
                    b'\\' => {
                        if !b" oX".iter().any(|c| next == u16::from(*c)) {
                            may_need = true;
                        }
                    }
                    b'/' => {
                        if next == u16::from(b'\\') {
                            may_need = true;
                        }
                    }
                    b'(' | b'[' | b'{' => left = true,
                    b')' | b']' | b'}' => right = true,
                    _ => {}
                }
                if may_need && paren_depth == 0 {
                    need_paren = true;
                }
                if left {
                    paren_depth += 1;
                }
                if right {
                    if paren_depth == 0 {
                        need_paren = true;
                    }
                    paren_depth -= 1;
                }
            }
            index += 1;
        }
        if in_string {
            need_paren = true;
        }
        line_index += 1;
    }
    need_paren
}

#[derive(Clone)]
struct Changed {
    count: Vec<i64>,
}

impl Changed {
    fn new(size: usize) -> Self {
        Changed {
            count: vec![0; size],
        }
    }

    fn merge(&mut self, other: &Changed) {
        for (count, other) in self.count.iter_mut().zip(&other.count) {
            *count = (*count).max(*other);
        }
    }
}

fn self_expr() -> Expr {
    create_normalized_expr(vec![vec![create_token("self", 0, IDENT)]])
}

fn indexed_variables(ast: &Algorithm) -> Vec<String> {
    let AlgorithmBody::Multiprocess(processes) = &ast.body else {
        return Vec::new();
    };
    ast.prcds
        .iter()
        .flat_map(|proc| proc.params.iter().chain(&proc.decls))
        .chain(
            processes
                .iter()
                .filter(|proc| !proc.is_eq)
                .flat_map(|proc| &proc.decls),
        )
        .map(|var| var.var.clone())
        .collect()
}

/// PcalTLAGen.SubExpr encloses the process identifier in square brackets.
fn actor_subscript(actor: &Expr) -> Expr {
    let mut expr = clone_expr(actor);
    for token in expr.tokens.iter().flatten() {
        token.borrow_mut().column += 1;
    }
    if let Some(line) = expr.tokens.first_mut() {
        line.insert(0, create_token("[", 0, BUILTIN));
    }
    if let Some(line) = expr.tokens.last_mut()
        && let Some(last) = line.last()
    {
        let column = last.borrow().column + get_token_width(last);
        line.push(create_token("]", column, BUILTIN));
    }
    expr
}

struct Generator<'a> {
    indexed_vars: Vec<String>,
    actor: Option<Expr>,
    vars: Vec<String>,
    code: Vec<String>,
    next_line: String,
    options: &'a GenOptions<'a>,
}

impl Generator<'_> {
    fn is_changed(&self, changed: &Changed, name: &str) -> bool {
        self.vars
            .iter()
            .position(|var| var == name)
            .and_then(|index| changed.count.get(index))
            .is_some_and(|count| *count > 0)
    }

    fn set(&self, changed: &mut Changed, name: &str) -> i64 {
        match self.vars.iter().position(|var| var == name) {
            None => 0,
            Some(index) => {
                changed.count[index] += 1;
                changed.count[index]
            }
        }
    }

    fn unchanged_names(&self, this: &Changed, other: Option<&Changed>) -> Vec<&str> {
        self.vars
            .iter()
            .enumerate()
            .filter(|(index, _)| {
                this.count[*index] == 0 && other.is_none_or(|other| other.count[*index] > 0)
            })
            .map(|(_, var)| var.as_str())
            .collect()
    }

    fn unchanged_lines(&self, this: &Changed, other: Option<&Changed>, width: i64) -> Vec<String> {
        let mut lines = Vec::new();
        let mut current = String::new();
        let mut has_one = false;
        for name in self.unchanged_names(this, other) {
            if has_one {
                current.push_str(", ");
            } else {
                has_one = true;
            }
            if get_java_length(&current) + get_java_length(name) > width {
                if !current.is_empty() {
                    lines.push(current);
                }
                current = name.to_owned();
            } else {
                current.push_str(name);
            }
        }
        if !current.is_empty() {
            lines.push(current);
        }
        lines
    }

    fn add_token(&mut self, token: &str) {
        self.next_line.push_str(token);
    }

    fn end_line(&mut self) {
        if !self.next_line.is_empty() {
            self.code.push(std::mem::take(&mut self.next_line));
        }
    }

    fn add_line(&mut self, line: &str) {
        self.end_line();
        if line.is_empty() {
            self.code.push(String::new());
            return;
        }
        self.add_token(line);
        self.end_line();
    }

    fn add_expr(&mut self, expr: &Expr) {
        let lines = to_string_vector(expr);
        let indent = get_java_length(&self.next_line);
        let mut next = 0;
        if indent != 0 {
            self.next_line
                .push_str(lines.first().map_or("", String::as_str));
            next = 1;
            if lines.len() > 1 {
                self.end_line();
            }
        }
        if lines.len() > 1 {
            let pad = spaces(indent);
            while next < lines.len() - 1 {
                self.code.push(format!("{pad}{}", lines[next]));
                next += 1;
            }
            self.next_line = format!("{pad}{}", lines[next]);
        } else if indent == 0 {
            self.next_line
                .push_str(lines.first().map_or("", String::as_str));
        }
    }

    fn add_subscripts(
        &self,
        expr: &Expr,
        subscript: Option<&Expr>,
        changed: &Changed,
    ) -> Result<Expr, PcalError> {
        let mut result = clone_expr(expr);
        let mut names = Vec::new();
        let mut replacements = Vec::new();
        for token in result.tokens.iter().flatten() {
            let token = token.borrow();
            let prime = token.kind == IDENT && self.is_changed(changed, &token.string);
            let index = subscript.filter(|_| {
                token.kind == ADDED
                    || (token.kind == IDENT && self.indexed_vars.contains(&token.string))
            });
            if (!prime && index.is_none()) || names.contains(&token.string) {
                continue;
            }
            let mut tokens = vec![create_token(&token.string, 0, token.kind)];
            if prime {
                tokens.push(create_token("'", get_java_length(&token.string), BUILTIN));
            }
            let mut replacement = create_normalized_expr(vec![tokens]);
            if let Some(index) = index {
                let mut sub = clone_expr(index);
                prepend_expr(&mut sub, &replacement, 0)?;
                replacement = sub;
            }
            names.push(token.string.clone());
            replacements.push(replacement);
        }
        substitute_expr(&mut result, &replacements, &names, false)?;
        Ok(result)
    }

    fn prime_changed(&self, expr: &Expr, changed: &Changed) -> Result<Expr, PcalError> {
        let subscript = self.actor.as_ref().map(actor_subscript);
        self.add_subscripts(expr, subscript.as_ref(), changed)
    }

    fn gen_labeled_stmt(&mut self, stmt: &StmtRef, action: &str) -> Result<(), PcalError> {
        let borrowed = stmt.borrow();
        let StmtKind::LabeledStmt { stmts, .. } = &borrowed.kind else {
            return Err(bug("Unexpected AST type"));
        };
        let mut prefix = format!("{action} == ");
        let col = get_java_length(&prefix);
        prefix.push_str("/\\ ");
        let def_start = self.code.len();
        let col_after_and = get_java_length(&prefix);
        let mut changed = Changed::new(self.vars.len());
        for stmt in stmts {
            self.gen_stmt(stmt, &mut changed, &prefix)?;
            prefix = format!("{}/\\ ", spaces(col));
        }
        let unchanged = self.unchanged_names(&changed, None);
        if unchanged.len() > 1 {
            let lines = self.unchanged_lines(
                &changed,
                None,
                self.options.wrap_column - col - get_java_length("/\\ UNCHANGED << "),
            );
            let mut line = format!("{}/\\ UNCHANGED << ", spaces(col));
            let here = get_java_length(&line);
            line.push_str(&lines[0]);
            for next in &lines[1..] {
                self.add_line(&line);
                line = format!("{}{next}", spaces(here));
            }
            line.push_str(" >>");
            self.add_token(&line);
        } else if unchanged.len() == 1 {
            let name = unchanged[0];
            if get_java_length(name) > 5 {
                self.add_token(&format!("{}/\\ UNCHANGED {name}", spaces(col)));
            } else {
                self.add_token(&format!("{}/\\ {name}' = {name}", spaces(col)));
            }
        } else if stmts.len() == 1 {
            for index in def_start..self.code.len() {
                let line = &self.code[index];
                let length = get_java_length(line);
                if index == def_start {
                    self.code[index] = format!(
                        "{}{}",
                        java_substring(line, 0, col_after_and - 3),
                        java_substring(line, col_after_and, length)
                    );
                } else if length > 3 {
                    self.code[index] = java_substring(line, 3, length);
                }
            }
        }
        self.add_line("");
        Ok(())
    }

    fn gen_stmt(
        &mut self,
        stmt: &StmtRef,
        changed: &mut Changed,
        prefix: &str,
    ) -> Result<(), PcalError> {
        let borrowed = stmt.borrow();
        match &borrowed.kind {
            StmtKind::Assign { .. } => self.gen_assign(stmt, changed, prefix),
            StmtKind::If { test, then, els } => self.gen_if(test, then, els, changed, prefix),
            StmtKind::When(expr) => {
                self.add_token(prefix);
                let expr = self.prime_changed(expr, changed)?;
                self.add_expr(&expr);
                self.end_line();
                Ok(())
            }
            StmtKind::PrintS(expr) => {
                let expr = self.prime_changed(expr, changed)?;
                self.add_token(&format!("{prefix}PrintT("));
                self.add_expr(&expr);
                self.add_token(")");
                self.end_line();
                Ok(())
            }
            StmtKind::Assert(expr) => {
                let expr = self.prime_changed(expr, changed)?;
                let start = format!("{prefix}Assert(");
                self.add_token(&start);
                self.add_expr(&expr);
                let here = get_java_length(&start);
                let message = format!("\"Failure of assertion at {}.\")", borrowed.pos.location());
                if get_java_length(&self.next_line) + 2 + get_java_length(&message)
                    < self.options.wrap_column
                {
                    self.add_token(&format!(", {message}"));
                } else {
                    self.add_token(", ");
                    self.end_line();
                    self.add_token(&format!("{}{message}", spaces(here)));
                }
                self.end_line();
                Ok(())
            }
            StmtKind::Skip => {
                self.add_token(prefix);
                self.add_token("TRUE");
                self.end_line();
                Ok(())
            }
            StmtKind::Either { ors } => self.gen_either(ors, changed, prefix),
            StmtKind::With {
                var,
                is_eq,
                exp,
                body,
            } => self.gen_with(var, *is_eq, exp, body, changed, prefix),
            other => Err(bug(&format!("Unexpected AST type {}", other.name()))),
        }
    }

    fn gen_assign(
        &mut self,
        stmt: &StmtRef,
        changed: &mut Changed,
        prefix: &str,
    ) -> Result<(), PcalError> {
        let borrowed = stmt.borrow();
        let StmtKind::Assign { ass } = &borrowed.kind else {
            return Err(bug("Unexpected AST type"));
        };
        // The validation's checks sorted the assignments by variable, stably, as SortSass does.
        let mut this_changed = changed.clone();
        let mut sb = String::new();
        self.add_token(prefix);
        let mut index = 0;
        let mut has_multiple_vars = false;
        while index < ass.len() {
            let first = &ass[index];
            if !self.vars.contains(&first.var) {
                return Err(error_at(
                    &format!("Assignment to undeclared variable {}", first.var),
                    first.pos,
                ));
            }
            let first_index = index;
            let mut last_index = index;
            let mut has_no_subscript = false;
            let mut last_has_no_subscript = first.sub.tokens.is_empty();
            while last_index < ass.len() && ass[last_index].var == first.var {
                if last_has_no_subscript {
                    has_no_subscript = true;
                }
                last_index += 1;
                if last_index < ass.len() && ass[last_index].sub.tokens.is_empty() {
                    last_has_no_subscript = true;
                }
            }
            if last_index != ass.len() {
                has_multiple_vars = true;
            }
            last_index -= 1;
            if self.set(&mut this_changed, &first.var) > 1
                || (last_index > first_index && has_no_subscript)
            {
                return Err(error_at(
                    &format!("Multiple assignment to {}", first.var),
                    borrowed.pos,
                ));
            }
            if has_multiple_vars {
                sb.push_str("/\\ ");
            }
            if first_index == last_index {
                let sub = self.prime_changed(&first.sub, changed)?;
                let rhs = self.prime_changed(&first.rhs, changed)?;
                let actor = self.actor.clone().filter(|_| {
                    matches!(first.var.as_str(), "pc" | "stack")
                        || self.indexed_vars.contains(&first.var)
                });
                if actor.is_some() || !first.sub.tokens.is_empty() {
                    sb.push_str(&format!("{}' = [{} EXCEPT !", first.var, first.var));
                    self.add_token(&sb);
                    if let Some(actor) = &actor {
                        self.add_token("[");
                        self.add_expr(actor);
                        self.add_token("]");
                    }
                    self.add_expr(&sub);
                    self.add_token(" = ");
                    self.add_expr(&rhs);
                    self.add_token("]");
                } else {
                    sb.push_str(&format!("{}' = ", first.var));
                    let needs_parens = needs_parentheses(&to_string_vector(&rhs));
                    if needs_parens {
                        sb.push('(');
                    }
                    self.add_token(&sb);
                    self.add_expr(&rhs);
                    if needs_parens {
                        self.add_token(")");
                    }
                }
                sb = String::new();
            } else {
                sb.push_str(&format!("{}' = [{} EXCEPT ", first.var, first.var));
                let mut cc = get_java_length(&sb);
                if index == 0 {
                    cc += get_java_length(prefix);
                }
                for (current, single) in ass
                    .iter()
                    .enumerate()
                    .take(last_index + 1)
                    .skip(first_index)
                {
                    let sub = self.prime_changed(&single.sub, changed)?;
                    let rhs = self.prime_changed(&single.rhs, changed)?;
                    sb.push('!');
                    self.add_token(&sb);
                    if self.indexed_vars.contains(&single.var)
                        && let Some(actor) = self.actor.clone()
                    {
                        self.add_token("[");
                        self.add_expr(&actor);
                        self.add_token("]");
                    }
                    self.add_expr(&sub);
                    self.add_token(" = ");
                    self.add_expr(&rhs);
                    self.add_token(if current == last_index { "]" } else { "," });
                    sb = String::new();
                    if current < last_index {
                        self.end_line();
                        sb.push_str(&spaces(cc));
                    }
                }
            }
            index = last_index + 1;
            if index < ass.len() {
                self.end_line();
                sb.push_str(&spaces(get_java_length(prefix)));
            }
        }
        self.end_line();
        changed.merge(&this_changed);
        Ok(())
    }

    fn gen_if(
        &mut self,
        test: &Expr,
        then: &[StmtRef],
        els: &[StmtRef],
        changed: &mut Changed,
        prefix: &str,
    ) -> Result<(), PcalError> {
        let mut then_changed = changed.clone();
        let mut else_changed = changed.clone();
        let test = self.prime_changed(test, changed)?;
        let start = format!("{prefix}IF ");
        let here = get_java_length(&start);
        self.add_token(&start);
        self.add_expr(&test);
        self.end_line();
        let mut sb = format!("{}THEN ", spaces(here));
        let here = get_java_length(&sb);
        sb.push_str("/\\ ");
        for stmt in then {
            self.gen_stmt(stmt, &mut then_changed, &sb)?;
            sb = format!("{}/\\ ", spaces(here));
        }
        let mut line_unchanged_then = self.code.len();
        self.add_line(&sb);
        let mut sb = format!("{}ELSE ", spaces(here - 5));
        let here = get_java_length(&sb);
        if els.is_empty() {
            sb.push_str("/\\ TRUE");
            self.add_line(&sb);
            sb = format!("{}/\\ ", spaces(here));
        } else {
            sb.push_str("/\\ ");
            for stmt in els {
                self.gen_stmt(stmt, &mut else_changed, &sb)?;
                sb = format!("{}/\\ ", spaces(here));
            }
        }
        let else_unchanged = self.unchanged_names(&else_changed, Some(&then_changed));
        if else_unchanged.len() > 1 {
            let width =
                self.options.wrap_column - get_java_length(&sb) - get_java_length("UNCHANGED << ");
            let lines = self.unchanged_lines(&else_changed, Some(&then_changed), width);
            sb.push_str("UNCHANGED << ");
            let cc = get_java_length(&sb);
            sb.push_str(&lines[0]);
            for next in &lines[1..] {
                self.add_line(&sb);
                sb = format!("{}{next}", spaces(cc));
            }
            sb.push_str(" >>");
            self.add_token(&sb);
            self.end_line();
        } else if else_unchanged.len() == 1 {
            let name = else_unchanged[0];
            if get_java_length(name) > 5 {
                sb.push_str(&format!("UNCHANGED {name}"));
            } else {
                sb.push_str(&format!("{name}' = {name}"));
            }
            self.add_token(&sb);
            self.end_line();
        }
        let mut sb = self.code.remove(line_unchanged_then);
        let then_unchanged = self.unchanged_names(&then_changed, Some(&else_changed));
        if then_unchanged.len() > 1 {
            let width =
                self.options.wrap_column - get_java_length(&sb) - get_java_length("UNCHANGED << ");
            let lines = self.unchanged_lines(&then_changed, Some(&else_changed), width);
            sb.push_str("UNCHANGED << ");
            let cc = get_java_length(&sb);
            sb.push_str(&lines[0]);
            for next in &lines[1..] {
                self.code.insert(line_unchanged_then, sb);
                line_unchanged_then += 1;
                sb = format!("{}{next}", spaces(cc));
            }
            sb.push_str(" >>");
            self.code.insert(line_unchanged_then, sb);
        } else if then_unchanged.len() == 1 {
            let name = then_unchanged[0];
            if get_java_length(name) > 5 {
                sb.push_str(&format!("UNCHANGED {name}"));
            } else {
                sb.push_str(&format!("{name}' = {name}"));
            }
            self.code.insert(line_unchanged_then, sb);
        }
        changed.merge(&then_changed);
        changed.merge(&else_changed);
        Ok(())
    }

    fn gen_either(
        &mut self,
        ors: &[Vec<StmtRef>],
        changed: &mut Changed,
        prefix: &str,
    ) -> Result<(), PcalError> {
        let mut all_changed = changed.clone();
        let mut or_changed = Vec::new();
        let mut unchanged_lines = Vec::new();
        let prefix_indent = get_java_length(prefix);
        let here = prefix_indent + get_java_length("\\/ ");
        for (index, or) in ors.iter().enumerate() {
            let mut sb = if index == 0 {
                format!("{prefix}\\/ ")
            } else {
                format!("{}\\/ ", spaces(prefix_indent))
            };
            sb.push_str("/\\ ");
            let mut clause_changed = changed.clone();
            for stmt in or {
                self.gen_stmt(stmt, &mut clause_changed, &sb)?;
                sb = format!("{}/\\ ", spaces(here));
            }
            all_changed.merge(&clause_changed);
            or_changed.push(clause_changed);
            unchanged_lines.push(self.code.len());
            self.add_line("Replace by UNCHANGED");
        }
        for index in (0..ors.len()).rev() {
            let line = unchanged_lines[index];
            self.code.remove(line);
            let names = self.unchanged_names(&or_changed[index], Some(&all_changed));
            let joined = names.join(", ");
            if names.len() > 1 {
                self.code
                    .insert(line, format!("{}/\\ UNCHANGED <<{joined}>>", spaces(here)));
            } else if names.len() == 1 {
                if get_java_length(&joined) > 5 {
                    self.code
                        .insert(line, format!("{}/\\ UNCHANGED {joined}", spaces(here)));
                } else {
                    self.code
                        .insert(line, format!("{}/\\ {joined}' = {joined}", spaces(here)));
                }
            }
        }
        changed.merge(&all_changed);
        Ok(())
    }

    fn gen_with(
        &mut self,
        var: &str,
        is_eq: bool,
        exp: &Expr,
        body: &[StmtRef],
        changed: &mut Changed,
        prefix: &str,
    ) -> Result<(), PcalError> {
        let col = get_java_length(prefix);
        let exp = self.prime_changed(exp, changed)?;
        if is_eq {
            self.add_token(&format!("{prefix}LET {var} == "));
            self.add_expr(&exp);
            self.add_token(" IN");
        } else {
            self.add_token(&format!("{prefix}\\E {var} \\in "));
            self.add_expr(&exp);
            self.add_token(":");
        }
        self.end_line();
        let mut sb = spaces(col + 2);
        if body.len() > 1 {
            sb.push_str("/\\ ");
        }
        for stmt in body {
            self.gen_stmt(stmt, changed, &sb)?;
            sb = format!("{}/\\ ", spaces(col + 2));
        }
        Ok(())
    }

    fn gen_body(&mut self, body: &[StmtRef], name: &str, has_self: bool) -> Result<(), PcalError> {
        for stmt in body {
            let mut action = if self.options.omit_pc {
                name.to_owned()
            } else {
                get_label(stmt)
            };
            if has_self {
                action.push_str("(self)");
            }
            self.gen_labeled_stmt(stmt, &action)?;
        }
        Ok(())
    }
}

pub fn generate(
    ast: &Algorithm,
    exploded: &ExplodedAlgorithm,
    options: &GenOptions,
) -> Result<Vec<String>, PcalError> {
    let mut generator = Generator {
        indexed_vars: indexed_variables(ast),
        actor: None,
        vars: Vec::new(),
        code: exploded.renaming_report.clone(),
        next_line: String::new(),
        options,
    };
    generator.gen_vars_and_defs(ast)?;
    generator.gen_init(ast)?;
    let multiprocess = matches!(ast.body, AlgorithmBody::Multiprocess(_));
    for (procedure, body) in ast.prcds.iter().zip(&exploded.procedure_bodies) {
        generator.actor = multiprocess.then(self_expr);
        generator.gen_body(body, &procedure.name, multiprocess)?;
        generator.gen_action_disjunction(&procedure.name, multiprocess, body);
    }
    match &ast.body {
        AlgorithmBody::Uniprocess(_) => {
            let [body] = exploded.bodies.as_slice() else {
                return Err(bug("Unexpected uniprocess bodies"));
            };
            generator.gen_body(body, "Next", false)?;
            generator.gen_next(ast, body);
        }
        AlgorithmBody::Multiprocess(processes) => {
            for (process, body) in processes.iter().zip(&exploded.bodies) {
                generator.actor = Some(if process.is_eq {
                    process.id.clone()
                } else {
                    self_expr()
                });
                generator.gen_body(body, &process.name, !process.is_eq)?;
                generator.gen_action_disjunction(&process.name, !process.is_eq, body);
            }
            generator.gen_next(ast, &[]);
        }
    }
    generator.gen_spec(ast, exploded)?;
    generator.gen_termination(ast);
    generator.end_line();
    Ok(generator.code)
}
