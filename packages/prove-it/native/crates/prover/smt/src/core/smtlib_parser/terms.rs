use super::*;

enum Task<'a> {
    Term(Option<SExprId>),
    Arg(SExprId),
    App(&'a str, usize, Option<Sort>),
    BindLet(Vec<&'a str>, Option<SExprId>),
    LeaveLet,
    Name(&'a str),
    Pattern(usize),
    CheckBody,
    Quantifier {
        data: QuantifierData,
        bound: Vec<Expr>,
        patterns: usize,
    },
}

impl<'a> SmtlibParser<'a> {
    fn attributes(&self, list: &'a [SExprId]) -> Result<Vec<(&'a str, Option<SExprId>)>, SmtError> {
        let mut index = 2;
        let mut attrs = Vec::new();
        while index < list.len() {
            let SExpr::Symbol(key) = self.nodes[list[index]] else {
                return Err(SmtError::Parse("expected an attribute keyword".into()));
            };
            if !key.starts_with(':') {
                return Err(SmtError::Parse("expected an attribute keyword".into()));
            }
            index += 1;
            let value = list
                .get(index)
                .copied()
                .filter(|id| !matches!(self.nodes[*id], SExpr::Symbol(v) if v.starts_with(':')));
            index += usize::from(value.is_some());
            if matches!(key, ":lblpos" | ":lblneg") {
                return Err(SmtError::Unsupported(format!("label attribute {key}")));
            }
            if value.is_none() && key != ":named" {
                return Err(SmtError::Parse("expected an attribute value".into()));
            }
            attrs.push((key, value));
        }
        Ok(attrs)
    }

    fn schedule_pattern(
        &self,
        m: &AstManager,
        value: Option<SExprId>,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<bool, SmtError> {
        let Some((head, rest)) = self.get_list(value).and_then(|list| list.split_first()) else {
            return Ok(false);
        };
        if self.get_list(Some(*head)).is_some() {
            tasks.extend(
                std::iter::once(*head)
                    .chain(rest.iter().copied())
                    .map(|id| Task::Term(Some(id))),
            );
            tasks.push(Task::Pattern(rest.len() + 1));
            return Ok(true);
        }
        let head = self.expect_symbol(Some(*head))?;
        if matches!(head, "true" | "false")
            || self.functions(head).any(|f| match f {
                Function::Decl(d) => m.func_decls[*d as usize].domain.is_empty(),
                Function::Definition { domain, .. } => domain.is_empty(),
            })
        {
            return Ok(false);
        }
        tasks.push(Task::Term(value));
        tasks.push(Task::Pattern(1));
        Ok(true)
    }

    fn enter_quantifier(
        &mut self,
        m: &mut AstManager,
        list: &'a [SExprId],
        is_forall: bool,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<(), SmtError> {
        let (names, sorts) = self.sorted_vars(m, list.get(1).copied())?;
        if sorts.is_empty() || list.len() > 3 {
            return Err(SmtError::Parse("invalid quantifier".into()));
        }
        let mut bound = Vec::with_capacity(sorts.len());
        for (index, sort) in sorts.iter().enumerate() {
            bound.push(m.mk_var((sorts.len() - 1 - index) as i32, *sort));
        }
        for var in &bound {
            m.inc_ref(*var);
        }
        let mut body = list.get(2).copied();
        let mut after_body = vec![Task::CheckBody];
        let mut patterns = 0;
        let mut weight = 1;
        let mut qid = String::new();
        if let Some(attrs) = self
            .get_list(body)
            .filter(|attrs| self.get_symbol(attrs.first().copied()) == Some("!"))
        {
            body = attrs.get(1).copied();
            for (key, value) in self.attributes(attrs)? {
                match key {
                    ":weight" => {
                        let digits = match value.map(|id| &self.nodes[id]) {
                            Some(SExpr::Symbol(text)) if is_digits(text) => text,
                            _ => {
                                return Err(SmtError::Parse(
                                    "expected an unsigned quantifier weight".into(),
                                ));
                            }
                        };
                        let unsigned: u32 = digits
                            .parse()
                            .map_err(|_| SmtError::Parse("invalid quantifier weight".into()))?;
                        weight = i32::try_from(unsigned).map_err(|_| {
                            SmtError::Unsupported("quantifier weight exceeds i32".into())
                        })?;
                    }
                    ":qid" => qid = self.identifier(value)?.to_string(),
                    ":skolemid" => {
                        self.identifier(value)?;
                    }
                    ":pattern" => {
                        patterns +=
                            usize::from(self.schedule_pattern(m, value, &mut after_body)?);
                    }
                    ":no-pattern" => {
                        return Err(SmtError::Unsupported("quantifier :no-pattern".into()));
                    }
                    ":named" => {
                        let name = self.identifier(value)?;
                        after_body.insert(0, Task::Name(name));
                    }
                    _ => {}
                }
            }
        }
        tasks.push(Task::Quantifier {
            data: QuantifierData {
                is_forall,
                sorts,
                names: names
                    .into_iter()
                    .map(|s| SmtSymbol::Name(s.into()))
                    .collect(),
                body: -1,
                patterns: Vec::new(),
                weight,
                qid,
            },
            bound,
            patterns,
        });
        tasks.extend(after_body.into_iter().rev());
        tasks.push(Task::Term(body));
        Ok(())
    }

    fn qualified_identifier(
        &mut self,
        m: &mut AstManager,
        list: &[SExprId],
    ) -> Result<(&'a str, Sort), SmtError> {
        let [head, name, sort] = *list else {
            return Err(SmtError::Parse("expected a symbol".into()));
        };
        if self.get_symbol(Some(head)) != Some("as") {
            return Err(SmtError::Parse("expected a symbol".into()));
        }
        Ok((
            self.expect_symbol(Some(name))?,
            self.parse_sort(m, Some(sort))?,
        ))
    }

    fn enter_term(
        &mut self,
        m: &mut AstManager,
        id: Option<SExprId>,
        tasks: &mut Vec<Task<'a>>,
        results: &mut Vec<Expr>,
    ) -> Result<(), SmtError> {
        let id = id.ok_or_else(|| SmtError::Parse("expected a term".into()))?;
        let list = match &self.nodes[id] {
            SExpr::Symbol(name) => {
                results.push(self.parse_symbol(m, name)?);
                return Ok(());
            }
            SExpr::List(list) => list,
        };
        if let Some(qualified) = self.get_list(list.first().copied()) {
            let (name, range) = self.qualified_identifier(m, qualified)?;
            tasks.push(Task::App(name, list.len() - 1, Some(range)));
            tasks.extend(list[1..].iter().rev().map(|id| Task::Arg(*id)));
            return Ok(());
        }
        let head = self.expect_symbol(list.first().copied())?;
        match head {
            "as" => {
                let (name, range) = self.qualified_identifier(m, list)?;
                results.push(self.user_application(m, name, &[], Some(range))?);
            }
            "forall" | "exists" => self.enter_quantifier(m, list, head == "forall", tasks)?,
            "let" => {
                let mut names = Vec::new();
                let mut terms = Vec::new();
                for binding in self.expect_list(list.get(1).copied())? {
                    let pair = self.expect_list(Some(*binding))?;
                    let name = self.identifier(pair.first().copied())?;
                    if pair.len() > 2 || list.len() > 3 {
                        return Err(SmtError::Parse("invalid let binding".into()));
                    }
                    names.push(name);
                    terms.push(Task::Term(pair.get(1).copied()));
                }
                tasks.push(Task::BindLet(names, list.get(2).copied()));
                tasks.extend(terms.into_iter().rev());
            }
            "!" => {
                for (key, value) in self.attributes(list)?.into_iter().rev() {
                    match key {
                        ":named" => tasks.push(Task::Name(self.identifier(value)?)),
                        ":pattern" | ":weight" | ":qid" | ":skolemid" | ":no-pattern" => {
                            return Err(SmtError::Parse(format!(
                                "quantifier attribute {key} outside a quantifier"
                            )));
                        }
                        _ => {}
                    }
                }
                tasks.push(Task::Term(list.get(1).copied()));
            }
            _ => {
                tasks.push(Task::App(head, list.len() - 1, None));
                tasks.extend(list[1..].iter().rev().map(|id| Task::Arg(*id)));
            }
        }
        Ok(())
    }

    pub(super) fn parse_term(
        &mut self,
        m: &mut AstManager,
        id: Option<SExprId>,
    ) -> Result<Expr, SmtError> {
        let mut tasks = vec![Task::Term(id)];
        let mut results = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Term(id) => self.enter_term(m, id, &mut tasks, &mut results)?,
                Task::Arg(id) => {
                    m.limit.check_time()?;
                    self.enter_term(m, Some(id), &mut tasks, &mut results)?;
                }
                Task::App(name, count, range) => {
                    m.limit.check_time()?;
                    let start = results.len() - count;
                    let expr = if range.is_some() {
                        self.user_application(m, name, &results[start..], range)?
                    } else {
                        self.parse_app(m, name, &results[start..])?
                    };
                    results.truncate(start);
                    results.push(expr);
                }
                Task::BindLet(names, body) => {
                    let start = results.len() - names.len();
                    let depth = self.depth;
                    self.push_scope(
                        names,
                        results
                            .drain(start..)
                            .map(|expr| Binding::Let { depth, expr }),
                    );
                    tasks.push(Task::LeaveLet);
                    tasks.push(Task::Term(body));
                }
                Task::LeaveLet => {
                    self.pop_scope();
                }
                Task::Name(name) => {
                    let expr = *results.last().unwrap();
                    if !m.is_ground(expr) {
                        return Err(SmtError::Parse(
                            "named expression contains free variables".into(),
                        ));
                    }
                    if self.functions(name).next().is_some() {
                        return Err(SmtError::Parse(format!("{name} is already declared")));
                    }
                    m.inc_ref(expr);
                    m.mk_macro(name, expr);
                    self.declare_function(
                        m,
                        name,
                        Function::Definition {
                            domain: Vec::new(),
                            body: expr,
                        },
                    )?;
                }
                Task::CheckBody => {
                    expect_bool(m, *results.last().unwrap())?;
                }
                Task::Pattern(count) => {
                    let start = results.len() - count;
                    let pattern = m.mk_pattern(&results[start..])?;
                    m.inc_ref(pattern);
                    results.truncate(start);
                    results.push(pattern);
                }
                Task::Quantifier {
                    mut data,
                    bound,
                    patterns,
                } => {
                    self.leave_vars(bound.len());
                    let mut pats = results.split_off(results.len() - patterns);
                    data.body = results.pop().unwrap();
                    let mut num_kept = 0;
                    for index in 0..pats.len() {
                        let pat = pats[index];
                        if is_valid_pattern(m, pat, bound.len())? {
                            m.inc_ref(pat);
                            m.dec_ref(pats[num_kept])?;
                            pats[num_kept] = pat;
                            num_kept += 1;
                        }
                    }
                    for pat in pats.drain(num_kept..) {
                        m.dec_ref(pat)?;
                    }
                    data.patterns.clone_from(&pats);
                    results.push(m.mk_quantifier(data)?);
                    for var in pats.into_iter().chain(bound) {
                        m.dec_ref(var)?;
                    }
                }
            }
        }
        Ok(results[0])
    }
}
