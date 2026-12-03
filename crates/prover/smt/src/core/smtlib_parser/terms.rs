use super::*;

enum Annotation {
    Pattern,
    NoPattern,
}

enum Task<'a> {
    Term(Option<SExprId>),
    Arg(SExprId),
    App(&'a str, usize, Option<Sort>),
    BindLet(Vec<&'a str>, Option<SExprId>),
    LeaveLet,
    Name(&'a str, usize),
    Pattern(usize),
    CheckBool(usize),
    Label(&'a str, &'a str, usize),
    NoPattern,
    Quantifier {
        data: QuantifierData,
        bound: Vec<Expr>,
        annotations: Vec<Annotation>,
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
            if value.is_none() && key != ":named" {
                return Err(SmtError::Parse("expected an attribute value".into()));
            }
            attrs.push((key, value));
        }
        Ok(attrs)
    }

    fn label(
        &self,
        key: &'a str,
        value: Option<SExprId>,
        offset: usize,
    ) -> Result<Task<'a>, SmtError> {
        let name = self.identifier(value)?;
        Ok(Task::Label(key, name, offset))
    }

    fn apply_label(
        &mut self,
        m: &mut AstManager,
        key: &'a str,
        name: &'a str,
        expr: Expr,
    ) -> Result<Expr, SmtError> {
        expect_bool(m, expr)?;
        self.unmetered_annotations = true;
        match self.labels {
            Labels::Application => {
                let decl = *self.label_decls.entry((key, name)).or_insert_with(|| {
                    m.mk_func_decl(
                        SmtSymbol::Name(key[1..].into()),
                        &[SORT_BOOL],
                        SORT_BOOL,
                        false,
                    )
                });
                m.mk_app(decl, &[expr], SORT_BOOL)
            }
            Labels::Nnf => Ok(expr),
            Labels::Horn => {
                // The Horn tactic registers predicates before removing labels from rules.
                let mut todo = vec![expr];
                let mut seen = HashSet::new();
                while let Some(term) = todo.pop() {
                    if !seen.insert(term) {
                        continue;
                    }
                    if m.is_uninterpreted(term) || m.kinds[term as usize] == KIND_QUANTIFIER {
                        return Err(SmtError::Unsupported(
                            "predicate or quantifier under a Horn label".into(),
                        ));
                    }
                    todo.extend(m.get_arg_slice(term));
                }
                Ok(expr)
            }
            Labels::Unsupported => {
                Err(SmtError::Unsupported("label in the selected tactic".into()))
            }
        }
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
        if (matches!(head, "true" | "false") && self.functions(head).next().is_none())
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
        let mut after_body = vec![Task::CheckBool(0)];
        let mut annotations = Vec::new();
        let mut weight = 1;
        let mut qid = String::new();
        if let Some(attrs) = self
            .get_list(body)
            .filter(|attrs| self.get_symbol(attrs.first().copied()) == Some("!"))
        {
            body = attrs.get(1).copied();
            for (key, value) in self.attributes(attrs)? {
                match key {
                    ":lblpos" | ":lblneg" => {
                        after_body.push(self.label(key, value, annotations.len())?)
                    }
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
                        weight = unsigned as i32;
                    }
                    ":qid" => qid = self.identifier(value)?.to_string(),
                    ":skolemid" => {
                        self.identifier(value)?;
                    }
                    ":pattern" => {
                        if self.schedule_pattern(m, value, &mut after_body)? {
                            annotations.push(Annotation::Pattern);
                        }
                    }
                    ":no-pattern" => {
                        self.unmetered_annotations = true;
                        after_body.push(Task::Term(value));
                        after_body.push(Task::NoPattern);
                        annotations.push(Annotation::NoPattern);
                    }
                    ":named" => {
                        let name = self.identifier(value)?;
                        after_body.push(Task::Name(name, annotations.len()));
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
                no_patterns: Vec::new(),
                patterns: Vec::new(),
                weight,
                qid,
            },
            bound,
            annotations,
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
                let expr = self.user_application(m, name, &[], Some(range))?;
                if m.sorts[expr as usize] != range {
                    return Err(SmtError::Parse(format!("sort mismatch for {name}")));
                }
                results.push(expr);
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
                        ":named" => tasks.push(Task::Name(self.identifier(value)?, 0)),
                        ":lblpos" | ":lblneg" => tasks.push(self.label(key, value, 0)?),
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
                Task::Name(name, offset) => {
                    let expr = results[results.len() - 1 - offset];
                    if !m.is_ground(expr) {
                        return Err(SmtError::Parse(
                            "named expression contains free variables".into(),
                        ));
                    }
                    m.inc_ref(expr);
                    m.mk_macro(name, expr);
                    self.declare_function(
                        m,
                        name,
                        Function::definition(Vec::new(), m.sorts[expr as usize], expr),
                    )?;
                }
                Task::Label(key, name, offset) => {
                    let index = results.len() - 1 - offset;
                    results[index] = self.apply_label(m, key, name, results[index])?;
                }
                Task::CheckBool(offset) => {
                    expect_bool(m, results[results.len() - 1 - offset])?;
                }
                Task::NoPattern => {
                    m.inc_ref(*results.last().unwrap());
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
                    annotations,
                } => {
                    self.leave_vars(bound.len());
                    let terms = results.split_off(results.len() - annotations.len());
                    data.body = results.pop().unwrap();
                    let mut pats = Vec::new();
                    for (annotation, term) in annotations.into_iter().zip(terms) {
                        match annotation {
                            Annotation::Pattern => pats.push(term),
                            Annotation::NoPattern => data.no_patterns.push(term),
                        }
                    }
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
                    pats.extend(&data.no_patterns);
                    results.push(m.mk_quantifier(data)?);
                    for term in pats.into_iter().chain(bound) {
                        m.dec_ref(term)?;
                    }
                }
            }
        }
        Ok(results[0])
    }
}
