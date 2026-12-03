use super::{MethodParser, MethodText, OuterTokenKind, read_fact_ref, syntax_error};
use crate::error::{Res, error_exn};
use crate::isar::induct::{Arguments, InductionTerm, Kind, RuleSpec};
use crate::isar::theory::checked_binding;

impl MethodParser<'_> {
    fn inst_token(&mut self) -> Res<String> {
        let token = self
            .peek()
            .filter(|t| t.kind != OuterTokenKind::Symbol)
            .ok_or_else(|| syntax_error(self.peek()))?;
        let text = token.text.clone();
        self.position += 1;
        Ok(text)
    }

    fn inst_group_end(&self) -> bool {
        self.is_symbol(":", 1)
            || self.peek().is_none_or(|t| {
                (t.kind == OuterTokenKind::Word && t.text == "and")
                    || (t.kind == OuterTokenKind::Symbol && t.text != "(")
            })
    }

    fn inst_group(&mut self, kind: Kind) -> Res<Vec<InductionTerm>> {
        let mut terms = Vec::new();
        while !self.inst_group_end() {
            let direct = kind == Kind::Induct && self.is_symbol("(", 0);
            self.position += usize::from(direct);
            let mut text = self.inst_token()?;
            let mut definition = None;
            if kind == Kind::Induct && !direct {
                let mark = if self.is_symbol("=", 0) && self.is_symbol("=", 1) {
                    2
                } else if self.is_symbol("\\", 0)
                    && self.is_symbol("<", 1)
                    && self
                        .token_at(self.position + 2)
                        .is_some_and(|t| t.text == "equiv")
                    && self.is_symbol(">", 3)
                {
                    4
                } else {
                    0
                };
                if mark > 0 {
                    definition = Some(checked_binding(text)?);
                    self.position += mark;
                    text = self.inst_token()?;
                }
            }
            if direct {
                self.expect_symbol(")")?;
            }
            terms.push(InductionTerm {
                text,
                definition,
                direct,
            });
        }
        Ok(terms)
    }

    pub(super) fn induction(&mut self, name: &str, has_args: bool) -> Res<MethodText> {
        let kind = match name {
            "cases" => Kind::Cases,
            "coinduct" => Kind::Coinduct,
            _ => Kind::Induct,
        };
        let mut args = Arguments::new(kind);
        if !has_args {
            return Ok(MethodText::Induct(args));
        }
        if kind != Kind::Coinduct
            && self.is_symbol("(", 0)
            && self
                .token_at(self.position + 1)
                .is_some_and(|t| t.text == "no_simp")
            && self.is_symbol(")", 2)
        {
            self.position += 3;
            args.no_simp = true;
        }
        loop {
            let terms = self.inst_group(kind)?;
            let and = self
                .peek()
                .is_some_and(|t| t.kind == OuterTokenKind::Word && t.text == "and");
            if !terms.is_empty() || and || !args.insts.is_empty() {
                args.insts.push(terms);
            }
            if !and || kind == Kind::Coinduct {
                break;
            }
            self.position += 1;
        }
        if kind == Kind::Induct
            && self.peek().is_some_and(|t| t.text == "arbitrary")
            && self.is_symbol(":", 1)
        {
            self.position += 2;
            loop {
                let mut group = Vec::new();
                while !self.inst_group_end() {
                    group.push(self.inst_token()?);
                }
                args.arbitrary.push(group);
                if !self
                    .peek()
                    .is_some_and(|t| t.kind == OuterTokenKind::Word && t.text == "and")
                {
                    break;
                }
                self.position += 1;
            }
        }
        if kind != Kind::Cases
            && self.peek().is_some_and(|t| t.text == "taking")
            && self.is_symbol(":", 1)
        {
            self.position += 2;
            while !self.inst_group_end() {
                args.taking.push(self.inst_token()?);
            }
            if args.taking.is_empty() {
                return Err(syntax_error(self.peek()));
            }
        }
        if self.is_symbol(":", 1) {
            let key = self.word()?;
            self.expect_symbol(":")?;
            args.rule = Some(match key.as_str() {
                "rule" => {
                    let mut refs = vec![read_fact_ref(self.tokens, &mut self.position)?];
                    while self
                        .peek()
                        .is_some_and(|t| t.kind != OuterTokenKind::Symbol)
                    {
                        refs.push(read_fact_ref(self.tokens, &mut self.position)?);
                    }
                    RuleSpec::Facts(refs)
                }
                "set" | "pred" | "type" => RuleSpec::Named {
                    key,
                    name: self.inst_token()?,
                },
                _ => return Err(error_exn(format!("Unknown {name} rule section: {key}"))),
            });
        }
        Ok(MethodText::Induct(args))
    }
}
