//! Whether `format_obligation` prints an obligation, decided without building its text.

use crate::expression::{
    Bound, BoundDomain, Builtin, DefnCore, ExceptPoint, Expr, ExprCore, Hyp, HypCore, Selector,
    Sequent, Visibility, get_hyp_name,
};
use crate::operators::{Fixity, get_fixity, get_standard_fixity};
use crate::printer::is_elided;

/// False where the printer may refuse the sequent: only the printer knows the names it gives to
/// shadowing binders, so an operator that one renames counts as if it kept its name.
pub fn is_surely_printable(sequent: &Sequent) -> bool {
    Checker { names: Vec::new() }.check_sequent(sequent)
}

struct Checker<'a> {
    names: Vec<&'a str>,
}

fn takes(fixity: Fixity, count: usize) -> bool {
    match fixity {
        Fixity::Nonfix => true,
        Fixity::Prefix | Fixity::Postfix => count <= 1,
        Fixity::InfixLeft | Fixity::InfixNon | Fixity::InfixRight => count == 0 || count == 2,
    }
}

impl<'a> Checker<'a> {
    fn within(
        &mut self,
        names: impl Iterator<Item = &'a str>,
        check: impl FnOnce(&mut Self) -> bool,
    ) -> bool {
        let depth = self.names.len();
        self.names.extend(names);
        let is_printable = check(self);
        self.names.truncate(depth);
        is_printable
    }

    fn check_sequent(&mut self, sequent: &'a Sequent) -> bool {
        self.within(std::iter::empty(), |checker| {
            sequent.context.iter().all(|hyp| checker.check_hyp(hyp))
                && checker.check(&sequent.active)
        })
    }

    fn check_hyp(&mut self, hyp: &'a Hyp) -> bool {
        let is_printable = is_elided(hyp)
            || match &hyp.core {
                HypCore::Fresh {
                    domain: Some(domain),
                    domain_visibility: Visibility::Visible,
                    ..
                } => self.check(domain),
                HypCore::Fresh { .. } | HypCore::Flex { .. } => true,
                HypCore::Defn { definition, .. } => self.check_definition(&definition.core),
                HypCore::Fact { expression, .. } => self.check(expression),
            };
        self.names.push(get_hyp_name(hyp).unwrap_or(""));
        is_printable
    }

    fn check_definition(&mut self, definition: &'a DefnCore) -> bool {
        match definition {
            DefnCore::Operator { body, .. } | DefnCore::Bpragma { body, .. } => self.check(body),
            DefnCore::Instance { instance, .. } => {
                self.within(instance.args.iter().map(String::as_str), |checker| {
                    instance
                        .substitutions
                        .iter()
                        .all(|entry| checker.check(&entry.expression))
                })
            }
            DefnCore::Recursive { .. } => true,
        }
    }

    fn check_bounds(&mut self, bounds: &'a [Bound], body: &'a Expr) -> bool {
        bounds.iter().all(|bound| match &bound.domain {
            BoundDomain::Domain(domain) => self.check(domain),
            BoundDomain::Ditto | BoundDomain::NoDomain => true,
        }) && self.within(bounds.iter().map(|bound| bound.name.as_str()), |checker| {
            checker.check(body)
        })
    }

    fn check_all(&mut self, expressions: impl IntoIterator<Item = &'a Expr>) -> bool {
        expressions
            .into_iter()
            .all(|expression| self.check(expression))
    }

    fn check_apply(&mut self, operator: &'a Expr, args: &'a [Expr]) -> bool {
        let is_operator_printable = match &operator.core {
            ExprCore::Lambda { .. } | ExprCore::Bang { .. } => self.check(operator),
            ExprCore::Internal {
                builtin: Builtin::Irregular,
            } if args.len() == 1 => true,
            ExprCore::Internal { builtin } => takes(get_standard_fixity(*builtin), args.len()),
            ExprCore::Opaque { name } => takes(get_fixity(name), args.len()),
            ExprCore::Ix { index } => {
                let name = usize::try_from(*index)
                    .ok()
                    .filter(|index| *index > 0)
                    .and_then(|index| self.names.len().checked_sub(index))
                    .map_or("", |position| self.names[position]);
                takes(get_fixity(name), args.len())
            }
            _ => false,
        };
        is_operator_printable && self.check_all(args)
    }

    fn check(&mut self, expression: &'a Expr) -> bool {
        match &expression.core {
            ExprCore::Ix { .. }
            | ExprCore::Opaque { .. }
            | ExprCore::Internal { .. }
            | ExprCore::String { .. }
            | ExprCore::Num { .. }
            | ExprCore::At { .. } => true,
            ExprCore::Apply { operator, args } => self.check_apply(operator, args),
            ExprCore::Product { factors } => !factors.is_empty() && self.check_all(factors),
            ExprCore::Lambda { params, body } => self
                .within(params.iter().map(|param| param.name.as_str()), |checker| {
                    checker.check(body)
                }),
            ExprCore::Tquant { names, body, .. } => self
                .within(names.iter().map(String::as_str), |checker| {
                    checker.check(body)
                }),
            ExprCore::Sequent { sequent } => self.check_sequent(sequent),
            ExprCore::Let { definitions, body } => self.within(std::iter::empty(), |checker| {
                definitions.iter().all(|definition| {
                    let is_printable = checker.check_definition(&definition.core);
                    checker.names.push(match &definition.core {
                        DefnCore::Recursive { name, .. }
                        | DefnCore::Operator { name, .. }
                        | DefnCore::Instance { name, .. }
                        | DefnCore::Bpragma { name, .. } => name,
                    });
                    is_printable
                }) && checker.check(body)
            }),
            ExprCore::Quant { bounds, body, .. }
            | ExprCore::Fcn { bounds, body }
            | ExprCore::SetOf {
                element: body,
                bounds,
            } => self.check_bounds(bounds, body),
            ExprCore::Choose { name, domain, body } => {
                self.check_all(domain)
                    && self.within(std::iter::once(name.as_str()), |checker| {
                        checker.check(body)
                    })
            }
            ExprCore::SetSt { name, domain, body } => {
                self.check(domain)
                    && self.within(std::iter::once(name.as_str()), |checker| {
                        checker.check(body)
                    })
            }
            ExprCore::Bang {
                expression,
                selectors,
            } => {
                self.check(expression)
                    && selectors.iter().all(|selector| match selector {
                        Selector::Instance(args) | Selector::Label { args, .. } => {
                            self.check_all(args)
                        }
                        _ => true,
                    })
            }
            ExprCore::With { expression, .. }
            | ExprCore::Dot { expression, .. }
            | ExprCore::Parens { expression, .. } => self.check(expression),
            ExprCore::If {
                condition,
                consequent,
                alternative,
            } => self.check_all([condition, consequent, alternative]),
            ExprCore::List { items, .. }
            | ExprCore::SetEnum { elements: items }
            | ExprCore::Tuple { elements: items } => self.check_all(items),
            ExprCore::FcnApp { function, args } => self.check(function) && self.check_all(args),
            ExprCore::Arrow { domain, range } => self.check_all([domain, range]),
            ExprCore::Rect { fields } | ExprCore::Record { fields } => {
                self.check_all(fields.iter().map(|field| &field.value))
            }
            ExprCore::Except { function, specs } => {
                self.check(function)
                    && specs.iter().all(|spec| {
                        self.check(&spec.value)
                            && spec.trail.iter().all(|point| match point {
                                ExceptPoint::Apply(key) => self.check(key),
                                ExceptPoint::Dot(_) => true,
                            })
                    })
            }
            ExprCore::Sub {
                action, subscript, ..
            }
            | ExprCore::Tsub {
                action, subscript, ..
            }
            | ExprCore::Fair {
                action, subscript, ..
            } => self.check_all([action, subscript]),
            ExprCore::Case { arms, other } => {
                arms.iter()
                    .all(|arm| self.check_all([&arm.condition, &arm.body]))
                    && self.check_all(other)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expression::{
        Defn, Level, Param, Quantifier, Time, expr, get_bounded_fresh, get_fact, get_fresh,
        get_local_defn, to_index,
    };
    use crate::printer::format_obligation;

    struct Random(u64);

    impl Random {
        fn pick(&mut self, count: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % count as u64).unwrap_or(0)
        }

        fn name(&mut self) -> String {
            ["x", "y", "F", "+", "-", "'", "SUBSET", "\\X", "\\leq"][self.pick(9)].to_owned()
        }

        fn exprs(&mut self, depth: usize) -> Vec<Expr> {
            (0..self.pick(3)).map(|_| self.expr(depth)).collect()
        }

        fn definition(&mut self, depth: usize) -> Defn {
            Defn {
                core: DefnCore::Operator {
                    name: self.name(),
                    body: self.expr(depth),
                },
                location: None,
            }
        }

        fn expr(&mut self, depth: usize) -> Expr {
            let Some(depth) = depth.checked_sub(1) else {
                return expr(ExprCore::Ix {
                    index: to_index(self.pick(9)),
                });
            };
            let core = match self.pick(14) {
                0..6 => ExprCore::Apply {
                    operator: match self.pick(9) {
                        0..5 => self.expr(0),
                        5 => expr(ExprCore::Opaque { name: self.name() }),
                        6 => expr(ExprCore::Internal {
                            builtin: [Builtin::Plus, Builtin::Neg, Builtin::Uminus, Builtin::Len]
                                [self.pick(4)],
                        }),
                        7 => self.expr(depth),
                        _ => expr(ExprCore::Num {
                            integer: "5".to_owned(),
                            fraction: String::new(),
                        }),
                    },
                    args: self.exprs(depth),
                },
                6 => ExprCore::Lambda {
                    params: vec![Param {
                        name: self.name(),
                        shape: 0,
                        location: None,
                    }],
                    body: self.expr(depth),
                },
                7 => ExprCore::Quant {
                    quantifier: Quantifier::Forall,
                    bounds: vec![Bound {
                        name: self.name(),
                        level: Level::Constant,
                        domain: BoundDomain::Domain(self.expr(depth)),
                    }],
                    body: self.expr(depth),
                },
                8 => ExprCore::Let {
                    definitions: vec![self.definition(depth), self.definition(depth)],
                    body: self.expr(depth),
                },
                9 => ExprCore::Choose {
                    name: self.name(),
                    domain: None,
                    body: self.expr(depth),
                },
                10 => ExprCore::Sequent {
                    sequent: self.sequent(depth),
                },
                11 => ExprCore::Product {
                    factors: self.exprs(depth),
                },
                12 => ExprCore::Bang {
                    expression: self.expr(depth),
                    selectors: vec![Selector::Instance(self.exprs(depth))],
                },
                _ => ExprCore::Tuple {
                    elements: self.exprs(depth),
                },
            };
            expr(core)
        }

        fn hyp(&mut self, depth: usize) -> Hyp {
            match self.pick(5) {
                0 => get_fresh(&self.name(), Level::Constant, 0),
                1 => get_bounded_fresh(&self.name(), self.expr(depth)),
                2 => get_local_defn(self.definition(depth)),
                kind => {
                    let visibility = if kind == 3 {
                        Visibility::Visible
                    } else {
                        Visibility::Hidden
                    };
                    get_fact(self.expr(depth), visibility, Time::Always, None)
                }
            }
        }

        fn sequent(&mut self, depth: usize) -> Sequent {
            Sequent {
                context: (0..self.pick(4)).map(|_| self.hyp(depth)).collect(),
                active: self.expr(depth),
            }
        }
    }

    #[test]
    fn misses_nothing_the_printer_refuses() {
        let mut random = Random(1);
        let (mut printed, mut refused, mut doubted) = (0, 0, 0);
        for _ in 0..20_000 {
            let sequent = random.sequent(3);
            match (
                format_obligation(&sequent, false),
                is_surely_printable(&sequent),
            ) {
                (Err(error), true) => panic!("{}: {sequent:?}", error.message()),
                (Err(_), false) => refused += 1,
                (Ok(_), true) => printed += 1,
                (Ok(_), false) => doubted += 1,
            }
        }
        // The printer renames an operator another one shadows, and then takes any arguments.
        assert!(
            refused > 1_000 && printed > 1_000 && doubted < refused / 10,
            "{printed} printed, {refused} refused, {doubted} doubted"
        );
    }
}
