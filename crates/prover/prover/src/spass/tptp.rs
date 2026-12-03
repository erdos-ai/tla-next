use std::collections::{BTreeMap, BTreeSet};

use prove_decide::Limits;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Literal {
    atom: usize,
    positive: bool,
}

struct Parser<'a> {
    rest: &'a str,
    signatures: BTreeMap<&'a str, Option<usize>>,
    atoms: BTreeMap<Vec<&'a str>, usize>,
}

impl<'a> Parser<'a> {
    fn skip_layout(&mut self) {
        loop {
            self.rest = self.rest.trim_start_matches([' ', '\t', '\r', '\n']);
            if !self.rest.starts_with('%') {
                break;
            }
            self.rest = self
                .rest
                .split_once(['\r', '\n'])
                .map_or("", |(_, rest)| rest);
        }
    }

    fn take(&mut self, token: &str) -> bool {
        self.skip_layout();
        if let Some(rest) = self.rest.strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn word(&mut self) -> Option<&'a str> {
        self.skip_layout();
        self.rest
            .as_bytes()
            .first()?
            .is_ascii_lowercase()
            .then_some(())?;
        let len = self
            .rest
            .bytes()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
            .count();
        let (word, rest) = self.rest.split_at(len);
        self.rest = rest;
        (!word.ends_with("__dfg")).then_some(word)
    }

    fn declare(&mut self, name: &'a str, arity: Option<usize>) -> Option<()> {
        // SPASS predeclares nequal/2 and leaves this TPTP identifier untranslated.
        if name == "nequal" {
            return None;
        }
        (*self.signatures.entry(name).or_insert(arity) == arity).then_some(())
    }

    fn atom(&mut self, positive: bool) -> Option<Literal> {
        let predicate = self.word()?;
        let mut terms = vec![predicate];
        if self.take("(") {
            loop {
                let term = self.word()?;
                self.declare(term, None)?;
                terms.push(term);
                if !self.take(",") {
                    break;
                }
            }
            self.take(")").then_some(())?;
        }
        self.declare(predicate, Some(terms.len() - 1))?;
        let next = self.atoms.len() + 1;
        let atom = *self.atoms.entry(terms).or_insert(next);
        Some(Literal { atom, positive })
    }

    fn clause(&mut self, fof: bool) -> Option<Vec<Literal>> {
        if fof && self.take("$true") {
            return Some(vec![Literal {
                atom: 0,
                positive: true,
            }]);
        }
        if fof && self.take("$false") {
            return Some(vec![Literal {
                atom: 0,
                positive: false,
            }]);
        }
        let parens = self.take("(");
        let mut clause = Vec::new();
        loop {
            let positive = !self.take("~");
            let group = fof && !positive && self.take("(");
            clause.push(self.atom(positive)?);
            if group {
                self.take(")").then_some(())?;
            }
            if !self.take("|") {
                break;
            }
        }
        if parens {
            self.take(")").then_some(())?;
        }
        Some(clause)
    }

    fn problem(&mut self, limits: &Limits) -> Option<Vec<Vec<Literal>>> {
        let mut names = BTreeSet::new();
        let mut language = None;
        let mut conjecture = false;
        let mut clauses = Vec::new();
        loop {
            self.skip_layout();
            if self.rest.is_empty() {
                return Some(clauses);
            }
            if stopped(limits) {
                return None;
            }
            let kind = self.word()?;
            (matches!(kind, "fof" | "cnf") && language.get_or_insert(kind) == &kind)
                .then_some(())?;
            self.take("(").then_some(())?;
            names.insert(self.word()?).then_some(())?;
            self.take(",").then_some(())?;
            let role = self.word()?;
            self.take(",").then_some(())?;
            let clause = self.clause(kind == "fof")?;
            self.take(")").then_some(())?;
            self.take(".").then_some(())?;
            match (kind, role) {
                (_, "axiom") | ("cnf", "negated_conjecture") => clauses.push(clause),
                ("fof", "conjecture") if !conjecture => {
                    conjecture = true;
                    clauses.extend(clause.into_iter().map(|lit| {
                        vec![Literal {
                            positive: !lit.positive,
                            ..lit
                        }]
                    }));
                }
                _ => return None,
            }
        }
    }
}

fn stopped(limits: &Limits) -> bool {
    limits.is_canceled() || limits.is_past_deadline() || limits.is_step_limit_reached()
}

// Negating a disjunctive FOF conjecture yields unit clauses, so unit resolution suffices.
pub(super) fn proves(text: &str, limits: &Limits) -> bool {
    // SPASS's 10,000-entry parser stack rejects wide clauses, so decline inputs past 8 KiB.
    if text.len() > 8192 || !text.is_ascii() || text.contains('\0') {
        return false;
    }
    let mut parser = Parser {
        rest: text,
        signatures: BTreeMap::new(),
        atoms: BTreeMap::new(),
    };
    let Some(clauses) = parser.problem(limits) else {
        return false;
    };
    let mut assignment = vec![None; parser.atoms.len() + 1];
    assignment[0] = Some(true);
    loop {
        let mut changed = false;
        for clause in &clauses {
            if stopped(limits) {
                return false;
            }
            if clause
                .iter()
                .any(|lit| assignment[lit.atom] == Some(lit.positive))
            {
                continue;
            }
            let mut undecided = clause.iter().filter(|lit| assignment[lit.atom].is_none());
            let Some(unit) = undecided.next() else {
                return true;
            };
            if undecided.next().is_none() {
                assignment[unit.atom] = Some(unit.positive);
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proved(text: &str) -> bool {
        proves(text, &Limits::new(f64::INFINITY, None, None))
    }

    #[test]
    fn proves_ground_tlapm_fof_and_resolves_cnf_units() {
        assert!(proved("fof(conc,conjecture,$true)."));
        assert!(proved(
            "%% Proof obligation:\nfof(conc,conjecture,\n  (boolify(a_CONSTANTunde_Punde_a) | ~(boolify(a_CONSTANTunde_Punde_a))))."
        ));
        assert!(proved(
            "cnf(a,axiom,(p(a) | q(b))). cnf(b,axiom,~p(a)). cnf(c,negated_conjecture,~q(b))."
        ));
        assert!(!proved(
            "fof(conc,conjecture,boolify(a_CONSTANTunde_Punde_a))."
        ));
        assert!(!proved(
            "cnf(a,axiom,(p(a) | q(b))). cnf(b,axiom,~p(b)). cnf(c,negated_conjecture,~q(b))."
        ));
    }

    #[test]
    fn validates_the_whole_problem_before_proving() {
        for tail in [
            "include('more').",
            "fof(c,axiom,p(X)).",
            "fof(d,conjecture,p).",
            "fof(c,axiom,p(a)). fof(e,axiom,p).",
            "fof(conc,axiom,p).",
            "fof(c,axiom,p(a)). fof(e,axiom,a).",
            "fof(f,axiom,nequal).",
            "fof(f,axiom,nequal(a)).",
            "fof(f,axiom,p(nequal)).",
            "cnf(c,axiom,p).",
        ] {
            assert!(
                !proved(&format!("fof(conc,conjecture,$true). {tail}")),
                "{tail}"
            );
        }
        assert!(!proved(
            "cnf(a,axiom,p). cnf(b,axiom,~p). cnf(c,axiom,~(p))."
        ));
        assert!(!proved(
            "cnf(a,axiom,p). cnf(b,axiom,~p). cnf(c,axiom,($false | q))."
        ));
        assert!(!proved("fof(conc,conjecture,$true). % end\rgarbage"));
        assert!(!proved("fof(conc,conjecture,$true). fof(a,axiom,p__dfg)."));
        let wide = std::iter::repeat_n("p", 5000).collect::<Vec<_>>().join("|");
        assert!(!proved(&format!(
            "cnf(a,axiom,({wide})). cnf(b,axiom,~p). cnf(c,axiom,p)."
        )));
        assert!(!proved(
            "%% Proof obligation:\n;; Proof obligation #1\n(assert false)"
        ));
    }
}
