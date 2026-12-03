//! Ported from Isabelle2025's Pure/Isar/method.ML (method syntax, combinators, SIMPLE_METHOD,
//! finish), the assume_rule_tac and norm_hhf_tac of Pure/goal.ML, and the methods the theories
//! tlapm writes use: auto, force and clarsimp (Provers/clasimp.ML), blast (Provers/blast.ML),
//! iprover (Tools/intuitionistic.ML) and intro. Copyright (c) 1986-2025 University of Cambridge,
//! Technische Universitaet Muenchen, and contributors, see LICENSE.

mod context_tactic;
mod goal_args;
mod induction;
mod ml_tactic;
pub(super) use context_tactic::initial_with_cases;
mod modifiers;

use std::collections::HashMap;
use std::rc::Rc;

use crate::error::{Error, Res, error_exn};
use crate::provers::clasimp::{
    BlastDepthTac, ClasimpContext, addss, clarsimp_tac, force_tac, mk_auto_tac,
};
use crate::provers::classical::{
    ClassicalContext, Search, add_safe_rule, add_unsafe_dest, add_unsafe_elim, add_unsafe_intro,
    clarify_tac, delete_rule, safe_tac, search_tac, with_claset,
};
use crate::provers::splitter;
use crate::pure::drule::{
    asm_rl, is_norm_hhf, lift_all, make_elim, multi_resolves, norm_hhf_eq, reflexive_thm, term_i,
};
use crate::pure::logic::{is_equals, strip_assums_concl, strip_imp_prems};
use crate::pure::name::variant_list;
use crate::pure::net::{empty_net, insert_term_net, unify_term_net};
use crate::pure::object_logic::atomize_prems_tac;
use crate::pure::raw_simplifier::{
    SimpContext, Simpset, add_simps, clear_simpset, delete_simps, empty_simpset,
};
use crate::pure::rewriter::{RewriteMode, generic_rewrite_goal_tac};
use crate::pure::seq::{Seq, filter_seq, maps_seq, seq_of_list, single_seq};
use crate::pure::simplifier::{generic_simp_tac, norm_hhf};
use crate::pure::tactic::{
    NetPair, assume_tac, ematch_tac, eresolve_tac, flexflex_tac, match_tac, resolve_tac,
};
use crate::pure::tactical::{
    GoalTactic, Tactic, all_goals, all_tac, append_goal, changed_prop, no_tac, or_else,
    repeat_all_new, subgoal, then_all_new, then_goal, then_tac,
};
use crate::pure::term::{
    Name, Term, add_free_names, could_unify, maxidx_of_term, mk_var, strip_all_body,
    strip_all_vars, subst_bounds,
};
use crate::pure::thm::{Thm, nprems, trivial};
use crate::tools::intuitionistic::{
    ContextRule, Declaration, IntuitionisticContext, modify_rule, prover_tac_limit,
};

use super::attributes::{apply_attributes, read_fact_ref};
use super::binds::BindContext;
use super::proof::insert_tac;
use super::structured::FactRef;
use super::theory::{OuterToken, OuterTokenKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModifierKind {
    Intro,
    Dest,
    /// `simp:` and `simp add:` of the clasimp methods, `add:` of simp.
    Simp,
    SimpOnly,
    SimpDel,
    SimpFlip,
    Cong,
    CongDel,
    Split(splitter::Declaration),
    Iff,
    IffDel,
    SafeIntro,
    SafeDest,
    Elim,
    SafeElim,
    Delete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sections {
    Classical,
    Clasimp,
    Simp,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Modifier {
    pub kind: ModifierKind,
    pub facts: Vec<FactRef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleMode {
    Resolve,
    Eliminate,
    Destroy,
    Forward,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MethodText {
    Split(Vec<FactRef>),
    Auto {
        depths: (i32, i32),
        modifiers: Vec<Modifier>,
    },
    Blast {
        depth: Option<i32>,
        modifiers: Vec<Modifier>,
    },
    Force {
        modifiers: Vec<Modifier>,
    },
    Clarsimp {
        modifiers: Vec<Modifier>,
    },
    Search {
        method: Search,
        simp: bool,
        modifiers: Vec<Modifier>,
    },
    Simp {
        mode: RewriteMode,
        all: bool,
        modifiers: Vec<Modifier>,
    },
    Clarify {
        modifiers: Vec<Modifier>,
    },
    Safe {
        modifiers: Vec<Modifier>,
    },
    Hypsubst,
    HypsubstThin,
    SimpleSubst(FactRef),
    Atomize {
        full: bool,
    },
    Contradiction,
    GoalMethod {
        spec: goal_args::GoalSpec,
        action: goal_args::GoalAction,
    },
    Assumption,
    This,
    Insert {
        facts: Vec<FactRef>,
    },
    InsertChained,
    Fail,
    Succeed,
    Sleep(std::time::Duration),
    GoalCases(Vec<String>),
    MlTactic {
        raw: bool,
        tactic: ml_tactic::Primitive,
    },
    IntroClasses,
    IntroLocales,
    Elim {
        facts: Vec<FactRef>,
    },
    ForwardRule {
        mode: RuleMode,
        assumptions: i32,
        facts: Vec<FactRef>,
    },
    Iprover {
        depth: i32,
        modifiers: Vec<Modifier>,
    },
    Fold {
        facts: Vec<FactRef>,
    },
    Intro {
        facts: Vec<FactRef>,
    },
    Rule {
        facts: Vec<FactRef>,
    },
    Fact {
        facts: Vec<FactRef>,
    },
    Unfold {
        facts: Vec<FactRef>,
    },
    Induct(super::induct::Arguments),
    Subst {
        asm: bool,
        occurrences: Vec<usize>,
        facts: Vec<FactRef>,
    },
    Repeat1 {
        method: Box<MethodText>,
    },
    Then {
        methods: Vec<MethodText>,
    },
    ThenAllNew {
        methods: Vec<MethodText>,
    },
    OrElse {
        methods: Vec<MethodText>,
    },
    SelectGoals {
        method: Box<MethodText>,
        count: i32,
    },
    Try {
        method: Box<MethodText>,
    },
}

/// The methods of by: the initial one, and the terminal one that qed runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofText {
    pub initial: MethodText,
    pub terminal: Option<MethodText>,
}

/// What a proof method reads from the Isabelle proof context.
#[derive(Clone)]
pub struct ProofContext {
    pub is_body: bool,
    pub bind_context: Rc<BindContext>,
    pub local_facts: Vec<Thm>,
    pub simpset: Simpset,
    pub classical: ClassicalContext,
    pub classical_rules: NetPair<ContextRule>,
    pub intuitionistic: IntuitionisticContext,
    pub atomize_rules: Vec<Thm>,
    pub blast_depth_tac: BlastDepthTac,
    pub blast_tac: Rc<dyn Fn(&ClassicalContext) -> Res<GoalTactic>>,
    pub get_fact: Rc<dyn Fn(&str) -> Res<Vec<Thm>>>,
}

pub(super) fn syntax_error(token: Option<&OuterToken>) -> crate::error::Error {
    error_exn(format!(
        "Outer syntax error at: {}",
        token.map_or("end of input", |token| token.text.as_str())
    ))
}

struct MethodParser<'tokens> {
    tokens: &'tokens [OuterToken],
    position: usize,
}

impl MethodParser<'_> {
    fn peek(&self) -> Option<&OuterToken> {
        self.tokens.get(self.position)
    }

    fn is_symbol(&self, symbol: &str, offset: usize) -> bool {
        self.tokens
            .get(self.position + offset)
            .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
    }

    fn expect_symbol(&mut self, symbol: &str) -> Res<()> {
        if !self.is_symbol(symbol, 0) {
            return Err(syntax_error(self.peek()));
        }
        self.position += 1;
        Ok(())
    }

    fn is_word(&self) -> bool {
        self.peek()
            .is_some_and(|token| token.kind == OuterTokenKind::Word)
    }

    fn word(&mut self) -> Res<String> {
        match self.peek() {
            Some(token) if token.kind == OuterTokenKind::Word => {
                let text = token.text.clone();
                self.position += 1;
                Ok(text)
            }
            token => Err(syntax_error(token)),
        }
    }

    fn token_at(&self, at: usize) -> Option<&OuterToken> {
        self.tokens.get(at)
    }

    fn symbol_at(&self, at: usize, symbol: &str) -> bool {
        self.token_at(at)
            .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
    }

    /// Method.sections: the length in tokens of the section header at `at` among those the
    /// method's sections parse (one or two words, `!` for a safe rule after them, then `:`), or 0
    /// where none starts there, so a fact named like a header's word is still a fact.
    fn header_length(&self, at: usize, sections: Sections) -> usize {
        let is_word = |offset: usize, word: &str| {
            self.token_at(at + offset)
                .is_some_and(|token| token.kind == OuterTokenKind::Word && token.text == word)
        };
        for header in section_headers(sections) {
            let words: Vec<&str> = header.split(' ').filter(|word| *word != "!").collect();
            if !words
                .iter()
                .enumerate()
                .all(|(offset, word)| is_word(offset, word))
            {
                continue;
            }
            let bang = usize::from(header.ends_with('!'));
            if bang == usize::from(self.symbol_at(at + words.len(), "!"))
                && self.symbol_at(at + words.len() + bang, ":")
            {
                return words.len() + bang + 1;
            }
        }
        0
    }

    fn facts(&mut self, sections: Option<Sections>) -> Res<Vec<FactRef>> {
        let mut names = Vec::new();
        while (self.is_word()
            || self.peek().is_some_and(|t| {
                matches!(t.kind, OuterTokenKind::Cartouche | OuterTokenKind::String)
            }))
            && sections.is_none_or(|sections| self.header_length(self.position, sections) == 0)
        {
            names.push(read_fact_ref(self.tokens, &mut self.position)?);
        }
        Ok(names)
    }

    fn modifiers(&mut self, sections: Sections) -> Res<Vec<Modifier>> {
        let mut result = Vec::new();
        loop {
            let length = self.header_length(self.position, sections);
            if length == 0 {
                return Ok(result);
            }
            let header = self.tokens[self.position..self.position + length - 1]
                .iter()
                .map(|token| token.text.as_str())
                .collect::<Vec<_>>()
                .join(" ");
            self.position += length;
            result.push(Modifier {
                kind: section_kind(sections, &header)?,
                facts: self.facts(Some(sections))?,
            });
        }
    }

    fn natural(&mut self) -> Res<i32> {
        let token = self.peek().ok_or_else(|| syntax_error(None))?;
        let value = token.text.parse().map_err(|_| syntax_error(Some(token)))?;
        if token.kind != OuterTokenKind::Word || value < 0 {
            return Err(syntax_error(Some(token)));
        }
        self.position += 1;
        Ok(value)
    }

    fn duration(&mut self) -> Res<std::time::Duration> {
        let negative = self.is_symbol("-", 0);
        self.position += usize::from(negative);
        let token = self.peek().ok_or_else(|| syntax_error(None))?;
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
        let number = &token.text;
        if token.kind != OuterTokenKind::Word
            || !(digits(number)
                || !negative
                    && number
                        .split_once('.')
                        .is_some_and(|(a, b)| digits(a) && digits(b)))
        {
            return Err(syntax_error(Some(token)));
        }
        let seconds = number
            .parse::<f64>()
            .map_err(|_| syntax_error(Some(token)))?;
        let duration = std::time::Duration::try_from_secs_f64(if negative { 0.0 } else { seconds })
            .map_err(|_| error_exn("Time"))?;
        self.position += 1;
        Ok(duration)
    }

    fn method(&mut self, name: &str, has_args: bool) -> Res<MethodText> {
        let modifiers = |parser: &mut Self, sections| {
            if has_args {
                parser.modifiers(sections)
            } else {
                Ok(Vec::new())
            }
        };
        let facts = |parser: &mut Self| {
            if has_args {
                parser.facts(None)
            } else {
                Ok(Vec::new())
            }
        };
        let has_number = has_args
            && self
                .peek()
                .is_some_and(|token| token.text.starts_with(|c: char| c.is_ascii_digit()));
        Ok(match name {
            "auto" => MethodText::Auto {
                depths: if has_number {
                    (self.natural()?, self.natural()?)
                } else {
                    (4, 2)
                },
                modifiers: modifiers(self, Sections::Clasimp)?,
            },
            "blast" => MethodText::Blast {
                depth: if has_number {
                    Some(self.natural()?)
                } else {
                    None
                },
                modifiers: modifiers(self, Sections::Classical)?,
            },
            "safe_step" | "inst_step" | "step" | "slow_step" | "clarify_step" | "fast" | "slow"
            | "best" | "deepen" | "fastforce" | "slowsimp" | "bestsimp" => {
                let (method, simp) = match name {
                    "safe_step" => (Search::SafeStep, false),
                    "inst_step" => (Search::InstStep, false),
                    "step" => (Search::Step, false),
                    "slow_step" => (Search::SlowStep, false),
                    "clarify_step" => (Search::ClarifyStep, false),
                    "fast" | "fastforce" => (Search::Fast, name == "fastforce"),
                    "slow" | "slowsimp" => (Search::Slow, name == "slowsimp"),
                    "best" | "bestsimp" => (Search::Best, name == "bestsimp"),
                    _ => (
                        Search::Deepen(if has_number { self.natural()? } else { 4 }),
                        false,
                    ),
                };
                let sections = if simp {
                    Sections::Clasimp
                } else {
                    Sections::Classical
                };
                MethodText::Search {
                    method,
                    simp,
                    modifiers: modifiers(self, sections)?,
                }
            }
            "force" => MethodText::Force {
                modifiers: modifiers(self, Sections::Clasimp)?,
            },
            "clarsimp" => MethodText::Clarsimp {
                modifiers: modifiers(self, Sections::Clasimp)?,
            },
            "clarify" => MethodText::Clarify {
                modifiers: modifiers(self, Sections::Classical)?,
            },
            "safe" => MethodText::Safe {
                modifiers: modifiers(self, Sections::Classical)?,
            },
            "rotate_tac" | "rename_tac" | "rule_tac" | "erule_tac" | "drule_tac" | "frule_tac"
            | "cut_tac" | "thin_tac" | "subgoal_tac" => self.goal_method(name, has_args)?,
            "contradiction" => MethodText::Contradiction,
            "atomize" => {
                let full = has_args && self.is_symbol("(", 0);
                if full {
                    self.position += 1;
                    if self.word()? != "full" {
                        return Err(syntax_error(self.peek()));
                    }
                    self.expect_symbol(")")?;
                }
                MethodText::Atomize { full }
            }
            "simplesubst" if has_args => {
                MethodText::SimpleSubst(read_fact_ref(self.tokens, &mut self.position)?)
            }
            "simplesubst" => return Err(syntax_error(None)),
            "hypsubst_thin" => MethodText::HypsubstThin,
            "hypsubst" => MethodText::Hypsubst,
            "simp" | "simp_all" => {
                let (simprem, useprem, mutsimp) = if has_args && self.is_symbol("(", 0) {
                    self.position += 1;
                    let option = self.peek();
                    let mode = match option
                        .filter(|token| token.kind == OuterTokenKind::Word)
                        .map(|token| token.text.as_str())
                    {
                        Some("no_asm") => (false, false, false),
                        Some("no_asm_simp") => (false, true, false),
                        Some("no_asm_use") => (true, false, false),
                        Some("asm_lr") => (true, true, false),
                        _ => return Err(syntax_error(option)),
                    };
                    self.position += 1;
                    self.expect_symbol(")")?;
                    mode
                } else {
                    (true, true, true)
                };
                MethodText::Simp {
                    mode: RewriteMode {
                        simprem,
                        useprem,
                        mutsimp,
                    },
                    all: name == "simp_all",
                    modifiers: modifiers(self, Sections::Simp)?,
                }
            }
            "-" => MethodText::InsertChained,
            "assumption" => MethodText::Assumption,
            "this" => MethodText::This,
            "insert" => MethodText::Insert {
                facts: facts(self)?,
            },
            "fail" => MethodText::Fail,
            "succeed" => MethodText::Succeed,
            "sleep" if has_args => MethodText::Sleep(self.duration()?),
            "sleep" => return Err(syntax_error(None)),
            "tactic" | "raw_tactic" => {
                let source = self
                    .peek()
                    .filter(|t| {
                        has_args
                            && matches!(
                                t.kind,
                                OuterTokenKind::Word
                                    | OuterTokenKind::Var
                                    | OuterTokenKind::String
                                    | OuterTokenKind::Cartouche
                            )
                    })
                    .ok_or_else(|| error_exn(format!("Bad arguments for method {name}")))?;
                let tactic = ml_tactic::Primitive::read(&source.text)?;
                self.position += 1;
                MethodText::MlTactic {
                    raw: name == "raw_tactic",
                    tactic,
                }
            }
            "goal_cases" => {
                let mut names = Vec::new();
                while has_args
                    && self.peek().is_some_and(|t| {
                        matches!(
                            t.kind,
                            OuterTokenKind::Word | OuterTokenKind::String | OuterTokenKind::Var
                        )
                    })
                {
                    names.push(self.tokens[self.position].text.clone());
                    self.position += 1;
                }
                MethodText::GoalCases(names)
            }
            "intro_classes" => MethodText::IntroClasses,
            "intro_locales" | "unfold_locales" => MethodText::IntroLocales,
            "elim" => MethodText::Elim {
                facts: facts(self)?,
            },
            "erule" | "drule" | "frule" => {
                let assumptions = if has_args && self.is_symbol("(", 0) {
                    self.position += 1;
                    let count = self.natural()?;
                    self.expect_symbol(")")?;
                    count
                } else {
                    0
                };
                let mode = match name {
                    "erule" => RuleMode::Eliminate,
                    "drule" => RuleMode::Destroy,
                    _ => RuleMode::Forward,
                };
                MethodText::ForwardRule {
                    mode,
                    assumptions,
                    facts: facts(self)?,
                }
            }
            "standard" => MethodText::Rule { facts: Vec::new() },
            "fact" => MethodText::Fact {
                facts: facts(self)?,
            },
            "unfold" => MethodText::Unfold {
                facts: facts(self)?,
            },
            "fold" => MethodText::Fold {
                facts: facts(self)?,
            },
            "iprover" => MethodText::Iprover {
                depth: if has_number { self.natural()? } else { 20 },
                modifiers: modifiers(self, Sections::Classical)?,
            },
            "intro" => MethodText::Intro {
                facts: facts(self)?,
            },
            "rule" => MethodText::Rule {
                facts: facts(self)?,
            },
            "split" => MethodText::Split(self.facts(None)?),
            "subst" => {
                let asm = has_args
                    && self.is_symbol("(", 0)
                    && self
                        .token_at(self.position + 1)
                        .is_some_and(|t| t.kind == OuterTokenKind::Word && t.text == "asm");
                if asm {
                    self.position += 2;
                    self.expect_symbol(")")?;
                }
                let occurrences = if has_args && self.is_symbol("(", 0) {
                    self.position += 1;
                    let mut occurrences = Vec::new();
                    while !self.is_symbol(")", 0) {
                        occurrences.push(self.natural()? as usize);
                    }
                    self.position += 1;
                    occurrences
                } else {
                    vec![0]
                };
                MethodText::Subst {
                    asm,
                    occurrences,
                    facts: facts(self)?,
                }
            }
            "cases" | "induct" | "coinduct" => self.induction(name, has_args)?,
            _ => return Err(error_exn(format!("Undefined method: {name}"))),
        })
    }

    fn method_name(&mut self) -> Res<String> {
        if self.is_symbol("-", 0) {
            self.position += 1;
            Ok("-".into())
        } else {
            self.word()
        }
    }

    fn suffixed(&mut self, text: MethodText) -> Res<MethodText> {
        if self.is_symbol("[", 0) {
            self.position += 1;
            let count = if self.is_symbol("]", 0) {
                1
            } else {
                self.natural()?
            };
            self.expect_symbol("]")?;
            return Ok(MethodText::SelectGoals {
                method: Box::new(text),
                count,
            });
        }
        let suffixed = if self.is_symbol("?", 0) {
            MethodText::Try {
                method: Box::new(text),
            }
        } else if self.is_symbol("+", 0) {
            MethodText::Repeat1 {
                method: Box::new(text),
            }
        } else {
            return Ok(text);
        };
        self.position += 1;
        Ok(suffixed)
    }

    fn element(&mut self) -> Res<MethodText> {
        let text = if self.is_symbol("(", 0) {
            self.parenthesized()?
        } else {
            let name = self.method_name()?;
            let args = self.position;
            let method = self.method(&name, true)?;
            if self.position != args || self.is_symbol("[", 0) {
                return Ok(method);
            }
            method
        };
        self.suffixed(text)
    }

    fn sequence(
        &mut self,
        separator: &str,
        element: fn(&mut Self) -> Res<MethodText>,
        combine: fn(Vec<MethodText>) -> MethodText,
    ) -> Res<MethodText> {
        let first = element(self)?;
        if !self.is_symbol(separator, 0) {
            return Ok(first);
        }
        let mut methods = vec![first];
        while self.is_symbol(separator, 0) {
            self.position += 1;
            methods.push(element(self)?);
        }
        Ok(combine(methods))
    }

    fn then_sequence(&mut self) -> Res<MethodText> {
        self.sequence(",", Self::element, |methods| MethodText::Then { methods })
    }

    fn then_all_new_sequence(&mut self) -> Res<MethodText> {
        self.sequence(";", Self::then_sequence, |methods| MethodText::ThenAllNew {
            methods,
        })
    }

    fn parenthesized(&mut self) -> Res<MethodText> {
        self.expect_symbol("(")?;
        let expression = self.sequence("|", Self::then_all_new_sequence, |methods| {
            MethodText::OrElse { methods }
        })?;
        self.expect_symbol(")")?;
        Ok(expression)
    }

    fn atom(&mut self) -> Res<MethodText> {
        let text = if self.is_symbol("(", 0) {
            self.parenthesized()?
        } else {
            let name = self.method_name()?;
            self.method(&name, false)?
        };
        self.suffixed(text)
    }
}

/// The section headers a method's Method.sections parse, each as its words with ` !` for a safe
/// rule: Classical.cla_modifiers; Clasimp's clasimp_modifiers (the simp, split, cla and iff
/// modifiers); Simplifier.simp_modifiers' with the cong modifiers.
fn section_headers(sections: Sections) -> &'static [&'static str] {
    const CLA: &[&str] = &[
        "intro", "intro !", "elim", "elim !", "dest", "dest !", "del",
    ];
    const CLASIMP: &[&str] = &[
        "simp",
        "simp add",
        "simp del",
        "simp flip",
        "simp only",
        "cong",
        "cong add",
        "cong del",
        "split",
        "split !",
        "split del",
        "intro",
        "intro !",
        "elim",
        "elim !",
        "dest",
        "dest !",
        "del",
        "iff",
        "iff add",
        "iff del",
    ];
    const SIMP: &[&str] = &[
        "split",
        "split !",
        "split del",
        "add",
        "del",
        "flip",
        "only",
        "cong",
        "cong add",
        "cong del",
    ];
    match sections {
        Sections::Classical => CLA,
        Sections::Clasimp => CLASIMP,
        Sections::Simp => SIMP,
    }
}

fn section_kind(sections: Sections, header: &str) -> Res<ModifierKind> {
    match (sections, header) {
        (Sections::Simp | Sections::Clasimp, "cong" | "cong add") => Ok(ModifierKind::Cong),
        (Sections::Simp | Sections::Clasimp, "cong del") => Ok(ModifierKind::CongDel),
        (Sections::Clasimp, "iff" | "iff add") => Ok(ModifierKind::Iff),
        (Sections::Clasimp, "iff del") => Ok(ModifierKind::IffDel),
        (Sections::Classical | Sections::Clasimp, "intro !") => Ok(ModifierKind::SafeIntro),
        (Sections::Classical | Sections::Clasimp, "dest !") => Ok(ModifierKind::SafeDest),
        (Sections::Classical | Sections::Clasimp, "elim !") => Ok(ModifierKind::SafeElim),
        (Sections::Classical | Sections::Clasimp, "elim") => Ok(ModifierKind::Elim),
        (Sections::Classical | Sections::Clasimp, "del") => Ok(ModifierKind::Delete),
        (Sections::Clasimp, "simp del") | (Sections::Simp, "del") => Ok(ModifierKind::SimpDel),
        (Sections::Clasimp, "simp flip") | (Sections::Simp, "flip") => Ok(ModifierKind::SimpFlip),
        (Sections::Classical | Sections::Clasimp, "intro") => Ok(ModifierKind::Intro),
        (Sections::Classical | Sections::Clasimp, "dest") => Ok(ModifierKind::Dest),
        (Sections::Clasimp, "simp" | "simp add") | (Sections::Simp, "add") => {
            Ok(ModifierKind::Simp)
        }
        (Sections::Simp | Sections::Clasimp, "split") => {
            Ok(ModifierKind::Split(splitter::Declaration::Add))
        }
        (Sections::Simp | Sections::Clasimp, "split !") => {
            Ok(ModifierKind::Split(splitter::Declaration::Safe))
        }
        (Sections::Simp | Sections::Clasimp, "split del") => {
            Ok(ModifierKind::Split(splitter::Declaration::Delete))
        }
        (Sections::Simp, "only") | (Sections::Clasimp, "simp only") => Ok(ModifierKind::SimpOnly),
        _ => Err(Error::Unsupported(format!(
            "Isabelle's method modifier {header}:"
        ))),
    }
}

pub fn parse_by(initial: &[OuterToken], terminal: Option<&[OuterToken]>) -> Res<ProofText> {
    let mut text = parse_proof_text(initial)?;
    if let Some(terminal) = terminal {
        text.terminal = Some(parse_proof_text(terminal)?.initial);
    }
    Ok(text)
}

pub fn parse_proof_text(tokens: &[OuterToken]) -> Res<ProofText> {
    let mut parser = MethodParser {
        tokens,
        position: 0,
    };
    let initial = parser.atom()?;
    let terminal = if parser.position < tokens.len() {
        Some(parser.atom()?)
    } else {
        None
    };
    if parser.position != tokens.len() {
        return Err(syntax_error(parser.peek()));
    }
    Ok(ProofText { initial, terminal })
}

pub fn local_context(
    base: &Rc<ProofContext>,
    binds: &BindContext,
    named: &HashMap<String, Vec<Thm>>,
    local_facts: &[Thm],
) -> Rc<ProofContext> {
    let named = named.clone();
    let global = base.get_fact.clone();
    Rc::new(ProofContext {
        is_body: true,
        bind_context: Rc::new(binds.clone()),
        get_fact: Rc::new(move |name| match named.get(name) {
            Some(facts) => Ok(facts.clone()),
            None => global(name),
        }),
        local_facts: local_facts.to_vec(),
        ..(**base).clone()
    })
}

fn some_fact_tac(local_facts: &[Thm]) -> GoalTactic {
    let mut net = empty_net();
    for fact in local_facts {
        net = insert_term_net(&fact.prop, fact.clone(), &net);
    }
    subgoal(move |goal, index| {
        let body = strip_all_body(goal);
        let mut candidates = unify_term_net(&net, body);
        let vacuous = term_i();
        if could_unify(body, &vacuous.prop) {
            candidates.push(vacuous);
        }
        Ok(fact_tac(candidates)?(index))
    })
}

fn literal_fact(context: &ProofContext, text: &str) -> Res<Thm> {
    let prop = context.bind_context.read_literal(text)?;
    let goal = super::proof::init_prop(&prop)?;
    let mut states = some_fact_tac(&context.local_facts)(1)(goal)?;
    let mut found: Option<Thm> = None;
    while let Some((state, rest)) = states.pull()? {
        states = rest;
        if nprems(&state) != 0 || !state.tpairs.is_empty() {
            continue;
        }
        let candidate = crate::pure::goal::conclude(&state)?;
        if let Some(known) = &found {
            if !crate::pure::term::aconv(&known.prop, &candidate.prop) {
                return Err(error_exn("Ambiguous specification of literal fact"));
            }
        } else {
            found = Some(candidate);
        }
    }
    found.ok_or_else(|| error_exn("Failed to retrieve literal fact"))
}

pub fn resolve_fact(context: &ProofContext, fact: &FactRef) -> Res<Vec<Thm>> {
    let facts = match fact.name.as_str() {
        text if fact.literal => vec![literal_fact(context, text)?],
        "_" => vec![asm_rl()],
        "nothing" => Vec::new(),
        name => (context.get_fact)(name)?,
    };
    apply_attributes(
        context,
        super::attributes::select_facts(fact, facts)?,
        &fact.attributes,
    )
}

pub(super) fn get_facts(context: &ProofContext, names: &[FactRef]) -> Res<Vec<Thm>> {
    let mut facts = Vec::new();
    for name in names {
        facts.extend(resolve_fact(context, name)?);
    }
    Ok(facts)
}

fn get_clasimp(context: &ProofContext, modifiers: &[Modifier]) -> Res<ClasimpContext> {
    let mut context = context.clone();
    let split_classical = Rc::new(std::cell::RefCell::new(context.classical.clone()));
    let mut simp = SimpContext {
        simpset: context.simpset.clone(),
        bounds: 0,
    };
    for modifier in modifiers {
        if modifier.kind == ModifierKind::SimpOnly {
            simp.simpset = clear_simpset(&simp.simpset);
            context.simpset = simp.simpset.clone();
        }
        for reference in &modifier.facts {
            for fact in resolve_fact(&context, reference)? {
                let rules = std::slice::from_ref(&fact);
                let classical = &context.classical;
                let claset = match modifier.kind {
                    ModifierKind::Split(declaration) => {
                        splitter::modify(
                            &mut simp.simpset,
                            split_classical.clone(),
                            &fact,
                            declaration,
                        )?;
                        context.simpset = simp.simpset.clone();
                        continue;
                    }
                    ModifierKind::Intro => add_unsafe_intro(classical, &fact)?,
                    ModifierKind::Dest => add_unsafe_dest(classical, &fact)?,
                    ModifierKind::Elim => add_unsafe_elim(classical, &fact)?,
                    ModifierKind::Cong | ModifierKind::CongDel => {
                        modifiers::congruence(
                            &mut simp.simpset,
                            &fact,
                            modifier.kind == ModifierKind::CongDel,
                        )?;
                        context.simpset = simp.simpset.clone();
                        continue;
                    }
                    ModifierKind::Iff | ModifierKind::IffDel => {
                        modifiers::iff(&mut context, &mut simp, modifier.kind, &fact)?;
                        continue;
                    }
                    ModifierKind::SafeIntro => add_safe_rule(classical, &fact, false)?,
                    ModifierKind::SafeElim => add_safe_rule(classical, &fact, true)?,
                    ModifierKind::SafeDest => {
                        if nprems(&fact) == 0 {
                            return Err(error_exn("Ill-formed destruction rule"));
                        }
                        add_safe_rule(classical, &make_elim(&fact)?, true)?
                    }
                    ModifierKind::Delete => delete_rule(classical, &fact)?,
                    ModifierKind::Simp
                    | ModifierKind::SimpOnly
                    | ModifierKind::SimpDel
                    | ModifierKind::SimpFlip => {
                        simp.simpset = match modifier.kind {
                            ModifierKind::SimpDel | ModifierKind::SimpFlip => {
                                delete_simps(&simp, rules, modifier.kind == ModifierKind::SimpFlip)?
                            }
                            _ => add_simps(&simp, rules)?,
                        };
                        context.simpset = simp.simpset.clone();
                        continue;
                    }
                };
                context.classical = with_claset(classical, claset);
                *split_classical.borrow_mut() = context.classical.clone();
            }
        }
    }
    Ok(ClasimpContext {
        classical: context.classical,
        simp,
        blast_depth_tac: context.blast_depth_tac,
    })
}

fn resolve_rule(mode: RuleMode, rules: &[Thm]) -> Res<GoalTactic> {
    Ok(match mode {
        RuleMode::Resolve => resolve_tac(rules),
        RuleMode::Eliminate => eresolve_tac(rules),
        RuleMode::Destroy => crate::pure::tactic::dresolve_tac(rules)?,
        RuleMode::Forward => {
            let rules = rules.iter().map(make_elim).collect::<Res<Vec<_>>>()?;
            then_goal(resolve_tac(&rules), assume_tac())
        }
    })
}

fn rule_tac(mode: RuleMode, rules: Vec<Thm>, facts: Vec<Thm>) -> Res<GoalTactic> {
    let rules: Rc<[Thm]> = rules.into();
    let facts: Rc<[Thm]> = facts.into();
    Ok(then_all_new(
        Rc::new(move |index| {
            let rules = rules.clone();
            let facts = facts.clone();
            Rc::new(move |state: Thm| {
                if facts.is_empty() {
                    return resolve_rule(mode, &rules)?(index)(state);
                }
                Ok(maps_seq(
                    move |rule: Thm| {
                        resolve_rule(mode, std::slice::from_ref(&rule))?(index)(state.clone())
                    },
                    multi_resolves(&facts, &rules),
                ))
            })
        }),
        norm_hhf_tac()?,
    ))
}

fn default_rules(context: &ProofContext, facts: &[Thm], goal: &Term) -> Vec<Thm> {
    let mut rules = Vec::new();
    for (pair, weighted) in [
        (&context.intuitionistic.safe_rules, false),
        (&context.intuitionistic.rules, false),
        (&context.classical_rules, true),
    ] {
        let mut add = |items: Vec<ContextRule>| {
            let mut items = items;
            let key = |rule: &ContextRule| (if weighted { rule.weight } else { 0 }, rule.tag);
            items.sort_by_key(key);
            for (index, item) in items.iter().enumerate() {
                if items
                    .get(index + 1)
                    .is_none_or(|next| key(item) != key(next))
                {
                    rules.push(item.rule.clone());
                }
            }
        };
        if let Some(fact) = facts.first() {
            add(unify_term_net(&pair.elim, strip_assums_concl(&fact.prop)));
        }
        add(unify_term_net(&pair.intro, strip_assums_concl(goal)));
    }
    rules
}

fn insert_all_tac(facts: &[Thm]) -> Tactic {
    let facts: Rc<[Thm]> = facts.into();
    all_goals(Rc::new(move |index| {
        let facts = facts.clone();
        Rc::new(move |state| insert_tac(&facts, index)?(state))
    }))
}

fn simple_method_head(facts: &[Thm], tactic: GoalTactic) -> Res<Tactic> {
    Ok(then_tac(insert_tac(facts, 1)?, tactic(1)))
}

type Method = Rc<dyn Fn(&[Thm]) -> Res<Tactic>>;

fn evaluate(context: &Rc<ProofContext>, text: &MethodText) -> Method {
    let context = context.clone();
    let text = text.clone();
    Rc::new(move |facts| {
        let tactic = context_tactic::method(&context, &text, facts)?;
        Ok(Rc::new(move |state| {
            Ok(crate::pure::seq::map_seq(
                |(state, _)| Ok(state),
                tactic((state, Vec::new()))?,
            ))
        }))
    })
}

fn evaluate_primitive(context: &Rc<ProofContext>, text: &MethodText) -> Method {
    let context = context.clone();
    match text.clone() {
        MethodText::Auto { depths, modifiers } => Rc::new(move |facts| {
            let insert = insert_all_tac(facts);
            Ok(then_tac(
                insert,
                changed_prop(mk_auto_tac(
                    &get_clasimp(&context, &modifiers)?,
                    depths.0,
                    depths.1,
                )?),
            ))
        }),
        MethodText::Clarsimp { modifiers } => Rc::new(move |facts| {
            let insert = insert_tac(facts, 1)?;
            let clasimp = get_clasimp(&context, &modifiers)?;
            Ok(then_tac(insert, changed_prop(clarsimp_tac(&clasimp)(1))))
        }),
        MethodText::Simp {
            mode,
            all,
            modifiers,
        } => Rc::new(move |facts| {
            let simp = get_clasimp(&context, &modifiers)?.simp;
            let tac = generic_simp_tac(false, mode, &simp);
            Ok(if all {
                then_tac(
                    insert_all_tac(facts),
                    changed_prop(crate::pure::tactical::determ(all_goals(tac))),
                )
            } else {
                then_tac(insert_tac(facts, 1)?, changed_prop(tac(1)))
            })
        }),
        MethodText::Clarify { modifiers } => Rc::new(move |facts| {
            let tac = clarify_tac(&get_clasimp(&context, &modifiers)?.classical);
            Ok(then_tac(insert_tac(facts, 1)?, changed_prop(tac(1))))
        }),
        MethodText::Safe { modifiers } => Rc::new(move |facts| {
            Ok(then_tac(
                insert_all_tac(facts),
                changed_prop(safe_tac(&get_clasimp(&context, &modifiers)?.classical)),
            ))
        }),
        MethodText::GoalMethod { spec, action } => {
            Rc::new(move |facts| goal_args::tactic(&context, &spec, &action, facts))
        }
        MethodText::Contradiction => Rc::new(move |facts| {
            let not_elim = &context.classical.data.not_elim;
            let rules = vec![
                not_elim.clone(),
                crate::pure::thm::permute_prems(0, 1, not_elim)?,
            ];
            Ok(rule_tac(RuleMode::Resolve, rules, facts.to_vec())?(1))
        }),
        MethodText::Atomize { full } => Rc::new(move |facts| {
            if full {
                Ok(changed_prop(crate::pure::object_logic::full_atomize_tac(
                    &context.atomize_rules,
                )?(1)))
            } else {
                Ok(then_tac(
                    insert_tac(facts, 1)?,
                    changed_prop(atomize_prems_tac(&context.atomize_rules)?(1)),
                ))
            }
        }),
        MethodText::SimpleSubst(reference) => Rc::new(move |facts| {
            let [rule] = &*resolve_fact(&context, &reference)? else {
                return Err(error_exn("Expected a single theorem"));
            };
            let data =
                crate::tla::classical_setup::get_hypsubst_data(&crate::tla::logic::load_logic())?;
            simple_method_head(
                facts,
                crate::provers::hypsubst::simple_subst_tac(&data, rule)?,
            )
        }),
        MethodText::HypsubstThin => Rc::new(move |facts| {
            let data =
                crate::tla::classical_setup::get_hypsubst_data(&crate::tla::logic::load_logic())?;
            Ok(then_tac(
                insert_tac(facts, 1)?,
                changed_prop(crate::provers::hypsubst::hyp_subst_tac_thin(&data, true)(1)),
            ))
        }),
        MethodText::Hypsubst => Rc::new(move |facts| {
            Ok(then_tac(
                insert_tac(facts, 1)?,
                changed_prop(crate::pure::tactical::first_goal(
                    context.classical.data.hyp_subst_tacs.clone(),
                )(1)),
            ))
        }),
        MethodText::InsertChained => Rc::new(|facts| Ok(insert_all_tac(facts))),
        MethodText::Assumption => Rc::new(|facts| {
            Ok(match facts {
                [] => assm_tac()?(1),
                [_] => then_all_new(resolve_tac(facts), assume_tac())(1),
                _ => no_tac(),
            })
        }),
        MethodText::This => Rc::new(|facts| {
            Ok(crate::pure::tactical::every(
                facts
                    .iter()
                    .map(|fact| resolve_tac(std::slice::from_ref(fact))(1))
                    .collect(),
            ))
        }),
        MethodText::Insert { facts } => {
            Rc::new(move |_| Ok(insert_all_tac(&get_facts(&context, &facts)?)))
        }
        MethodText::Fail => Rc::new(|_| Ok(no_tac())),
        MethodText::Succeed => Rc::new(|_| Ok(all_tac())),
        MethodText::Sleep(delay) => Rc::new(move |_| {
            Ok(Rc::new(move |state| {
                crate::pure::interrupt::sleep(delay)?;
                Ok(single_seq(state))
            }))
        }),
        MethodText::IntroClasses => Rc::new(|_| Ok(all_goals(Rc::new(|_| no_tac())))),
        MethodText::IntroLocales => Rc::new(|_| Ok(crate::pure::tactic::distinct_subgoals_tac())),
        MethodText::Elim { facts: names } => Rc::new(move |facts| {
            let tac = repeat_all_new(ematch_tac(&get_facts(&context, &names)?));
            Ok(then_tac(insert_tac(facts, 1)?, changed_prop(tac(1))))
        }),
        MethodText::ForwardRule {
            mode,
            assumptions,
            facts: names,
        } => Rc::new(move |facts| {
            let tac = rule_tac(mode, get_facts(&context, &names)?, facts.to_vec())?(1);
            let discharge: Tactic = Rc::new(move |state| {
                if nprems(&state) < assumptions as usize {
                    return Ok(crate::pure::seq::empty_seq());
                }
                let assume = assume_tac()(1);
                let mut results = single_seq(state);
                for _ in 0..assumptions {
                    let assume = assume.clone();
                    results = maps_seq(move |state| assume(state), results);
                }
                Ok(results)
            });
            Ok(then_tac(tac, discharge))
        }),
        MethodText::Force { modifiers } => Rc::new(move |facts| {
            let tactic = force_tac(&get_clasimp(&context, &modifiers)?, &context.atomize_rules)?;
            simple_method_head(facts, tactic)
        }),
        MethodText::Search {
            method,
            simp,
            modifiers,
        } => Rc::new(move |facts| {
            let context_with_rules = get_clasimp(&context, &modifiers)?;
            let classical = if simp {
                addss(&context_with_rules)
            } else {
                context_with_rules.classical
            };
            simple_method_head(
                facts,
                search_tac(method, &classical, &context.atomize_rules)?,
            )
        }),
        MethodText::Rule { facts: names } => Rc::new(move |facts| {
            let rules = get_facts(&context, &names)?;
            if !rules.is_empty() {
                return Ok(rule_tac(RuleMode::Resolve, rules, facts.to_vec())?(1));
            }
            let context = context.clone();
            let facts = facts.to_vec();
            Ok(subgoal(move |goal, i| {
                let rules = default_rules(&context, &facts, goal);
                Ok(rule_tac(RuleMode::Resolve, rules, facts.clone())?(i))
            })(1))
        }),
        MethodText::Blast { depth, modifiers } => Rc::new(move |facts| {
            let classical = get_clasimp(&context, &modifiers)?.classical;
            let tactic = match depth {
                Some(depth) => (context.blast_depth_tac)(&classical, depth)?,
                None => (context.blast_tac)(&classical)?,
            };
            simple_method_head(facts, tactic)
        }),
        MethodText::Fact { facts: names } => Rc::new(move |facts| {
            let rules = get_facts(&context, &names)?;
            let tactic = if rules.is_empty() {
                some_fact_tac(&context.local_facts)
            } else {
                fact_tac(rules)?
            };
            simple_method_head(facts, tactic)
        }),
        MethodText::Unfold { facts: names } => Rc::new(move |facts| {
            let definitions = get_facts(&context, &names)?;
            let unfold = super::local_defs::Direction::Unfold.tactic(&definitions)?;
            Ok(then_tac(insert_all_tac(facts), changed_prop(unfold)))
        }),
        MethodText::Split(names) => Rc::new(move |facts| {
            let split = splitter::method(&get_facts(&context, &names)?)?;
            Ok(then_tac(insert_tac(facts, 1)?, changed_prop(split(1))))
        }),
        MethodText::Subst {
            asm,
            occurrences,
            facts: names,
        } => Rc::new(move |facts| {
            let rules = get_facts(&context, &names)?;
            Ok(then_tac(
                insert_tac(facts, 1)?,
                super::subst::tactic(&context, &rules, asm, &occurrences)?,
            ))
        }),
        MethodText::Induct(args) => {
            Rc::new(move |facts| super::induct::method(&context, &args, facts))
        }
        MethodText::Fold { facts: names } => Rc::new(move |facts| {
            let fold = super::local_defs::Direction::Fold.tactic(&get_facts(&context, &names)?)?;
            Ok(then_tac(insert_all_tac(facts), changed_prop(fold)))
        }),
        MethodText::Iprover { depth, modifiers } => Rc::new(move |facts| {
            let mut intuitionistic = context.intuitionistic.clone();
            for modifier in &modifiers {
                let add = match modifier.kind {
                    ModifierKind::Intro => Some((false, Declaration::Intro)),
                    ModifierKind::SafeIntro => Some((true, Declaration::Intro)),
                    ModifierKind::Elim => Some((false, Declaration::Elim)),
                    ModifierKind::SafeElim => Some((true, Declaration::Elim)),
                    ModifierKind::Dest => Some((false, Declaration::Dest)),
                    ModifierKind::SafeDest => Some((true, Declaration::Dest)),
                    ModifierKind::Delete => None,
                    _ => return Err(error_exn("Invalid iprover modifier")),
                };
                for fact in get_facts(&context, &modifier.facts)? {
                    modify_rule(&mut intuitionistic, &fact, add)?;
                }
            }
            let tactic = then_goal(
                atomize_prems_tac(&context.atomize_rules)?,
                prover_tac_limit(&intuitionistic, depth),
            );
            simple_method_head(facts, tactic)
        }),
        MethodText::Intro { facts: names } => Rc::new(move |facts| {
            let rules = get_facts(&context, &names)?;
            simple_method_head(
                facts,
                Rc::new(move |index| changed_prop(repeat_all_new(match_tac(&rules))(index))),
            )
        }),
        MethodText::MlTactic { tactic, .. } => Rc::new(move |facts| tactic.apply(&context, facts)),
        MethodText::GoalCases(_)
        | MethodText::Repeat1 { .. }
        | MethodText::Then { .. }
        | MethodText::OrElse { .. }
        | MethodText::ThenAllNew { .. }
        | MethodText::SelectGoals { .. }
        | MethodText::Try { .. } => unreachable!("context method"),
    }
}

/// Proof_Context.fact_tac composes the entire fact, including any premises, against the goal.
fn fact_tac(facts: Vec<Thm>) -> Res<GoalTactic> {
    use crate::pure::thm::{ComposeFlags, ComposeRule, bicompose, incr_indexes_thm, prem_of};
    let facts = seq_of_list(facts);
    Ok(then_goal(
        norm_hhf_tac()?,
        Rc::new(move |index| {
            let facts = facts.clone();
            Rc::new(move |state| {
                let goal = prem_of(&state, index)?;
                Ok(maps_seq(
                    move |fact| {
                        let fact = incr_indexes_thm(state.maxidx + 1, &fact)?;
                        let rule = lift_all(&goal, &fact)?;
                        bicompose(
                            ComposeFlags {
                                flatten: true,
                                is_match: false,
                                incremented: true,
                            },
                            ComposeRule {
                                is_elim: false,
                                rule,
                                subgoals: 0,
                            },
                            index,
                            &state,
                        )
                    },
                    facts.clone(),
                ))
            })
        }),
    ))
}

pub(super) fn norm_hhf_tac() -> Res<GoalTactic> {
    let empty = SimpContext {
        simpset: empty_simpset(),
        bounds: 0,
    };
    let context = SimpContext {
        simpset: add_simps(&empty, &[norm_hhf_eq()])?,
        ..empty
    };
    Ok(then_goal(
        resolve_tac(&[asm_rl()]),
        subgoal(move |goal, index| {
            Ok(if is_norm_hhf(false, goal) {
                all_tac()
            } else {
                generic_rewrite_goal_tac(
                    RewriteMode {
                        simprem: true,
                        useprem: false,
                        mutsimp: false,
                    },
                    Rc::new(|_, _| Ok(None)),
                    &context,
                    index,
                )
            })
        }),
    ))
}

fn assume_rule_tac() -> Res<GoalTactic> {
    Ok(then_goal(
        norm_hhf_tac()?,
        subgoal(|goal, index| {
            let params = strip_all_vars(goal);
            let names = variant_list(
                &add_free_names(goal, Vec::new()),
                &params
                    .iter()
                    .map(|param| param.0.clone())
                    .collect::<Vec<Name>>(),
            );
            let maxidx = maxidx_of_term(goal, -1) + 1;
            let vars: Vec<Term> = params
                .iter()
                .enumerate()
                .map(|(offset, param)| mk_var(names[offset].clone(), maxidx, param.1.clone()))
                .rev()
                .collect();
            let body = subst_bounds(&vars, strip_all_body(goal));
            let rules: Vec<Term> = strip_imp_prems(&body)
                .into_iter()
                .filter(|prem| {
                    prem.dest_app().is_some_and(|(fun, _)| {
                        fun.dest_app()
                            .is_some_and(|(head, _)| head.is_const_named("Pure.imp"))
                            || fun.is_const_named("Pure.all")
                    })
                })
                .collect();
            let mut tactic: GoalTactic = Rc::new(|_| no_tac());
            for rule in rules.iter().rev() {
                tactic = append_goal(
                    then_all_new(eresolve_tac(&[norm_hhf(&trivial(rule)?)?]), assume_tac()),
                    tactic,
                );
            }
            Ok(tactic(index))
        }),
    ))
}

fn assm_tac() -> Res<GoalTactic> {
    let cond_rtac = |is_rule: fn(&Term) -> bool, rule: Thm| {
        subgoal(move |goal, index| {
            Ok(if is_rule(strip_assums_concl(goal)) {
                resolve_tac(std::slice::from_ref(&rule))(index)
            } else {
                no_tac()
            })
        })
    };
    Ok(append_goal(
        assume_tac(),
        append_goal(
            assume_rule_tac()?,
            append_goal(
                cond_rtac(is_equals, reflexive_thm()),
                cond_rtac(
                    |concl| {
                        concl
                            .dest_app()
                            .is_some_and(|(fun, _)| fun.is_const_named("Pure.term"))
                    },
                    term_i(),
                ),
            ),
        ),
    ))
}

fn all_assm_tac(assm: GoalTactic, index: i32) -> Tactic {
    Rc::new(move |state: Thm| {
        if index > nprems(&state) as i32 {
            return Ok(single_seq(state));
        }
        or_else(
            then_tac(assm(index), all_assm_tac(assm.clone(), index)),
            all_assm_tac(assm.clone(), index + 1),
        )(state)
    })
}

pub fn initial_proof(
    context: &Rc<ProofContext>,
    text: &MethodText,
    facts: &[Thm],
    state: Thm,
) -> Res<Seq<Thm>> {
    evaluate(context, text)(facts)?(state)
}

fn finish_tac() -> Res<Tactic> {
    let assm = all_assm_tac(assm_tac()?, 1);
    let flexflex = flexflex_tac();
    Ok(Rc::new(move |state| {
        let flexflex = flexflex.clone();
        Ok(filter_seq(
            |result| Ok(nprems(result) == 0),
            maps_seq(move |state| flexflex(state), assm(state)?),
        ))
    }))
}

pub fn finish_proof(state: Thm) -> Res<Seq<Thm>> {
    finish_tac()?(state)
}

/// Proof.local_terminal_proof: by initial terminal runs the initial method with the facts, then
/// the terminal one without them and Method.finish, and succeeds on the first result that leaves
/// no goal.
pub fn terminal_proof(
    context: &Rc<ProofContext>,
    text: &ProofText,
    facts: &[Thm],
    state: Thm,
) -> Res<Seq<Thm>> {
    let terminal = text
        .terminal
        .as_ref()
        .map(|terminal| evaluate(context, terminal));
    let finish = finish_tac()?;
    let results = initial_proof(context, &text.initial, facts, state)?;
    Ok(maps_seq(
        move |result| {
            let terminated = match &terminal {
                None => single_seq(result),
                Some(terminal) => terminal(&[])?(result)?,
            };
            let finish = finish.clone();
            Ok(maps_seq(move |state| finish(state), terminated))
        },
        results,
    ))
}

#[cfg(test)]
mod rule_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::Exception;
    use crate::isar::theory::tokenize;

    fn parse(text: &str) -> Res<MethodText> {
        Ok(parse_proof_text(&tokenize(text)?)?.initial)
    }

    fn modifier(kind: ModifierKind, facts: &[&str]) -> Modifier {
        Modifier {
            kind,
            facts: facts.iter().map(|fact| (*fact).into()).collect(),
        }
    }

    // Method.sections of each method: a fact named like a header's word stays a fact, and a
    // header another method's sections take is no section of this one.
    #[test]
    fn parses_the_sections_each_method_takes() {
        assert_eq!(
            parse("(auto intro: conjI dest: conjunct1)").unwrap(),
            MethodText::Auto {
                depths: (4, 2),
                modifiers: vec![
                    modifier(ModifierKind::Intro, &["conjI"]),
                    modifier(ModifierKind::Dest, &["conjunct1"]),
                ]
            }
        );
        assert_eq!(
            parse("(auto simp add: add dest intro: dest)").unwrap(),
            MethodText::Auto {
                depths: (4, 2),
                modifiers: vec![
                    modifier(ModifierKind::Simp, &["add", "dest"]),
                    modifier(ModifierKind::Intro, &["dest"]),
                ]
            }
        );
        assert_eq!(
            parse("(simp add: simp cong)").unwrap(),
            MethodText::Simp {
                mode: RewriteMode {
                    simprem: true,
                    useprem: true,
                    mutsimp: true
                },
                all: false,
                modifiers: vec![modifier(ModifierKind::Simp, &["simp", "cong"])]
            }
        );
        assert_eq!(
            parse("(rule chooseI dest)").unwrap(),
            MethodText::Rule {
                facts: vec!["chooseI".into(), "dest".into()]
            }
        );
        assert_eq!(
            parse("(fast intro: conjI)").unwrap(),
            MethodText::Search {
                method: Search::Fast,
                simp: false,
                modifiers: vec![modifier(ModifierKind::Intro, &["conjI"])]
            }
        );
        assert_eq!(
            parse("(simp)").unwrap(),
            MethodText::Simp {
                mode: RewriteMode {
                    simprem: true,
                    useprem: true,
                    mutsimp: true
                },
                all: false,
                modifiers: Vec::new()
            }
        );
    }

    #[test]
    fn applies_zenon_methods_to_the_whole_goal() {
        use prove_decide::{Limits, Verdict};
        for (statement, verdict) in [
            (r#"shows "\<And>x. x = x" by (fact refl)"#, Verdict::Unsat),
            (
                r#"fixes x assumes h: "x" shows "x" by fact"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes x assumes h: "x" shows "FALSE" by fact"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes x y assumes h: "x ==> y" shows "x ==> y" by (fact h)"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes x y assumes h: "x ==> y" shows "y" by (fact h)"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes A B C assumes ab: "B ==> A" assumes ac: "C ==> A" assumes c: "C" shows "A" by ((rule ab ac)+, fact c)"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p shows "(p => p) & (p => p)" by ((rule conjI)+, auto)"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p shows "(p => p) & (p => p)" by ((rule refl)+, auto)"#,
                Verdict::Unknown,
            ),
            (
                r#"fixes p shows "p \<union> {} = p" by simp"#,
                Verdict::Unsat,
            ),
            (
                r#"fixes p shows "p \<union> {} = p" by (simp only:)"#,
                Verdict::Unknown,
            ),
        ] {
            let text =
                format!("theory Methods imports Constant Zenon begin lemma t: {statement} end");
            let decision =
                crate::decide::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(decision.verdict, verdict, "{statement}");
        }
    }

    #[test]
    fn declines_what_isabelle_takes_and_the_port_does_not() {
        assert!(matches!(
            parse(r#"(raw_tactic "fn state => Seq.single state")"#),
            Err(Error::Unsupported(_))
        ));
        for text in ["raw_tactic", "tactic"] {
            assert!(matches!(
                parse(text),
                Err(Error::Isabelle(Exception::Error, _))
            ));
        }
    }

    #[test]
    fn rejects_what_isabelle_rejects() {
        for text in [
            r#"(simp ("no_asm"))"#,
            r"(simp (\<open>no_asm\<close>))",
            r#"(blast "3")"#,
            "auto, blast",
            "(simp intro: x)",
            "(blast simp: x)",
            "(auto foo: x)",
            "(rule refl+)",
            "(rule refl)++",
            "no_such_method",
        ] {
            assert!(
                matches!(parse(text), Err(Error::Isabelle(Exception::Error, _))),
                "{text}: {:?}",
                parse(text)
            );
        }
    }
}

#[cfg(test)]
mod combinator_tests {
    use prove_decide::{Limits, Verdict};

    #[test]
    fn composes_methods_on_the_selected_goals() {
        for (statement, proved) in [
            (r#"fixes x shows "x = x" by (rule conjI | rule refl)"#, true),
            (
                r#"fixes x assumes h: "x" shows "x" by (rule conjI | fact h)"#,
                true,
            ),
            (r#"fixes x shows "x" by (rule conjI | rule refl)"#, false),
            (
                r#"fixes x shows "(x=x) & (x=x)" by (rule conjI; rule refl)"#,
                true,
            ),
            (
                r#"fixes x shows "(x=x) & x" by (rule conjI; rule refl)"#,
                false,
            ),
            (
                r#"fixes x shows "(x=x) & (x=x)" by (rule conjI, (auto)[2])"#,
                true,
            ),
            (
                r#"fixes x shows "(x=x) & (x=x)" by (rule conjI, (auto)[])"#,
                false,
            ),
            (
                r#"fixes x shows "(x=x) & (x=x)" by (rule conjI, auto[2])"#,
                false,
            ),
            (
                r#"fixes x shows "(x=x) & (x=x)" by (rule refl | rule conjI; rule refl)"#,
                true,
            ),
            (
                r#"fixes A assumes r: "A ==> TRUE" shows "TRUE" by (rule r | rule trueI)"#,
                false,
            ),
            (
                r#"fixes x shows "x=x" by (rule refl | rule missing)"#,
                false,
            ),
            (r#"fixes x shows "x=x" by (rule refl; rule missing)"#, false),
            (r#"fixes x shows "x=x" by auto[2]"#, false),
            (r#"fixes x shows "x=x" by auto[0]"#, false),
            (r#"fixes x shows "x=x" by auto[]"#, true),
        ] {
            let text =
                format!("theory Methods imports Constant Zenon begin lemma t: {statement} end");
            let result = crate::decide(&text, &Limits::new(f64::INFINITY, None, None)).unwrap();
            assert_eq!(
                result.verdict == Verdict::Unsat,
                proved,
                "{statement}: {result:?}"
            );
        }
    }
}
