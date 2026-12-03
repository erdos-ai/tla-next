//! Outer syntax for Isabelle/TLA+ checking theories and Zenon proofs, after Isabelle2025's
//! Pure/Pure.thy and Pure/Isar/parse_spec.ML.

use crate::error::{Error, Res};
use crate::isar::theory::{
    OuterParser, OuterToken, OuterTokenKind, StatementElement, TheoryConst, checked_binding,
    tokenize,
};

/// A proposition a step states, with the patterns of its `(is ...)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatedProp {
    pub prop: String,
    pub patterns: Vec<String>,
}

/// A fact a step uses: its name, then the tokens of its attributes between `[` and `]`, as
/// `inProductI[where s="..."]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactRef {
    pub literal: bool,
    pub name: String,
    pub selection: Vec<(usize, Option<usize>)>,
    pub attributes: Vec<OuterToken>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// `by METHOD [METHOD]`: the initial method, then the terminal one if there is one.
    By {
        initial: Vec<OuterToken>,
        terminal: Option<Vec<OuterToken>>,
    },
    /// `.`: the claim by assumption, after the facts are used.
    Immediate,
    /// `sorry`: the claim taken without proof, which Zenon writes for a step it can't translate.
    Sorry,
    Block(ProofBlock),
}

/// `proof [METHOD] ... qed`: `None` is `proof -`. Each case is the steps between two `next`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofBlock {
    pub initial: Option<Vec<OuterToken>>,
    pub cases: Vec<Vec<Step>>,
    pub terminal: Option<Vec<OuterToken>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    Have,
    Show,
    Hence,
    /// `then show`: the previous fact is used.
    Thus,
}

pub type Fixes = Vec<(String, Option<String>)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObtainClause {
    pub name: Option<String>,
    pub fixes: Fixes,
    pub groups: FactGroups,
    pub props: Vec<StatedProp>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainKind {
    Then,
    From,
    With,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Calculation {
    Also,
    Finally,
    Moreover,
    Ultimately,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Case {
        name: String,
        binding: Option<String>,
        parameters: Vec<String>,
    },
    Fix(Fixes),
    Obtain {
        clause: ObtainClause,
        using: Vec<FactRef>,
        proof: Proof,
    },
    Consider {
        clauses: Vec<ObtainClause>,
        using: Vec<FactRef>,
        proof: Proof,
    },
    Assume {
        groups: Vec<(Option<String>, usize)>,
        props: Vec<StatedProp>,
    },
    Claim {
        kind: ClaimKind,
        groups: Vec<(Option<String>, usize)>,
        props: Vec<StatedProp>,
        using: Vec<FactRef>,
        proof: Proof,
    },
    Chain(ChainKind, Vec<FactRef>),
    Note(Vec<(Option<String>, Vec<FactRef>)>),
    Calculate(Calculation, Vec<FactRef>),
    Define {
        variable: String,
        name: Option<String>,
        equation: StatedProp,
    },
    Let {
        pattern: String,
        term: String,
    },
    /// `sorry` where a case's steps stand, which Zenon writes in place of the steps it can't
    /// translate; whether Isabelle takes it there is the checker's to decide, not the reader's.
    Sorry,
    /// An ML command, which tlapm writes to mark where an obligation's proof starts and ends.
    MlCommand(String),
}

/// One lemma of a checking theory: its statement, as the goal theory's, and its proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckingLemma {
    pub name: String,
    pub elements: Vec<StatementElement>,
    pub groups: FactGroups,
    pub shows: Vec<StatedProp>,
    pub using: Vec<FactRef>,
    pub proof: Proof,
}

impl CheckingLemma {
    pub(crate) fn direct_show(
        &self,
    ) -> Res<Option<(&[FactRef], &[OuterToken], Option<&[OuterToken]>)>> {
        let Proof::Block(ProofBlock {
            initial: None,
            terminal: None,
            cases,
        }) = &self.proof
        else {
            return Ok(None);
        };
        let ([case], [shows]) = (cases.as_slice(), self.shows.as_slice()) else {
            return Ok(None);
        };
        let mut method = None;
        for step in case {
            match step {
                Step::MlCommand(command) => check_ml_command(command)?,
                Step::Claim {
                    kind: ClaimKind::Show,
                    props,
                    using,
                    proof: Proof::By { initial, terminal },
                    ..
                } if method.is_none()
                    && matches!(props.as_slice(), [p] if p.patterns.is_empty()
                        && super::theory::is_whole_goal(&shows.patterns, &p.prop)) =>
                {
                    method = Some((using.as_slice(), initial.as_slice(), terminal.as_deref()));
                }
                _ => return Ok(None),
            }
        }
        Ok(method)
    }
}

/// The theory `Isabelle.thy_header` and `thy_write` write for a module's proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckingTheory {
    pub name: String,
    pub imports: Vec<String>,
    pub commands: Vec<TheoryCommand>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryCommand {
    Consts(Vec<TheoryConst>),
    Lemma(CheckingLemma),
    Lemmas { name: String, facts: Vec<FactRef> },
}

const PROOF_KEYWORDS: &[&str] = &[
    "hence",
    "then",
    "from",
    "with",
    "note",
    "also",
    "finally",
    "moreover",
    "ultimately",
    "define",
    "where",
    "fix",
    "obtain",
    "consider",
    "case",
    "..",
    ".",
    "proof",
    "qed",
    "next",
    "assume",
    "have",
    "show",
    "thus",
    "let",
    "using",
    "by",
    "sorry",
    "is",
    "ML_command",
    "fixes",
    "assumes",
    "shows",
    "lemmas",
    "end",
    "consts",
    "and",
];

fn is_symbol(parser: &OuterParser, symbol: &str) -> bool {
    parser
        .peek()
        .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
}

fn is_proof_keyword(parser: &OuterParser) -> bool {
    parser.peek().is_some_and(|token| {
        token.kind == OuterTokenKind::Word
            && (PROOF_KEYWORDS.contains(&token.text.as_str()) || is_thm_keyword(&token.text))
    })
}

pub(super) fn is_command(parser: &OuterParser) -> bool {
    is_proof_keyword(parser)
        && !parser.peek().is_some_and(|token| {
            matches!(
                token.text.as_str(),
                "and" | "is" | "where" | "fixes" | "assumes" | "shows"
            )
        })
}

fn is_fact_name(parser: &OuterParser) -> bool {
    parser
        .peek()
        .is_some_and(|token| token.kind == OuterTokenKind::Word)
        && !is_proof_keyword(parser)
}

fn fact_name(parser: &mut OuterParser) -> Res<String> {
    if !is_fact_name(parser) {
        return Err(parser.syntax_error());
    }
    parser.position += 1;
    Ok(parser.tokens[parser.position - 1].text.clone())
}

fn is_binding(parser: &OuterParser) -> bool {
    is_fact_name(parser) || parser.is_kind(OuterTokenKind::String)
}

fn fact_binding(parser: &mut OuterParser) -> Res<String> {
    if parser.is_kind(OuterTokenKind::String) {
        parser.string()
    } else {
        fact_name(parser)
    }
}

fn is_fact_ref(parser: &OuterParser) -> bool {
    is_binding(parser) || parser.is_kind(OuterTokenKind::Cartouche)
}

fn fact_ref(parser: &mut OuterParser) -> Res<FactRef> {
    if !is_fact_ref(parser) {
        return Err(parser.syntax_error());
    }
    super::attributes::read_fact_ref(&parser.tokens, &mut parser.position)
}

fn fact_refs(parser: &mut OuterParser) -> Res<Vec<FactRef>> {
    let mut facts = vec![fact_ref(parser)?];
    while is_fact_ref(parser) {
        facts.push(fact_ref(parser)?);
    }
    Ok(facts)
}

fn method(parser: &mut OuterParser) -> Res<Vec<OuterToken>> {
    let start = parser.position;
    if is_symbol(parser, "(") {
        let mut depth = 0;
        loop {
            let Some(token) = parser.peek() else {
                return Err(parser.syntax_error());
            };
            if token.kind == OuterTokenKind::Symbol {
                match token.text.as_str() {
                    "(" => depth += 1,
                    ")" => depth -= 1,
                    _ => {}
                }
            }
            parser.position += 1;
            if depth == 0 {
                break;
            }
        }
    } else if is_symbol(parser, "-") {
        parser.position += 1;
    } else {
        fact_name(parser)?;
    }
    loop {
        if is_symbol(parser, "?") || is_symbol(parser, "+") {
            parser.position += 1;
        } else if is_symbol(parser, "[") {
            parser.position += 1;
            if !is_symbol(parser, "]") {
                parser.name()?;
            }
            parser.expect_symbol("]")?;
        } else {
            break;
        }
    }
    Ok(parser.tokens[start..parser.position].to_vec())
}

fn is_method_start(parser: &OuterParser) -> bool {
    is_symbol(parser, "(") || is_symbol(parser, "-") || is_fact_name(parser)
}

fn patterns(parser: &mut OuterParser) -> Res<Vec<String>> {
    let is_patterns = is_symbol(parser, "(")
        && parser
            .tokens
            .get(parser.position + 1)
            .is_some_and(|token| token.kind == OuterTokenKind::Word && token.text == "is");
    if !is_patterns {
        return Ok(Vec::new());
    }
    parser.position += 2;
    let mut patterns = vec![parser.string()?];
    while parser.is_kind(OuterTokenKind::String) {
        patterns.push(parser.string()?);
    }
    parser.expect_symbol(")")?;
    Ok(patterns)
}

fn prop_text(parser: &mut OuterParser) -> Res<String> {
    if is_fact_name(parser)
        || parser.is_kind(OuterTokenKind::Var)
        || parser.is_kind(OuterTokenKind::Cartouche)
    {
        parser.position += 1;
        Ok(parser.tokens[parser.position - 1].text.clone())
    } else {
        parser.string()
    }
}

fn stated_prop(parser: &mut OuterParser) -> Res<StatedProp> {
    Ok(StatedProp {
        prop: prop_text(parser)?,
        patterns: patterns(parser)?,
    })
}

fn stated_props(parser: &mut OuterParser) -> Res<Vec<StatedProp>> {
    let mut props = vec![stated_prop(parser)?];
    while is_fact_name(parser)
        || parser.is_kind(OuterTokenKind::Var)
        || parser.is_kind(OuterTokenKind::String)
        || parser.is_kind(OuterTokenKind::Cartouche)
    {
        props.push(stated_prop(parser)?);
    }
    Ok(props)
}

fn binding(parser: &mut OuterParser) -> Res<Option<String>> {
    let is_named = is_binding(parser)
        && parser
            .tokens
            .get(parser.position + 1)
            .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == ":");
    if !is_named {
        return Ok(None);
    }
    let name = checked_binding(fact_binding(parser)?)?;
    parser.expect_symbol(":")?;
    Ok(Some(name))
}

pub type FactGroups = Vec<(Option<String>, usize)>;

fn statement_groups(parser: &mut OuterParser) -> Res<(FactGroups, Vec<StatedProp>)> {
    let mut groups = Vec::new();
    let mut props = Vec::new();
    loop {
        let name = binding(parser)?;
        let group = stated_props(parser)?;
        groups.push((name, group.len()));
        props.extend(group);
        if !parser.is_word("and") {
            break;
        }
        parser.position += 1;
    }
    Ok((groups, props))
}

fn default_method() -> Vec<OuterToken> {
    vec![OuterToken {
        kind: OuterTokenKind::Word,
        text: "standard".into(),
    }]
}

fn proof(parser: &mut OuterParser) -> Res<Proof> {
    if parser.is_word("by") {
        parser.position += 1;
        let initial = method(parser)?;
        let terminal = if is_method_start(parser) {
            Some(method(parser)?)
        } else {
            None
        };
        Ok(Proof::By { initial, terminal })
    } else if parser.is_word("..") {
        parser.position += 1;
        Ok(Proof::By {
            initial: default_method(),
            terminal: None,
        })
    } else if parser.is_word(".") {
        parser.position += 1;
        Ok(Proof::Immediate)
    } else if parser.is_word("sorry") {
        parser.position += 1;
        Ok(Proof::Sorry)
    } else if parser.is_word("proof") {
        Ok(Proof::Block(proof_block(parser)?))
    } else {
        Err(parser.syntax_error())
    }
}

pub(crate) fn proof_block(parser: &mut OuterParser) -> Res<ProofBlock> {
    parser.expect_word("proof")?;
    let initial = if is_symbol(parser, "-") {
        parser.position += 1;
        None
    } else if is_method_start(parser) {
        Some(method(parser)?)
    } else {
        Some(default_method())
    };
    let mut cases = vec![Vec::new()];
    loop {
        if parser.is_word("qed") {
            parser.position += 1;
            let terminal = if is_method_start(parser) {
                Some(method(parser)?)
            } else {
                None
            };
            return Ok(ProofBlock {
                initial,
                cases,
                terminal,
            });
        }
        if parser.is_word("next") {
            parser.position += 1;
            cases.push(Vec::new());
            continue;
        }
        let step = step(parser)?;
        cases.last_mut().expect("a case").push(step);
    }
}

fn fix_name(parser: &mut OuterParser) -> Res<String> {
    let name = if parser.is_kind(OuterTokenKind::String) {
        parser.string()?
    } else {
        fact_name(parser)?
    };
    if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        || name.ends_with('_')
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\''))
    {
        return Err(crate::error::error_exn(format!("Bad name: {name}")));
    }
    Ok(name)
}

pub(super) fn fixes(parser: &mut OuterParser) -> Res<Fixes> {
    let mut fixes = Vec::new();
    loop {
        let mut names = vec![fix_name(parser)?];
        while is_fact_name(parser) || parser.is_kind(OuterTokenKind::String) {
            names.push(fix_name(parser)?);
        }
        let ty = if is_symbol(parser, ":") {
            parser.expect_symbol(":")?;
            parser.expect_symbol(":")?;
            Some(parser.name_or_string()?)
        } else {
            None
        };
        fixes.extend(names.into_iter().map(|name| (name, ty.clone())));
        if !parser.is_word("and") {
            break;
        }
        parser.position += 1;
    }
    Ok(fixes)
}

fn obtain_clause(parser: &mut OuterParser, consider: bool) -> Res<ObtainClause> {
    let name = if is_symbol(parser, "(") {
        parser.position += 1;
        let name = checked_binding(fact_name(parser)?)?;
        parser.expect_symbol(")")?;
        Some(name)
    } else {
        None
    };
    let start = parser.position;
    let fixes = match fixes(parser) {
        Ok(fixes) if parser.is_word("where") => {
            parser.position += 1;
            fixes
        }
        _ => {
            parser.position = start;
            Vec::new()
        }
    };
    let (groups, props) = statement_groups(parser)?;
    if consider
        && (groups.iter().any(|(name, _)| name.is_some())
            || props.iter().any(|p| !p.patterns.is_empty()))
    {
        return Err(parser.syntax_error());
    }
    Ok(ObtainClause {
        name,
        fixes,
        groups,
        props,
    })
}

fn obtain_step(parser: &mut OuterParser) -> Res<Step> {
    let consider = parser.is_word("consider");
    parser.position += 1;
    let clause = obtain_clause(parser, consider)?;
    let mut alternatives = Vec::new();
    while consider && is_symbol(parser, "|") {
        parser.position += 1;
        alternatives.push(obtain_clause(parser, true)?);
    }
    let using = if parser.is_word("using") {
        parser.position += 1;
        fact_refs(parser)?
    } else {
        Vec::new()
    };
    let proof = proof(parser)?;
    Ok(if consider {
        let clauses = std::iter::once(clause).chain(alternatives).collect();
        Step::Consider {
            clauses,
            using,
            proof,
        }
    } else {
        Step::Obtain {
            clause,
            using,
            proof,
        }
    })
}

fn step(parser: &mut OuterParser) -> Res<Step> {
    let Some(token) = parser.peek() else {
        return Err(parser.syntax_error());
    };
    if token.kind != OuterTokenKind::Word {
        return Err(parser.syntax_error());
    }
    match token.text.as_str() {
        "case" => {
            parser.position += 1;
            let binding = binding(parser)?;
            let parenthesized = is_symbol(parser, "(");
            if parenthesized {
                parser.position += 1;
            }
            let name = fact_binding(parser)?;
            let mut parameters = Vec::new();
            if parenthesized {
                while is_binding(parser) {
                    parameters.push(if parser.is_word("_") {
                        fact_name(parser)?
                    } else {
                        fix_name(parser)?
                    });
                }
                parser.expect_symbol(")")?;
            }
            Ok(Step::Case {
                name,
                binding,
                parameters,
            })
        }
        "fix" => {
            parser.position += 1;
            Ok(Step::Fix(fixes(parser)?))
        }
        "obtain" | "consider" => obtain_step(parser),
        "assume" => {
            parser.position += 1;
            let (groups, props) = statement_groups(parser)?;
            Ok(Step::Assume { groups, props })
        }
        "have" | "hence" | "show" | "thus" => {
            let kind = match token.text.as_str() {
                "have" => ClaimKind::Have,
                "show" => ClaimKind::Show,
                "hence" => ClaimKind::Hence,
                _ => ClaimKind::Thus,
            };
            parser.position += 1;
            let (groups, props) = statement_groups(parser)?;
            let using = if parser.is_word("using") {
                parser.position += 1;
                fact_refs(parser)?
            } else {
                Vec::new()
            };
            Ok(Step::Claim {
                kind,
                groups,
                props,
                using,
                proof: proof(parser)?,
            })
        }
        "then" | "from" | "with" => {
            let kind = match token.text.as_str() {
                "then" => ChainKind::Then,
                "from" => ChainKind::From,
                _ => ChainKind::With,
            };
            parser.position += 1;
            let facts = if kind == ChainKind::Then {
                Vec::new()
            } else {
                fact_refs(parser)?
            };
            Ok(Step::Chain(kind, facts))
        }
        "note" => {
            parser.position += 1;
            let mut bindings = Vec::new();
            loop {
                let name = if parser
                    .tokens
                    .get(parser.position + 1)
                    .is_some_and(|t| t.kind == OuterTokenKind::Symbol && t.text == "=")
                {
                    let name = checked_binding(fact_name(parser)?)?;
                    parser.expect_symbol("=")?;
                    Some(name)
                } else {
                    None
                };
                bindings.push((name, fact_refs(parser)?));
                if !parser.is_word("and") {
                    break;
                }
                parser.position += 1;
            }
            Ok(Step::Note(bindings))
        }
        "also" | "finally" | "moreover" | "ultimately" => {
            let kind = match token.text.as_str() {
                "also" => Calculation::Also,
                "finally" => Calculation::Finally,
                "moreover" => Calculation::Moreover,
                _ => Calculation::Ultimately,
            };
            parser.position += 1;
            let rules = if matches!(kind, Calculation::Also | Calculation::Finally)
                && is_symbol(parser, "(")
            {
                parser.position += 1;
                let rules = fact_refs(parser)?;
                parser.expect_symbol(")")?;
                rules
            } else {
                Vec::new()
            };
            Ok(Step::Calculate(kind, rules))
        }
        "define" => {
            parser.position += 1;
            let variable = checked_binding(fact_name(parser)?)?;
            parser.expect_word("where")?;
            let name = binding(parser)?;
            let equation = stated_prop(parser)?;
            Ok(Step::Define {
                variable,
                name,
                equation,
            })
        }
        "let" => {
            parser.position += 1;
            let pattern = prop_text(parser)?;
            parser.expect_symbol("=")?;
            Ok(Step::Let {
                pattern,
                term: prop_text(parser)?,
            })
        }
        "sorry" => {
            parser.position += 1;
            Ok(Step::Sorry)
        }
        "ML_command" => {
            parser.position += 1;
            Ok(Step::MlCommand(cartouche(parser)?))
        }
        _ => Err(parser.syntax_error()),
    }
}

fn cartouche(parser: &mut OuterParser) -> Res<String> {
    if !parser.is_kind(OuterTokenKind::Cartouche) {
        return Err(parser.syntax_error());
    }
    parser.position += 1;
    Ok(parser.tokens[parser.position - 1].text.clone())
}

/// Isabelle.thy_header and thy_write only print progress. Other ML commands can change the
/// theory or fail, so the native checker cannot skip them.
pub(crate) fn check_ml_command(command: &str) -> Res<()> {
    let command = command.trim();
    if command == r#"writeln ("*** TLAPS PARSED\n");"# {
        return Ok(());
    }
    if let Some(id) = command
        .strip_prefix(r#"writeln "*** TLAPS ENTER "#)
        .or_else(|| command.strip_prefix(r#"writeln "*** TLAPS EXIT "#))
        .and_then(|s| s.strip_suffix(r#"";"#))
        && !id.is_empty()
        && id.bytes().all(|c| c.is_ascii_digit())
    {
        return Ok(());
    }
    Err(Error::Unsupported("Isabelle's ML_command".into()))
}

/// A proof as Zenon writes it, `proof ... qed`, alone.
pub fn parse_proof(text: &str) -> Res<ProofBlock> {
    let mut parser = OuterParser {
        tokens: tokenize(text)?,
        position: 0,
    };
    let block = proof_block(&mut parser)?;
    if parser.position != parser.tokens.len() {
        return Err(parser.syntax_error());
    }
    Ok(block)
}

fn is_thm_keyword(word: &str) -> bool {
    matches!(word, "lemma" | "theorem" | "corollary" | "proposition")
}

fn lemma(parser: &mut OuterParser) -> Res<CheckingLemma> {
    parser.position += 1;
    let start = parser.position;
    let mut name = binding(parser)?.unwrap_or_default();
    let mut elements = Vec::new();
    let long = parser.is_word("fixes") || parser.is_word("assumes") || parser.is_word("shows");
    while parser.is_word("fixes") || parser.is_word("assumes") {
        if parser.is_word("fixes") {
            parser.position += 1;
            for (name, ty) in fixes(parser)? {
                elements.push(StatementElement::Fixes {
                    names: vec![name],
                    ty,
                });
            }
        } else {
            parser.position += 1;
            loop {
                let name = binding(parser)?.unwrap_or_default();
                let mut props = vec![prop_text(parser)?];
                while is_fact_name(parser)
                    || parser.is_kind(OuterTokenKind::Var)
                    || parser.is_kind(OuterTokenKind::String)
                    || parser.is_kind(OuterTokenKind::Cartouche)
                {
                    props.push(prop_text(parser)?);
                }
                elements.push(StatementElement::Assumes { name, props });
                if !parser.is_word("and") {
                    break;
                }
                parser.position += 1;
            }
        }
    }
    if long {
        parser.expect_word("shows")?;
    } else {
        parser.position = start;
        name.clear();
    }
    let (groups, shows) = statement_groups(parser)?;
    let using = if parser.is_word("using") {
        parser.position += 1;
        fact_refs(parser)?
    } else {
        Vec::new()
    };
    Ok(CheckingLemma {
        name,
        elements,
        groups,
        shows,
        using,
        proof: proof(parser)?,
    })
}

fn unsupported_theory() -> Error {
    Error::Unsupported("an Isabelle theory outside tlapm's checking-theory syntax".into())
}

pub fn parse_checking_theory(text: &str) -> Res<CheckingTheory> {
    let mut parser = OuterParser {
        tokens: tokenize(text)?,
        position: 0,
    };
    if parser.is_name() && !parser.is_word("theory") {
        return Err(unsupported_theory());
    }
    parser.expect_word("theory")?;
    let name = parser.name()?;
    parser.expect_word("imports")?;
    if parser.is_word("begin") {
        return Err(parser.syntax_error());
    }
    let mut imports = vec![parser.name()?];
    while !parser.is_word("begin") {
        imports.push(parser.name()?);
    }
    parser.expect_word("begin")?;
    let mut commands = Vec::new();
    loop {
        if parser.is_word("ML_command") {
            parser.position += 1;
            check_ml_command(&cartouche(&mut parser)?)?;
        } else if parser.is_word("consts") {
            commands.push(TheoryCommand::Consts(parser.const_declarations()?));
        } else if parser
            .peek()
            .is_some_and(|t| t.kind == OuterTokenKind::Word && is_thm_keyword(&t.text))
        {
            commands.push(TheoryCommand::Lemma(lemma(&mut parser)?));
        } else if parser.is_word("lemmas") {
            parser.position += 1;
            let name = checked_binding(fact_name(&mut parser)?)?;
            parser.expect_symbol("=")?;
            let facts = fact_refs(&mut parser)?;
            commands.push(TheoryCommand::Lemmas { name, facts });
        } else if parser.is_name() {
            return Err(unsupported_theory());
        } else {
            break;
        }
    }
    parser.expect_word("end")?;
    if parser.position != parser.tokens.len() {
        return Err(parser.syntax_error());
    }
    Ok(CheckingTheory {
        name,
        imports,
        commands,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::rc::Rc;

    use super::*;
    use crate::error::Error;
    use crate::isar::inner_syntax::parse_prop;
    use crate::isar::type_check::{NameScope, PropToCheck, check_props};
    use crate::pure::logic::tests::show;
    use crate::tla::logic::load_logic;

    macro_rules! proofs {
        ($($name:literal),* $(,)?) => {
            [$((
                $name,
                include_str!(concat!("../../../../../../tests/fixtures/zenon/proved/", $name, ".isar")),
            )),*]
        };
    }

    const PROOFS: [(&str, &str); 20] = proofs!(
        "AtomicBakeryWithoutSMT-116",
        "AtomicBakeryWithoutSMT-414",
        "BubbleSort-14",
        "ByzPaxos-VoteProof-770",
        "EWD687a_proof-55",
        "EWD998PCal_proof-186",
        "EmptySetEqCases_proofs-630",
        "EmptySetEqCases_proofs-643",
        "FiniteSetTheorems_proofs-138",
        "FiniteSetTheorems_proofs-467",
        "FiniteSetTheorems_proofs-536",
        "FiniteSetTheorems_proofs-557",
        "FiniteSetTheorems_proofs-657",
        "NestedCdot_test-1",
        "SnapShot_test-142",
        "VoteProof-3",
        "VoteProof-429",
        "WellFoundedInduction_proofs-261",
        "bcastByz-720",
        "setEuclid_test-105",
    );

    const SETEQUAL: &str =
        include_str!("../../../../../../tests/fixtures/isabelle/setequal-zenon.thy");

    #[derive(Debug, Default, PartialEq, Eq)]
    struct Counts {
        proof: usize,
        next: usize,
        assume: usize,
        claim: usize,
        by: usize,
        immediate: usize,
        sorry: usize,
        let_: usize,
    }

    fn count_proof(proof: &Proof, counts: &mut Counts) {
        match proof {
            Proof::By { .. } => counts.by += 1,
            Proof::Immediate => counts.immediate += 1,
            Proof::Sorry => counts.sorry += 1,
            Proof::Block(block) => count_block(block, counts),
        }
    }

    fn count_block(block: &ProofBlock, counts: &mut Counts) {
        counts.proof += 1;
        counts.next += block.cases.len() - 1;
        for step in block.cases.iter().flatten() {
            match step {
                Step::Fix(_) | Step::Case { .. } => {}
                Step::Obtain { proof, .. } | Step::Consider { proof, .. } => {
                    count_proof(proof, counts)
                }
                Step::Assume { .. } => counts.assume += 1,
                Step::Claim { proof, .. } => {
                    counts.claim += 1;
                    count_proof(proof, counts);
                }
                Step::Let { .. } => counts.let_ += 1,
                Step::Sorry => counts.sorry += 1,
                Step::Define { .. }
                | Step::Chain(..)
                | Step::Calculate(..)
                | Step::Note(_)
                | Step::MlCommand(_) => {}
            }
        }
    }

    fn count_words(text: &str) -> Counts {
        let mut counts = Counts::default();
        let tokens = tokenize(text).unwrap();
        for (index, token) in tokens.iter().enumerate() {
            match (token.kind, token.text.as_str()) {
                (OuterTokenKind::Word, "proof") => counts.proof += 1,
                (OuterTokenKind::Word, "next") => counts.next += 1,
                (OuterTokenKind::Word, "assume") => counts.assume += 1,
                (OuterTokenKind::Word, "have" | "show" | "thus") => counts.claim += 1,
                (OuterTokenKind::Word, "by") => counts.by += 1,
                (OuterTokenKind::Word, "sorry") => counts.sorry += 1,
                (OuterTokenKind::Word, "let") => counts.let_ += 1,
                (OuterTokenKind::Word, ".") if tokens[index - 1].kind == OuterTokenKind::String => {
                    counts.immediate += 1
                }
                _ => {}
            }
        }
        counts
    }

    fn method_text(tokens: &[OuterToken]) -> String {
        tokens
            .iter()
            .map(|token| match token.kind {
                OuterTokenKind::String => format!("\"{}\"", token.text),
                _ => token.text.clone(),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn reads_every_command_of_zenons_proofs() {
        for (name, text) in PROOFS {
            let block = parse_proof(text).unwrap_or_else(|error| panic!("{name}: {error:?}"));
            assert_eq!(
                block.initial.as_deref().map(method_text).as_deref(),
                Some("( rule zenon_nnpp )"),
                "{name}"
            );
            let mut counts = Counts::default();
            count_block(&block, &mut counts);
            assert_eq!(counts, count_words(text), "{name}");
        }
    }

    #[test]
    fn reads_the_checking_theory_of_a_module() {
        let theory = parse_checking_theory(SETEQUAL).unwrap();
        assert_eq!(theory.name, "setequal");
        assert_eq!(theory.imports, ["Constant", "Zenon"]);
        let [TheoryCommand::Consts(consts), TheoryCommand::Lemma(lemma)] = &theory.commands[..]
        else {
            panic!("one constant declaration and one lemma");
        };
        assert_eq!(consts.len(), 8);
        assert_eq!(lemma.name, "ob'1");
        assert_eq!(
            lemma.elements,
            [
                StatementElement::Fixes {
                    names: vec!["a_CONSTANTunde_Sunde_a".into()],
                    ty: None
                },
                StatementElement::Fixes {
                    names: vec!["a_CONSTANTunde_Tunde_a".into()],
                    ty: None
                },
            ]
        );
        assert_eq!(lemma.shows[0].patterns, ["PROP ?ob'1"]);
        let Proof::Block(ProofBlock {
            initial: None,
            terminal: None,
            cases,
        }) = &lemma.proof
        else {
            panic!("proof -");
        };
        let [
            Step::MlCommand(enter),
            Step::Claim {
                kind: ClaimKind::Show,
                groups,
                props,
                using,
                proof: Proof::Block(zenon),
            },
            Step::MlCommand(exit),
        ] = &cases[..].iter().flatten().collect::<Vec<_>>()[..]
        else {
            panic!("the obligation's markers around its proof");
        };
        assert_eq!(enter.trim(), "writeln \"*** TLAPS ENTER 1\";");
        assert_eq!(exit.trim(), "writeln \"*** TLAPS EXIT 1\";");
        assert_eq!(
            props,
            &[StatedProp {
                prop: "PROP ?ob'1".into(),
                patterns: Vec::new()
            }]
        );
        assert!(using.is_empty());
        assert_eq!(groups, &[(None, 1)]);
        assert_eq!(
            zenon.initial.as_deref().map(method_text).as_deref(),
            Some("( rule zenon_nnpp )")
        );
        let [Step::Assume { groups, props }, ..] = &zenon.cases[0][..] else {
            panic!("the negated goal first");
        };
        assert_eq!(groups, &[(Some("z_Ha".into()), 1)]);
        assert_eq!(props[0].patterns, ["?z_hb~=?z_he"]);
        let Some(Step::Claim {
            kind: ClaimKind::Show,
            props,
            proof: Proof::Block(cases),
            ..
        }) = zenon.cases[0].last()
        else {
            panic!("show FALSE by cases last");
        };
        assert_eq!(props[0].prop, "FALSE");
        assert_eq!(
            cases.initial.as_deref().map(method_text).as_deref(),
            Some("( rule zenon_notequiv [ OF z_Hp ] )")
        );
        assert_eq!(cases.cases.len(), 2);
        let mut counts = Counts::default();
        count_block(zenon, &mut counts);
        let start = SETEQUAL.find("(* BEGIN-PROOF *)").unwrap();
        let end = SETEQUAL.find("(* END-PROOF *)").unwrap();
        assert_eq!(counts, count_words(&SETEQUAL[start..end]));
    }

    #[test]
    fn reads_the_methods_and_steps_zenon_writes() {
        let block = parse_proof(
            "proof (rule zenon_nnpp)\n assume z_Ha: \"a\" \"b\" (is \"?x\" \"?y\")\n \
             let ?z_hx = \"CHOOSE x : P(x)\"\n have z_Hb: \"c\" using v'1 v'2 by blast\n \
             have \"f\" using inProductI[where s=\"<<S, T>>\"] by auto\n \
             have \"d\" by (unfold z_Hb_z_Ha, fact z_Ha)\n thus \"e\" .\n \
             show FALSE by (rule zenon_sa_2)+ (rule notE)? next show FALSE sorry\nqed",
        )
        .unwrap();
        let [first, second] = &block.cases[..] else {
            panic!("two cases");
        };
        assert_eq!(
            first[0],
            Step::Assume {
                groups: vec![(Some("z_Ha".into()), 2)],
                props: vec![
                    StatedProp {
                        prop: "a".into(),
                        patterns: Vec::new()
                    },
                    StatedProp {
                        prop: "b".into(),
                        patterns: vec!["?x".into(), "?y".into()]
                    },
                ],
            }
        );
        assert_eq!(
            first[1],
            Step::Let {
                pattern: "?z_hx".into(),
                term: "CHOOSE x : P(x)".into()
            }
        );
        let Step::Claim {
            using,
            proof:
                Proof::By {
                    initial,
                    terminal: None,
                },
            ..
        } = &first[2]
        else {
            panic!("have using by");
        };
        assert_eq!(
            using
                .iter()
                .map(|fact| fact.name.as_str())
                .collect::<Vec<_>>(),
            ["v'1", "v'2"]
        );
        assert_eq!(method_text(initial), "blast");
        let Step::Claim { using, .. } = &first[3] else {
            panic!("have using a fact with attributes");
        };
        assert_eq!(using[0].name, "inProductI");
        assert_eq!(method_text(&using[0].attributes), "where s = \"<<S, T>>\"");
        let Step::Claim {
            proof: Proof::By { initial, .. },
            ..
        } = &first[4]
        else {
            panic!("have by");
        };
        assert_eq!(method_text(initial), "( unfold z_Hb_z_Ha , fact z_Ha )");
        assert!(matches!(
            &first[5],
            Step::Claim {
                kind: ClaimKind::Thus,
                proof: Proof::Immediate,
                ..
            }
        ));
        let Step::Claim {
            proof:
                Proof::By {
                    initial,
                    terminal: Some(terminal),
                },
            ..
        } = &first[6]
        else {
            panic!("by with a terminal method");
        };
        assert_eq!(method_text(initial), "( rule zenon_sa_2 ) +");
        assert_eq!(method_text(terminal), "( rule notE ) ?");
        assert!(matches!(
            &second[..],
            [Step::Claim {
                proof: Proof::Sorry,
                ..
            }]
        ));
    }

    fn collect_props<'a>(block: &'a ProofBlock, props: &mut Vec<&'a str>) {
        for step in block.cases.iter().flatten() {
            match step {
                Step::Assume { props: stated, .. } => {
                    props.extend(stated.iter().map(|stated| stated.prop.as_str()))
                }
                Step::Claim {
                    props: stated,
                    proof,
                    ..
                } => {
                    props.extend(stated.iter().map(|stated| stated.prop.as_str()));
                    if let Proof::Block(inner) = proof {
                        collect_props(inner, props);
                    }
                }
                Step::Fix(_) | Step::Case { .. } => {}
                Step::Obtain { clause, .. } => {
                    props.extend(clause.props.iter().map(|p| p.prop.as_str()));
                }
                Step::Consider { clauses, .. } => {
                    props.extend(
                        clauses
                            .iter()
                            .flat_map(|clause| clause.props.iter().map(|p| p.prop.as_str())),
                    );
                }
                Step::Let { term, .. } => props.push(term),
                Step::Define { equation, .. } => props.push(&equation.prop),
                Step::Chain(..)
                | Step::Calculate(..)
                | Step::Note(_)
                | Step::Sorry
                | Step::MlCommand(_) => {}
            }
        }
    }

    /// Every proposition and `let` term of Zenon's proofs reads, in the ASCII notation Zenon
    /// writes, but for those with Zenon's ` -.` for arith.minus, which no theory of
    /// Isabelle/TLA+ declares (only the stale SMT.thy writes it), so Isabelle rejects them too.
    #[test]
    fn reads_the_propositions_of_zenons_proofs() {
        let mut read = 0;
        let mut with_minus = 0;
        for (name, text) in PROOFS {
            let mut props = Vec::new();
            let block = parse_proof(text).unwrap();
            collect_props(&block, &mut props);
            for prop in props {
                match parse_prop(prop) {
                    Ok(_) => read += 1,
                    Err(Error::Isabelle(_, message))
                        if message == "Inner syntax error at: ." && prop.contains(" -.") =>
                    {
                        with_minus += 1;
                    }
                    Err(error) => panic!("{name}: {prop}: {error:?}"),
                }
            }
        }
        assert_eq!((read, with_minus), (2054, 9));
    }

    #[test]
    fn unfolds_zenons_abbreviations() {
        let logic = load_logic();
        let scope = NameScope {
            consts: logic.consts.clone(),
            const_names: logic.const_names.clone(),
        };
        let props = [PropToCheck {
            ast: parse_prop("((S \\cup T)~=(T \\cap S))").unwrap(),
            fixed: Rc::new(HashSet::new()),
        }];
        assert_eq!(
            show(&check_props(&scope, &props).unwrap()[0]),
            show(
                &check_props(
                    &scope,
                    &[PropToCheck {
                        ast: parse_prop("S \\<union> T \\<noteq> T \\<inter> S").unwrap(),
                        fixed: Rc::new(HashSet::new()),
                    }]
                )
                .unwrap()[0]
            )
        );
    }

    #[test]
    fn rejects_what_isar_rejects() {
        for text in [
            "proof (rule zenon_nnpp) show FALSE by auto",
            "proof .. show FALSE by auto qed",
            "proof - show FALSE by (auto qed",
            "proof - show FALSE qed",
            "proof - have FALSE by auto qed qed",
        ] {
            assert!(
                matches!(parse_proof(text), Err(Error::Isabelle(..))),
                "{text}"
            );
        }
    }
}
