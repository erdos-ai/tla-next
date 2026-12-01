//! Reads the structured Isar proofs tlapm hands Isabelle, after the outer syntax of Isabelle2025's
//! Pure/Isar/isar_syntax.ML (the commands `proof`, `qed`, `next`, `assume`, `have`, `show`,
//! `thus`, `let`, `using`, `by`, `.` and `sorry`, and the `is` patterns of a statement), as far as
//! Zenon's Isar output (`lltoisar.ml`) and tlapm's checking theory (`Isabelle.thy_write`) use it.
//!
//! ```text
//!   proof METHOD | proof -
//!     STEP ... [next STEP ...] ...
//!   qed
//!
//!   STEP = assume [NAME:] "prop" [(is "pat" ...)] ["prop" ...]
//!        | have|show|thus [NAME:] "prop" [(is "pat" ...)] [using NAME ...] PROOF
//!        | let ?NAME = "term"
//!        | sorry
//!        | ML_command CARTOUCHE
//!   PROOF = by METHOD [METHOD] | . | sorry | proof ... qed
//! ```
//!
//! A method stays outer tokens, which `method::parse_proof_text` reads.
//!
//! ```text
//!   theory NAME imports ... begin
//!   ML_command CARTOUCHE
//!   consts "name" :: type ...
//!   lemma NAME: fixes ... assumes NAME: "prop" ... shows "prop" (is "PROP ?NAME")
//!   proof - ML_command CARTOUCHE show "PROP ?NAME" [using assms] PROOF ML_command CARTOUCHE qed
//!   ...
//!   end
//! ```

use crate::error::Res;
use crate::isar::theory::{
    OuterParser, OuterToken, OuterTokenKind, StatementElement, TheoryConst, tokenize,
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
    pub name: String,
    pub attributes: Vec<OuterToken>,
}

/// How a claim is proved.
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    Have,
    Show,
    /// `then show`: the previous fact is used.
    Thus,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Assume {
        name: Option<String>,
        props: Vec<StatedProp>,
    },
    Claim {
        kind: ClaimKind,
        name: Option<String>,
        props: Vec<StatedProp>,
        using: Vec<FactRef>,
        proof: Proof,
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
    pub shows: StatedProp,
    pub proof: Proof,
}

/// The theory `Isabelle.thy_header` and `thy_write` write for a module's proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckingTheory {
    pub name: String,
    pub imports: Vec<String>,
    pub consts: Vec<TheoryConst>,
    pub lemmas: Vec<CheckingLemma>,
}

/// The words that start or end a step: never a fact's name or a method of their own.
const PROOF_KEYWORDS: [&str; 18] = [
    // The outer lexer reads `.` as a word, for names such as `Nat.induct`.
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
    "lemma",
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
        token.kind == OuterTokenKind::Word && PROOF_KEYWORDS.contains(&token.text.as_str())
    })
}

/// A fact's or a step's name: a word that is no keyword.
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

/// A fact's name, then its attributes if `[` follows.
fn fact_ref(parser: &mut OuterParser) -> Res<FactRef> {
    let name = fact_name(parser)?;
    let mut attributes = Vec::new();
    if is_symbol(parser, "[") {
        parser.position += 1;
        let mut depth = 1;
        loop {
            let Some(token) = parser.peek() else {
                return Err(parser.syntax_error());
            };
            if token.kind == OuterTokenKind::Symbol {
                match token.text.as_str() {
                    "[" => depth += 1,
                    "]" => depth -= 1,
                    _ => {}
                }
            }
            parser.position += 1;
            if depth == 0 {
                break;
            }
            attributes.push(parser.tokens[parser.position - 1].clone());
        }
    }
    Ok(FactRef { name, attributes })
}

/// Method.parse: a name, or a parenthesized method text, then its modifiers `?`, `+` and `[n]`.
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
    } else {
        fact_name(parser)?;
    }
    loop {
        if is_symbol(parser, "?") || is_symbol(parser, "+") {
            parser.position += 1;
        } else if is_symbol(parser, "[") {
            parser.position += 1;
            parser.name()?;
            parser.expect_symbol("]")?;
        } else {
            break;
        }
    }
    Ok(parser.tokens[start..parser.position].to_vec())
}

fn is_method_start(parser: &OuterParser) -> bool {
    is_symbol(parser, "(") || is_fact_name(parser)
}

/// `(is "pat" ...)`, when it follows.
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

fn stated_props(parser: &mut OuterParser) -> Res<Vec<StatedProp>> {
    let mut props = Vec::new();
    loop {
        // A proposition that is one name needs no quotes, as `show FALSE`.
        let prop = if is_fact_name(parser) {
            fact_name(parser)?
        } else {
            parser.string()?
        };
        props.push(StatedProp {
            prop,
            patterns: patterns(parser)?,
        });
        if parser.is_word("and") {
            parser.position += 1;
        } else if !parser.is_kind(OuterTokenKind::String) {
            return Ok(props);
        }
    }
}

/// `NAME:`, when it follows.
fn binding(parser: &mut OuterParser) -> Res<Option<String>> {
    let is_named = is_fact_name(parser)
        && parser
            .tokens
            .get(parser.position + 1)
            .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == ":");
    if !is_named {
        return Ok(None);
    }
    let name = fact_name(parser)?;
    parser.expect_symbol(":")?;
    Ok(Some(name))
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

/// `proof [METHOD] STEP ... [next STEP ...] qed`, from its `proof`.
pub(crate) fn proof_block(parser: &mut OuterParser) -> Res<ProofBlock> {
    parser.expect_word("proof")?;
    let initial = if is_symbol(parser, "-") {
        parser.position += 1;
        None
    } else if is_method_start(parser) {
        Some(method(parser)?)
    } else {
        // Isabelle's default method, `proof` alone, which tlapm never writes.
        return Err(parser.syntax_error());
    };
    let mut cases = vec![Vec::new()];
    loop {
        if parser.is_word("qed") {
            parser.position += 1;
            return Ok(ProofBlock { initial, cases });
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

fn step(parser: &mut OuterParser) -> Res<Step> {
    let Some(token) = parser.peek() else {
        return Err(parser.syntax_error());
    };
    if token.kind != OuterTokenKind::Word {
        return Err(parser.syntax_error());
    }
    match token.text.as_str() {
        "assume" => {
            parser.position += 1;
            let name = binding(parser)?;
            Ok(Step::Assume {
                name,
                props: stated_props(parser)?,
            })
        }
        "have" | "show" | "thus" => {
            let kind = match token.text.as_str() {
                "have" => ClaimKind::Have,
                "show" => ClaimKind::Show,
                _ => ClaimKind::Thus,
            };
            parser.position += 1;
            let name = binding(parser)?;
            let props = stated_props(parser)?;
            let mut using = Vec::new();
            if parser.is_word("using") {
                parser.position += 1;
                using.push(fact_ref(parser)?);
                while is_fact_name(parser) {
                    using.push(fact_ref(parser)?);
                }
            }
            Ok(Step::Claim {
                kind,
                name,
                props,
                using,
                proof: proof(parser)?,
            })
        }
        "let" => {
            parser.position += 1;
            parser.expect_symbol("?")?;
            let pattern = format!("?{}", fact_name(parser)?);
            parser.expect_symbol("=")?;
            Ok(Step::Let {
                pattern,
                term: parser.string()?,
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

/// The statement of a lemma, from its `lemma`, as `Isabelle.thy_write` writes it.
fn lemma(parser: &mut OuterParser) -> Res<CheckingLemma> {
    parser.expect_word("lemma")?;
    let name = parser.name()?;
    parser.expect_symbol(":")?;
    let mut elements = Vec::new();
    while parser.is_word("fixes") || parser.is_word("assumes") {
        if parser.is_word("fixes") {
            parser.position += 1;
            let mut names = vec![parser.name()?];
            while parser.is_name() {
                names.push(parser.name()?);
            }
            elements.push(StatementElement::Fixes { names });
        } else {
            parser.position += 1;
            let assumption = parser.name()?;
            parser.expect_symbol(":")?;
            elements.push(StatementElement::Assumes {
                name: assumption,
                prop: parser.string()?,
            });
        }
    }
    parser.expect_word("shows")?;
    let prop = parser.string()?;
    let shows = StatedProp {
        prop,
        patterns: patterns(parser)?,
    };
    Ok(CheckingLemma {
        name,
        elements,
        shows,
        proof: proof(parser)?,
    })
}

pub fn parse_checking_theory(text: &str) -> Res<CheckingTheory> {
    let mut parser = OuterParser {
        tokens: tokenize(text)?,
        position: 0,
    };
    parser.expect_word("theory")?;
    let name = parser.name()?;
    parser.expect_word("imports")?;
    let mut imports = Vec::new();
    while !parser.is_word("begin") {
        imports.push(parser.name()?);
    }
    parser.expect_word("begin")?;
    let mut consts = Vec::new();
    let mut lemmas = Vec::new();
    loop {
        if parser.is_word("ML_command") {
            parser.position += 1;
            cartouche(&mut parser)?;
        } else if parser.is_word("consts") {
            parser.position += 1;
            while parser.is_kind(OuterTokenKind::String) {
                let const_name = parser.string()?;
                parser.expect_symbol(":")?;
                parser.expect_symbol(":")?;
                consts.push(TheoryConst {
                    name: const_name,
                    ty: parser.name_or_string()?,
                });
            }
        } else if parser.is_word("lemma") {
            lemmas.push(lemma(&mut parser)?);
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
        consts,
        lemmas,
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

    /// Proofs Zenon found for TLAPS obligations, as tlapm hands them to Isabelle
    /// (`tests/fixtures/zenon/proved`).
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

    /// How many of each command a proof holds.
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
                Step::Assume { .. } => counts.assume += 1,
                Step::Claim { proof, .. } => {
                    counts.claim += 1;
                    count_proof(proof, counts);
                }
                Step::Let { .. } => counts.let_ += 1,
                Step::Sorry => counts.sorry += 1,
                Step::MlCommand(_) => {}
            }
        }
    }

    /// The commands of a proof as its words count them, outside its strings and comments.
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
                // `.` ends a claim only after its proposition, never inside a method.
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
        assert_eq!(theory.consts.len(), 8);
        let [lemma] = &theory.lemmas[..] else {
            panic!("one lemma");
        };
        assert_eq!(lemma.name, "ob'1");
        assert_eq!(
            lemma.elements,
            [
                StatementElement::Fixes {
                    names: vec!["a_CONSTANTunde_Sunde_a".into()]
                },
                StatementElement::Fixes {
                    names: vec!["a_CONSTANTunde_Tunde_a".into()]
                },
            ]
        );
        assert_eq!(lemma.shows.patterns, ["PROP ?ob'1"]);
        let Proof::Block(ProofBlock {
            initial: None,
            cases,
        }) = &lemma.proof
        else {
            panic!("proof -");
        };
        let [
            Step::MlCommand(enter),
            Step::Claim {
                kind: ClaimKind::Show,
                name: None,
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
        assert_eq!(
            zenon.initial.as_deref().map(method_text).as_deref(),
            Some("( rule zenon_nnpp )")
        );
        let [Step::Assume { name, props }, ..] = &zenon.cases[0][..] else {
            panic!("the negated goal first");
        };
        assert_eq!(name.as_deref(), Some("z_Ha"));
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
                name: Some("z_Ha".into()),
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
            name: None,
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
                Step::Let { term, .. } => props.push(term),
                Step::Sorry | Step::MlCommand(_) => {}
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

    /// Zenon's `\\cup` and `\\cap` are abbreviations of Zenon.thy, which checking unfolds.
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
            "proof show FALSE by auto qed",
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
