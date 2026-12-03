//! Reads the outer syntax of the theories tlapm writes (Isabelle.thy_temp in isabelle.ml): the
//! header, the constants it declares, and one lemma with its proof.
//!
//! ```text
//!   theory NAME imports Constant Zenon begin
//!   consts "name" :: type ...
//!   lemma NAME: fixes ... assumes NAME: "prop" ... shows "prop" (is "PROP ?NAME")
//!   proof - show "PROP ?NAME" [using assms] by METHOD [METHOD] qed
//!   end
//! ```

use super::structured::{Proof, TheoryCommand, parse_checking_theory};
use crate::error::{Error, Res, error_exn};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuterTokenKind {
    Word,
    Var,
    String,
    Symbol,
    /// The text between `\<open>` and `\<close>`, nested cartouches included.
    Cartouche,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterToken {
    pub kind: OuterTokenKind,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatementElement {
    Fixes {
        names: Vec<String>,
        ty: Option<String>,
    },
    Assumes {
        name: String,
        props: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryConst {
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TheoryText {
    pub name: String,
    pub consts: Vec<TheoryConst>,
    pub elements: Vec<StatementElement>,
    pub shows: String,
    pub is_using_assms: bool,
    /// The method of by, then the terminal method if there is one, as outer tokens.
    pub method: Vec<OuterToken>,
}

pub(super) fn checked_binding(name: String) -> Res<String> {
    if matches!(name.as_str(), "" | "??" | "__") || name.contains(['.', '"']) {
        return Err(error_exn(format!("Bad name binding: {name}")));
    }
    Ok(name)
}

pub(crate) fn is_js_whitespace(char: char) -> bool {
    matches!(
        char,
        '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' ' | '\u{a0}' | '\u{1680}' | '\u{2000}'
            ..='\u{200a}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202f}'
                | '\u{205f}'
                | '\u{3000}'
                | '\u{feff}'
    )
}

fn is_word_char(char: char) -> bool {
    char.is_ascii_alphanumeric() || matches!(char, '_' | '\'' | '.')
}

fn char_at(text: &str, position: usize) -> Option<char> {
    text.get(position..).and_then(|rest| rest.chars().next())
}

/// Outer strings unescape \" and \\; symbols such as \<in> stay as they are.
fn read_string(text: &str, start: usize) -> Res<(String, usize)> {
    let bytes = text.as_bytes();
    let mut result = String::new();
    let mut position = start + 1;
    while position < bytes.len() && bytes[position] != b'"' {
        if bytes[position] == b'\\' && matches!(bytes.get(position + 1), Some(b'"' | b'\\')) {
            result.push(char::from(bytes[position + 1]));
            position += 2;
        } else {
            let char = char_at(text, position).unwrap_or_default();
            result.push(char);
            position += char.len_utf8();
        }
    }
    if position >= bytes.len() {
        return Err(error_exn("Outer lexical error: unterminated string"));
    }
    Ok((result, position + 1))
}

fn skip_comment(text: &str, start: usize) -> Res<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0;
    let mut position = start;
    loop {
        if bytes[position..].starts_with(b"(*") {
            depth += 1;
            position += 2;
        } else if bytes[position..].starts_with(b"*)") {
            depth -= 1;
            position += 2;
        } else if position >= bytes.len() {
            return Err(error_exn("Outer lexical error: unterminated comment"));
        } else {
            position += 1;
        }
        if depth <= 0 {
            return Ok(position);
        }
    }
}

fn read_cartouche(text: &str, start: usize) -> Res<(String, usize)> {
    const OPEN: &str = "\\<open>";
    const CLOSE: &str = "\\<close>";
    let mut depth = 0;
    let mut position = start;
    while position < text.len() {
        if text[position..].starts_with(OPEN) {
            depth += 1;
            position += OPEN.len();
        } else if text[position..].starts_with(CLOSE) {
            depth -= 1;
            position += CLOSE.len();
            if depth == 0 {
                let body = &text[start + OPEN.len()..position - CLOSE.len()];
                return Ok((body.to_string(), position));
            }
        } else {
            position += char_at(text, position).map_or(1, char::len_utf8);
        }
    }
    Err(error_exn("Outer lexical error: unterminated cartouche"))
}

pub(crate) fn tokenize(text: &str) -> Res<Vec<OuterToken>> {
    let mut tokens = Vec::new();
    let mut position = 0;
    while let Some(char) = char_at(text, position) {
        if is_js_whitespace(char) {
            position += char.len_utf8();
        } else if text[position..].starts_with("(*") {
            position = skip_comment(text, position)?;
        } else if text[position..].starts_with("\\<open>") {
            let (cartouche, end) = read_cartouche(text, position)?;
            tokens.push(OuterToken {
                kind: OuterTokenKind::Cartouche,
                text: cartouche,
            });
            position = end;
        } else if char == '"' {
            let (string, end) = read_string(text, position)?;
            tokens.push(OuterToken {
                kind: OuterTokenKind::String,
                text: string,
            });
            position = end;
        } else if char == '?'
            && (text
                .as_bytes()
                .get(position + 1)
                .is_some_and(u8::is_ascii_alphabetic)
                || (text.as_bytes().get(position + 1) == Some(&b'\'')
                    && text
                        .as_bytes()
                        .get(position + 2)
                        .is_some_and(u8::is_ascii_alphabetic)))
        {
            let (_, _, end) = super::inner_syntax::scan_var(text, position + 1);
            tokens.push(OuterToken {
                kind: OuterTokenKind::Var,
                text: text[position..end].to_string(),
            });
            position = end;
        } else if is_word_char(char) {
            let end = text[position..]
                .find(|char| !is_word_char(char))
                .map_or(text.len(), |offset| position + offset);
            tokens.push(OuterToken {
                kind: OuterTokenKind::Word,
                text: text[position..end].to_string(),
            });
            position = end;
        } else {
            tokens.push(OuterToken {
                kind: OuterTokenKind::Symbol,
                text: char.to_string(),
            });
            position += char.len_utf8();
        }
    }
    Ok(tokens)
}

const KEYWORDS: [&str; 11] = [
    "fixes", "assumes", "shows", "lemma", "proof", "show", "using", "by", "qed", "end", "consts",
];

pub(crate) struct OuterParser {
    pub(crate) tokens: Vec<OuterToken>,
    pub(crate) position: usize,
}

impl OuterParser {
    pub(crate) fn peek(&self) -> Option<&OuterToken> {
        self.tokens.get(self.position)
    }

    pub(crate) fn is_kind(&self, kind: OuterTokenKind) -> bool {
        self.peek().is_some_and(|token| token.kind == kind)
    }

    pub(crate) fn is_word(&self, word: &str) -> bool {
        self.peek()
            .is_some_and(|token| token.kind == OuterTokenKind::Word && token.text == word)
    }

    pub(crate) fn syntax_error(&self) -> Error {
        error_exn(format!(
            "Outer syntax error at: {}",
            self.peek()
                .map_or("end of input", |token| token.text.as_str())
        ))
    }

    pub(crate) fn expect_word(&mut self, word: &str) -> Res<()> {
        if !self.is_word(word) {
            return Err(self.syntax_error());
        }
        self.position += 1;
        Ok(())
    }

    pub(crate) fn expect_symbol(&mut self, symbol: &str) -> Res<()> {
        if !self
            .peek()
            .is_some_and(|token| token.kind == OuterTokenKind::Symbol && token.text == symbol)
        {
            return Err(self.syntax_error());
        }
        self.position += 1;
        Ok(())
    }

    pub(crate) fn is_name(&self) -> bool {
        self.peek().is_some_and(|token| {
            token.kind == OuterTokenKind::Word && !KEYWORDS.contains(&token.text.as_str())
        })
    }

    pub(crate) fn name(&mut self) -> Res<String> {
        if !self.is_name() {
            return Err(self.syntax_error());
        }
        self.position += 1;
        Ok(self.tokens[self.position - 1].text.clone())
    }

    pub(super) fn const_declarations(&mut self) -> Res<Vec<TheoryConst>> {
        self.expect_word("consts")?;
        let mut consts = Vec::new();
        loop {
            let name = checked_binding(self.name_or_string()?)?;
            self.expect_symbol(":")?;
            self.expect_symbol(":")?;
            consts.push(TheoryConst {
                name,
                ty: self.name_or_string()?,
            });
            if !self.is_kind(OuterTokenKind::String)
                && !(self.is_name()
                    && self
                        .tokens
                        .get(self.position + 1)
                        .is_some_and(|t| t.kind == OuterTokenKind::Symbol && t.text == ":"))
            {
                break;
            }
        }
        Ok(consts)
    }

    pub(crate) fn string(&mut self) -> Res<String> {
        if !self.is_kind(OuterTokenKind::String) {
            return Err(self.syntax_error());
        }
        self.position += 1;
        Ok(self.tokens[self.position - 1].text.clone())
    }

    pub(crate) fn name_or_string(&mut self) -> Res<String> {
        if self.is_kind(OuterTokenKind::String) {
            self.string()
        } else {
            self.name()
        }
    }
}

/// The flat goal format of `Isabelle.thy_temp`. Use `structured::parse_checking_theory`
/// for a module with declarations, multiple lemmas or nested proof blocks.
pub fn parse_theory(text: &str) -> Res<TheoryText> {
    let error = match parse_tlapm_goal(text) {
        Ok(goal) => return Ok(goal),
        Err(error) => error,
    };
    let theory = parse_checking_theory(text).map_err(|_| error.clone())?;
    let mut commands = theory.commands;
    let Some(TheoryCommand::Lemma(lemma)) = commands.pop() else {
        return Err(error);
    };
    let mut consts = Vec::new();
    for command in commands {
        let TheoryCommand::Consts(group) = command else {
            return Err(flat_goal_required());
        };
        consts.extend(group);
    }
    let (using, initial, terminal) = match &lemma.proof {
        Proof::By { initial, terminal } => (
            lemma.using.as_slice(),
            initial.as_slice(),
            terminal.as_deref(),
        ),
        Proof::Block(_) if lemma.using.is_empty() && matches!(error, Error::Unsupported(_)) => {
            lemma.direct_show()?.ok_or_else(flat_goal_required)?
        }
        _ => return Err(error),
    };
    let is_using_assms = match using {
        [] => false,
        [fact] if *fact == super::structured::FactRef::from("assms") => true,
        _ => return Err(error),
    };
    let [shows] = lemma.shows.as_slice() else {
        return Err(flat_goal_required());
    };
    let mut method = initial.to_vec();
    if let Some(terminal) = terminal {
        method.extend_from_slice(terminal);
    }
    Ok(TheoryText {
        name: theory.name,
        consts,
        elements: lemma.elements,
        shows: shows.prop.clone(),
        is_using_assms,
        method,
    })
}

pub(super) fn is_whole_goal(patterns: &[String], shown: &str) -> bool {
    use super::inner_syntax::{Ast, parse_prop};
    patterns.iter().any(|pattern| pattern == shown) && parse_prop(shown).is_ok_and(|ast| {
        matches!(&*ast, Ast::Var { name, index } if *index != 0 || !matches!(name.as_ref(), "thesis" | "this" | "dddot"))
    })
}

fn flat_goal_required() -> Error {
    Error::Unsupported("a flat Isabelle goal with one lemma and one by proof".into())
}

fn parse_tlapm_goal(text: &str) -> Res<TheoryText> {
    let mut parser = OuterParser {
        tokens: tokenize(text)?,
        position: 0,
    };
    if parser.is_name() && !parser.is_word("theory") {
        return Err(flat_goal_required());
    }
    parser.expect_word("theory")?;
    let theory_name = parser.name()?;
    parser.expect_word("imports")?;
    while !parser.is_word("begin") {
        parser.name()?;
    }
    parser.expect_word("begin")?;
    let mut consts = Vec::new();
    while parser.is_word("consts") {
        if parser
            .tokens
            .get(parser.position + 1)
            .is_some_and(|t| t.kind == OuterTokenKind::Word && t.text == "lemma")
        {
            parser.position += 1;
        } else {
            consts.extend(parser.const_declarations()?);
        }
    }
    if parser.is_name() {
        return Err(flat_goal_required());
    }
    parser.expect_word("lemma")?;
    checked_binding(parser.name()?)?;
    parser.expect_symbol(":")?;
    let mut elements = Vec::new();
    while parser.is_word("fixes") || parser.is_word("assumes") {
        if parser.is_word("fixes") {
            parser.position += 1;
            let mut names = vec![checked_binding(parser.name()?)?];
            while parser.is_name() {
                names.push(checked_binding(parser.name()?)?);
            }
            elements.push(StatementElement::Fixes { names, ty: None });
        } else {
            parser.position += 1;
            let assumption = checked_binding(parser.name()?)?;
            parser.expect_symbol(":")?;
            elements.push(StatementElement::Assumes {
                name: assumption,
                props: vec![parser.string()?],
            });
        }
    }
    parser.expect_word("shows")?;
    let shows = parser.string()?;
    parser.expect_symbol("(")?;
    parser.expect_word("is")?;
    let pattern = parser.string()?;
    parser.expect_symbol(")")?;
    parser.expect_word("proof")?;
    parser.expect_symbol("-")?;
    if parser.is_word("ML_command") {
        return Err(flat_goal_required());
    }
    parser.expect_word("show")?;
    let shown = parser.string()?;
    if shown != shows && !is_whole_goal(std::slice::from_ref(&pattern), &shown) {
        return Err(flat_goal_required());
    }
    let is_using_assms = parser.is_word("using");
    if is_using_assms {
        parser.position += 1;
        parser.expect_word("assms")?;
    }
    if parser.is_word("proof") {
        return Err(flat_goal_required());
    }
    parser.expect_word("by")?;
    let method_start = parser.position;
    while parser.position < parser.tokens.len() && !parser.is_word("qed") {
        if super::structured::is_command(&parser) {
            return Err(flat_goal_required());
        }
        parser.position += 1;
    }
    let method = parser.tokens[method_start..parser.position].to_vec();
    parser.expect_word("qed")?;
    if parser.is_word("lemma") {
        return Err(flat_goal_required());
    }
    parser.expect_word("end")?;
    if parser.position != parser.tokens.len() {
        return Err(parser.syntax_error());
    }
    Ok(TheoryText {
        name: theory_name,
        consts,
        elements,
        shows,
        is_using_assms,
        method,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isar::inner_syntax::{Ast, parse_prop, parse_type};
    use crate::pure::term::{Typ, TypNode};

    macro_rules! fixtures {
        ($($name:literal),* $(,)?) => {
            [$((
                $name,
                include_str!(concat!("../../../../../../tests/fixtures/isabelle/", $name, ".thy")),
                include_str!(concat!("../../testdata/isar/", $name, ".dump")),
            )),*]
        };
    }

    fn escape(text: &str) -> String {
        text.replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('\t', "\\t")
            .replace('\r', "\\r")
    }

    fn unescape(text: &str) -> String {
        let mut result = String::new();
        let mut chars = text.chars();
        while let Some(char) = chars.next() {
            result.push(if char == '\\' {
                match chars.next() {
                    Some('n') => '\n',
                    Some('t') => '\t',
                    Some('r') => '\r',
                    Some(other) => other,
                    None => panic!("escape at end of {text}"),
                }
            } else {
                char
            });
        }
        result
    }

    fn render_typ(ty: &Typ) -> String {
        match &**ty {
            TypNode::Type { name, args, .. } if &**name == "fun" => {
                format!("({} => {})", render_typ(&args[0]), render_typ(&args[1]))
            }
            TypNode::Type { name, args, .. } if args.is_empty() => name.to_string(),
            TypNode::Type { name, args, .. } => format!(
                "{name}({})",
                args.iter().map(render_typ).collect::<Vec<_>>().join(", ")
            ),
            TypNode::TFree { .. } => "?TFree".to_string(),
            TypNode::TVar { .. } => "?TVar".to_string(),
        }
    }

    fn render_ast(ast: &Ast) -> String {
        match ast {
            Ast::Name(name) => name.to_string(),
            Ast::Const(name) => format!("'{name}"),
            Ast::App { fun, arg } => format!("({} {})", render_ast(fun), render_ast(arg)),
            Ast::Abs { name, ty, body } => format!(
                "(%{name}{}. {})",
                ty.as_ref()
                    .map_or(String::new(), |ty| format!("::{}", render_typ(ty))),
                render_ast(body)
            ),
            Ast::Var { name, index } => crate::isar::inner_syntax::var_text(name, *index),
            Ast::Dummy => "_".to_string(),
            Ast::Constrain { term, ty } => {
                format!("({} :: {})", render_ast(term), render_typ(ty))
            }
        }
    }

    fn attempt(result: Res<String>) -> String {
        match result {
            Ok(text) => text,
            Err(Error::Isabelle(exception, message)) => format!("{}: {message}", exception.name()),
            Err(error) => panic!("unexpected {error:?}"),
        }
    }

    fn dump_theory(text: &str) -> Res<String> {
        let theory = parse_theory(text)?;
        let mut lines = vec![format!("theory {}", theory.name)];
        for constant in &theory.consts {
            lines.push(format!(
                "const {} :: {} = {}",
                escape(&constant.name),
                escape(&constant.ty),
                attempt(parse_type(&constant.ty).map(|ty| render_typ(&ty)))
            ));
        }
        for element in &theory.elements {
            match element {
                StatementElement::Fixes { names, .. } => {
                    lines.push(format!("fixes {}", names.join(" ")))
                }
                StatementElement::Assumes { name, props } => {
                    for prop in props {
                        lines.push(format!("assumes {name}: {}", escape(prop)));
                        lines.push(format!(
                            "  = {}",
                            attempt(parse_prop(prop).map(|ast| render_ast(&ast)))
                        ));
                    }
                }
            }
        }
        lines.push(format!("shows {}", escape(&theory.shows)));
        lines.push(format!(
            "  = {}",
            attempt(parse_prop(&theory.shows).map(|ast| render_ast(&ast)))
        ));
        lines.push(format!("using assms {}", theory.is_using_assms));
        lines.push(format!(
            "method {}",
            theory
                .method
                .iter()
                .map(|token| {
                    let kind = match token.kind {
                        OuterTokenKind::Word => "word",
                        OuterTokenKind::Var => "var",
                        OuterTokenKind::String => "string",
                        OuterTokenKind::Symbol => "symbol",
                        OuterTokenKind::Cartouche => "cartouche",
                    };
                    format!("{kind}:{}", escape(&token.text))
                })
                .collect::<Vec<_>>()
                .join(" ")
        ));
        Ok(format!("{}\n", lines.join("\n")))
    }

    #[test]
    fn parses_the_fixtures_as_the_typescript_does() {
        for (name, text, expected) in fixtures![
            "AllocatorImplementation_proof-127",
            "AllocatorImplementation_proof-33",
            "AtomicBakeryWithoutSMT-465",
            "AtomicBakeryWithoutSMT-6",
            "FiniteSetTheorems_proofs-453",
            "Level_test-1",
            "NaturalsInduction_proofs-1",
            "Paxos-109",
            "Sets-183",
            "TLAPS-2",
            "constantfcn_test-1",
            "function_except_tuple_soundness_gh201_test-1",
        ] {
            assert_eq!(attempt(dump_theory(text)), expected, "{name}");
        }
    }

    #[test]
    fn parses_the_cases_as_the_typescript_does() {
        let mut cases: Vec<(&str, String, Vec<&str>)> = Vec::new();
        for line in include_str!("../../testdata/isar/cases.txt").lines() {
            match line.split_once('\t') {
                Some((kind @ ("theory" | "prop" | "type"), input)) => {
                    cases.push((kind, unescape(input), Vec::new()));
                }
                _ => cases.last_mut().expect("a case").2.push(line),
            }
        }
        assert!(cases.len() > 100);
        for (kind, input, expected) in cases {
            let actual = attempt(match kind {
                "theory" => dump_theory(&input).map(|dump| dump.trim_end().replace('\n', "\n  ")),
                "prop" => parse_prop(&input).map(|ast| render_ast(&ast)),
                _ => parse_type(&input).map(|ty| render_typ(&ty)),
            });
            assert_eq!(actual, expected.join("\n"), "{kind} {input:?}");
        }
    }

    #[test]
    fn reads_a_character_beyond_the_basic_plane_as_one_symbol() {
        let theory = parse_theory(
            "theory T imports Constant begin lemma L: shows \"x\" (is \"PROP ?G\") proof - show \
             \"PROP ?G\" by auto \u{1F600} qed end",
        )
        .unwrap();
        assert_eq!(theory.method[1].kind, OuterTokenKind::Symbol);
        assert_eq!(theory.method[1].text, "\u{1F600}");
    }

    #[test]
    fn projects_only_single_method_goals() {
        let checked = r#"theory T imports Constant Zenon begin
            ML_command \<open>writeln ("*** TLAPS PARSED\n");\<close>
            theorem a: fixes P :: c assumes "P" shows P using assms by assumption end"#;
        let theory = parse_theory(checked).unwrap();
        assert!(theory.is_using_assms);
        assert_eq!(theory.method[0].text, "assumption");
        let block = r#"theory T imports Constant Zenon begin lemma a: shows "TRUE" (is "PROP ?G")
            proof - ML_command \<open>writeln "*** TLAPS ENTER 1";\<close>
            show "PROP ?G" by auto ML_command \<open>writeln "*** TLAPS EXIT 1";\<close> qed end"#;
        assert_eq!(parse_theory(block).unwrap().method[0].text, "auto");
        for text in [
            checked.replace("using assms", "using other"),
            checked.replace("using assms", "using assms(1)"),
            checked.replace("using assms", r"using \<open>assms\<close>"),
            checked.replace("theorem a:", "lemmas r = refl theorem a:"),
            block.replace(r#"show "PROP ?G""#, r#"show "FALSE""#),
            block.replace("by auto", r#"by auto have bad: "FALSE" by auto"#),
            block.replace(r#"writeln "*** TLAPS EXIT 1";"#, r#"error "failure""#),
        ] {
            assert!(parse_theory(&text).is_err(), "{text}");
        }
    }

    #[test]
    fn reports_a_symbol_without_its_closing_bracket() {
        assert_eq!(
            attempt(parse_prop("a = \\<foo b").map(|ast| render_ast(&ast))),
            "ERROR: Inner lexical error at: \\<foo b"
        );
        assert_eq!(
            attempt(parse_prop("\\<f\u{1F600}").map(|ast| render_ast(&ast))),
            "ERROR: Inner lexical error at: \\<f\u{1F600}"
        );
    }
}
