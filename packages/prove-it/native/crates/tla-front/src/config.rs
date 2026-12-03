//! TLC's model configuration: a port of TLC's `ModelConfig.parse`,
//! which reads its tokens with SANY's lexer and takes any token where it expects a name or a
//! value. Columns count UTF-16 code units, as in TypeScript.

use crate::TlcVersion;
use crate::lexer::{is_js_whitespace, match_based_number, match_operator, match_unicode_token};

#[derive(Clone, Debug, PartialEq)]
pub enum ConfigValue {
    Number(f64),
    String(String),
    Boolean(bool),
    ModelValue(String),
    Set(Vec<ConfigValue>),
    /// A record the constant evaluator builds, its fields in TLC's order of their names. A
    /// configuration has none.
    Record(Vec<(String, ConfigValue)>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct ConstantAssignment {
    pub name: String,
    pub value: ConfigValue,
    pub args: Option<Vec<ConfigValue>>,
    pub module: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Substitution {
    pub name: String,
    pub target: String,
    pub module: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ModelConfig {
    pub init: Option<String>,
    pub next: Option<String>,
    pub specification: Option<String>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub constants: Vec<ConstantAssignment>,
    pub substitutions: Vec<Substitution>,
    pub check_deadlock: bool,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    pub alias: Option<String>,
    pub postconditions: Vec<String>,
    pub possible: Vec<String>,
    pub periodic: Option<String>,
    pub rl_reward: Option<String>,
    /// Each entry of the CONSTANT sections as TLC keeps it (`getRawConstants`): its tokens' text,
    /// one space apart.
    pub raw_constants: Vec<String>,
}

impl ModelConfig {
    pub(crate) fn clear_constants(&mut self) {
        let mut values = PendingValues::default();
        for assignment in self.constants.drain(..) {
            if let Some(mut args) = assignment.args {
                values.0.append(&mut args);
            }
            values.0.push(assignment.value);
        }
    }

    /// The model values in the order TLC makes them as it parses the configuration
    /// (`ModelValue.make` in `ModelConfig.parse`): each constant's arguments, then its value.
    pub fn get_model_values(&self) -> Vec<&str> {
        fn collect<'c>(value: &'c ConfigValue, names: &mut Vec<&'c str>) {
            match value {
                ConfigValue::ModelValue(name) if !names.contains(&name.as_str()) => {
                    names.push(name)
                }
                ConfigValue::Set(values) => values.iter().for_each(|value| collect(value, names)),
                _ => {}
            }
        }
        let mut names = Vec::new();
        for constant in &self.constants {
            constant
                .args
                .iter()
                .flatten()
                .for_each(|value| collect(value, &mut names));
            collect(&constant.value, &mut names);
        }
        names
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigError {
    pub message: String,
    /// Why the front end can't word TLC's error here, where it can't.
    pub unworded: Option<&'static str>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Word,
    Number,
    String,
    End,
    Error,
}

/// The npm parser exposes string contents and JS numbers.
/// The checker uses SANY token images and TLC's integer and model-value limits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dialect {
    Tlc,
    Library,
}

impl Dialect {
    fn token_image(self, kind: Kind, text: String) -> String {
        if self == Self::Tlc && kind == Kind::String {
            format!("\"{text}\"")
        } else {
            text
        }
    }
}

struct ConfigToken {
    kind: Kind,
    text: String,
    line: u32,
}

const SHARED_KEYWORDS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "CHECK_DEADLOCK",
];

const MASTER_KEYWORDS: &[&str] = &[
    "ALIAS",
    "POSTCONDITION",
    "POSTCONDITIONS",
    "_POSSIBLE",
    "_PERIODIC",
    "_RL_REWARD",
];

/// TLC 1.7.4 reads a TYPE and a TYPE_CONSTRAINT, which it doesn't check, and none of the keywords
/// that came after it.
const TYPE_KEYWORDS: &[&str] = &["TYPE", "TYPE_CONSTRAINT"];

fn is_keyword(word: &str, version: TlcVersion) -> bool {
    SHARED_KEYWORDS.contains(&word)
        || match version {
            TlcVersion::Master => MASTER_KEYWORDS.contains(&word),
            TlcVersion::V1_7_4 => TYPE_KEYWORDS.contains(&word),
        }
}

/// JavaCC's `TokenMgrError.addEscapes`, which escapes the characters of a lexical error's
/// message, a UTF-16 code unit at a time.
pub fn escape_lexeme(text: &str) -> String {
    let mut escaped = String::new();
    for unit in crate::utf16::to_units(text) {
        match unit {
            0 => {}
            0x08 => escaped.push_str("\\b"),
            0x09 => escaped.push_str("\\t"),
            0x0a => escaped.push_str("\\n"),
            0x0c => escaped.push_str("\\f"),
            0x0d => escaped.push_str("\\r"),
            0x22 => escaped.push_str("\\\""),
            0x27 => escaped.push_str("\\'"),
            0x5c => escaped.push_str("\\\\"),
            0x01..=0x1f | 0x7f.. => escaped.push_str(&format!("\\u{unit:04x}")),
            _ => escaped.push(char::from(unit as u8)),
        }
    }
    escaped
}

/// `TokenMgrError.LexicalError`: the character (a UTF-16 code unit) the lexer stopped at, or the
/// end of the file, and the characters of the token it had read.
pub fn format_lexical_error(line: u32, column: u32, character: Option<u16>, after: &str) -> String {
    let encountered = match character {
        None => "<EOF> ".to_string(),
        Some(unit) => {
            let text = String::from_utf16_lossy(&[unit]);
            let escaped = if (0xd800..0xe000).contains(&unit) {
                format!("\\u{unit:04x}")
            } else {
                escape_lexeme(&text)
            };
            format!("\"{escaped}\" ({unit}), ")
        }
    };
    format!(
        "Lexical error at line {line}, column {column}.  Encountered: {encountered}after : \"{}\"",
        escape_lexeme(after)
    )
}

struct Tokenizer<'a> {
    dialect: Dialect,
    uses_sany_lexer: bool,
    source: &'a str,
    index: usize,
    line: u32,
    line_start: usize,
    tokens: Vec<ConfigToken>,
}

impl Tokenizer<'_> {
    fn skip(&mut self, length: usize) {
        let text = &self.source[self.index..self.index + length];
        for (offset, newline) in text.match_indices(['\r', '\n']) {
            let end = self.index + offset + 1;
            if newline == "\n" || (self.uses_sany_lexer && !self.source[end..].starts_with('\n')) {
                self.line += 1;
                self.line_start = end;
            }
        }
        self.index += length;
    }

    fn push(&mut self, kind: Kind, text: String, line: u32) {
        self.tokens.push(ConfigToken { kind, text, line });
    }

    fn lexical_error(&mut self, after: &str) {
        let prefix = &self.source[self.line_start..self.index];
        let character = crate::utf16::first_unit(&self.source[self.index..]);
        let column = crate::utf16::to_units(prefix)
            .into_iter()
            .chain(character)
            .fold(0, |column, unit| {
                if self.uses_sany_lexer && unit == u16::from(b'\t') {
                    column + 8 - column % 8
                } else {
                    column + 1
                }
            });
        let text = format_lexical_error(self.line, column, character, after);
        self.push(Kind::Error, text, self.line);
    }

    /// TLC appends a newline to the file. JavaCC reports a token that the end of the input cuts
    /// off, that newline included, at the start of the line after it.
    fn end_of_input_error(&mut self, after: &str) {
        let text = format_lexical_error(self.line + 1, 0, None, after);
        self.push(Kind::Error, text, self.line);
    }

    fn match_string(&self, rest: &str) -> (usize, bool) {
        let mut chars = rest.char_indices().skip(1);
        while let Some((index, character)) = chars.next() {
            match character {
                '"' => return (index + 1, true),
                '\n' => return (index, false),
                '\r' if self.uses_sany_lexer => return (index, false),
                '\\' => match chars.next() {
                    Some((_, 'n' | 't' | 'r' | 'f' | '\\' | '"')) => {}
                    Some((at, _)) if self.uses_sany_lexer => return (at, false),
                    None if self.uses_sany_lexer => return (rest.len(), false),
                    None | Some((_, '\n')) => return (index, false),
                    Some(_) => {}
                },
                _ => {}
            }
        }
        (rest.len(), false)
    }

    fn run(mut self) -> Vec<ConfigToken> {
        while self.index < self.source.len() {
            let rest = &self.source[self.index..];
            let trimmed = if self.uses_sany_lexer {
                rest.trim_start_matches([' ', '\t', '\n', '\r'])
            } else {
                rest.trim_start_matches(is_js_whitespace)
            };
            if trimmed.len() < rest.len() {
                self.skip(rest.len() - trimmed.len());
                continue;
            }
            if rest.starts_with("\\*") {
                let end = if self.uses_sany_lexer {
                    rest.find(['\n', '\r'])
                } else {
                    rest.find('\n')
                };
                self.skip(end.unwrap_or(rest.len()));
                continue;
            }
            if rest.starts_with("(*") {
                if self.dialect == Dialect::Library {
                    let Some(end) = rest.find("*)") else {
                        self.skip(rest.len());
                        self.end_of_input_error("");
                        return self.tokens;
                    };
                    self.skip(end + 2);
                    continue;
                }
                let mut depth = 1;
                self.skip(2);
                while self.index < self.source.len() && depth > 0 {
                    let rest = &self.source[self.index..];
                    if rest.starts_with("(*") {
                        depth += 1;
                        self.skip(2);
                    } else if rest.starts_with("*)") {
                        depth -= 1;
                        self.skip(2);
                    } else {
                        self.skip(rest.chars().next().map_or(0, char::len_utf8));
                    }
                }
                if depth > 0 {
                    self.end_of_input_error("");
                    return self.tokens;
                }
                continue;
            }
            let line = self.line;
            let bytes = rest.as_bytes();
            let based = match_based_number(bytes, 0);
            if self.dialect == Dialect::Tlc && based > 0 {
                self.push(Kind::Number, rest[..based].to_string(), line);
                self.skip(based);
                continue;
            }
            let digits = bytes
                .iter()
                .take_while(|byte| byte.is_ascii_digit())
                .count();
            // `/^\d+(?![A-Za-z_])/` backs off a digit before a letter.
            let is_word_after = bytes
                .get(digits)
                .is_some_and(|byte| byte.is_ascii_alphabetic() || *byte == b'_');
            let number = if is_word_after {
                digits.saturating_sub(1)
            } else {
                digits
            };
            if number > 0 {
                self.push(Kind::Number, rest[..number].to_string(), line);
                self.skip(number);
                continue;
            }
            let word = bytes
                .iter()
                .take_while(|byte| byte.is_ascii_alphanumeric() || **byte == b'_')
                .count();
            if word > 0 {
                self.push(Kind::Word, rest[..word].to_string(), line);
                self.skip(word);
                continue;
            }
            if rest.starts_with('"') {
                let (length, is_closed) = self.match_string(rest);
                let text = &rest[..length];
                if !is_closed {
                    self.skip(length);
                    if self.index == self.source.len() {
                        self.end_of_input_error(&format!("{text}\n"));
                    } else {
                        self.lexical_error(text);
                    }
                    return self.tokens;
                }
                self.push(Kind::String, text[1..length - 1].to_string(), line);
                self.skip(length);
                continue;
            }
            // The npm lexer gives CFG punctuation precedence over longer TLA+ operators.
            const PUNCTUATION: &[&str] = &[
                "<-", "<<", ">>", "=", "{", "}", ",", "[", "]", "(", ")", "!",
            ];
            if self.dialect == Dialect::Library
                && let Some(symbol) = PUNCTUATION.iter().find(|symbol| rest.starts_with(**symbol))
            {
                self.push(Kind::Word, (*symbol).to_string(), line);
                self.skip(symbol.len());
                continue;
            }
            let operator = match_unicode_token(self.source, self.index)
                .map(|token| (token.to_string(), token.len()))
                .or_else(|| {
                    match_operator(self.source, self.index).map(|operator| {
                        let image = if self.dialect == Dialect::Library {
                            operator.text
                        } else {
                            &rest[..operator.length]
                        };
                        (image.to_string(), operator.length)
                    })
                });
            let Some((text, length)) = operator else {
                self.lexical_error("");
                return self.tokens;
            };
            self.push(Kind::Word, text, line);
            self.skip(length);
        }
        let line = self.line;
        self.push(Kind::End, String::new(), line);
        self.tokens
    }
}

fn syntax_error(line: u32, problem: &str) -> ConfigError {
    ConfigError {
        message: format!("TLC found an error in the configuration file at line {line}\n{problem}"),
        unworded: None,
    }
}

fn duplicate_keyword_error(line: u32, keyword: &str) -> ConfigError {
    syntax_error(line, &format!("The keyword {keyword} appeared twice."))
}

type Parsed<T> = Result<T, ConfigError>;

struct Parser {
    dialect: Dialect,
    tokens: Vec<ConfigToken>,
    has_lone_return: bool,
    index: usize,
    version: TlcVersion,
    config: ModelConfig,
    entry_start: Option<usize>,
    model_values: std::collections::HashSet<String>,
}

/// The most model values TLC makes, `Short.MAX_VALUE + 1`: `ModelValue`'s index is a short.
const MAX_MODEL_VALUES: usize = 32768;

/// The start of TLC's message for the model value past that limit, `EC.TLC_FEATURE_UNSUPPORTED`,
/// which TLC exits with as any general error.
pub const TOO_MANY_MODEL_VALUES: &str = "TLC supports at most 32768 model values, but model value ";

/// Dropping partially parsed values recursively can overflow the WebAssembly stack.
#[derive(Default)]
struct PendingValues(Vec<ConfigValue>);

impl PendingValues {
    fn take(&mut self) -> Vec<ConfigValue> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for PendingValues {
    fn drop(&mut self) {
        while let Some(value) = self.0.pop() {
            if let ConfigValue::Set(mut elements) = value {
                self.0.append(&mut elements);
            }
        }
    }
}

impl Drop for Parser {
    fn drop(&mut self) {
        self.config.clear_constants();
    }
}

impl Parser {
    fn advance(&mut self) -> Parsed<(Kind, String, u32)> {
        let token = &self.tokens[self.index.min(self.tokens.len() - 1)];
        self.index += 1;
        if token.kind == Kind::Error {
            return Err(ConfigError {
                message: format!(
                    "TLC found an error in the configuration file:\n{}",
                    token.text
                ),
                unworded: None,
            });
        }
        Ok((token.kind, token.text.clone(), token.line))
    }

    fn is_keyword(&self, word: &str) -> bool {
        is_keyword(word, self.version)
    }

    fn record_raw_constant(&mut self, start: usize) {
        let entry = self.tokens[start..self.index.min(self.tokens.len())]
            .iter()
            .map(|token| match token.kind {
                Kind::String => format!("\"{}\"", token.text),
                _ => token.text.clone(),
            })
            .collect::<Vec<_>>()
            .join(" ");
        self.config.raw_constants.push(entry);
    }

    fn parse_scalar(&mut self, token: (Kind, String, u32)) -> Parsed<ConfigValue> {
        let (kind, text, line) = token;
        if kind == Kind::Number {
            // `Integer.parseInt` throws on a number past TLC's integers, which TLC reports as
            // an exception it didn't expect.
            if self.dialect == Dialect::Tlc && text.parse::<i32>().is_err() {
                return Err(ConfigError {
                    message: format!(
                        "{}java.lang.NumberFormatException\n: For input string: \"{text}\"",
                        crate::errors::UNEXPECTED_HEAD
                    ),
                    unworded: None,
                });
            }
            return Ok(ConfigValue::Number(text.parse().unwrap_or(f64::NAN)));
        }
        // TLC reads a string's contents as written, and rejects a backslash in them.
        if self.dialect == Dialect::Tlc && kind == Kind::String && text.contains('\\') {
            return Err(ConfigError {
                message: format!(
                    "TLC found an error in the configuration file:\nescape sequences are not supported in strings at line {line}"
                ),
                unworded: get_unworded_string(&text, self.has_lone_return),
            });
        }
        if kind == Kind::String {
            return Ok(ConfigValue::String(text));
        }
        if text == "TRUE" || text == "FALSE" {
            return Ok(ConfigValue::Boolean(text == "TRUE"));
        }
        if kind != Kind::End {
            // `ModelValue.make` makes a value for a name it hasn't made one for, and its
            // constructor fails past the limit, as the configuration is read.
            if self.dialect == Dialect::Tlc && !self.model_values.contains(&text) {
                if self.model_values.len() >= MAX_MODEL_VALUES {
                    return Err(ConfigError {
                        message: format!("{TOO_MANY_MODEL_VALUES}{text} exceeds this limit."),
                        unworded: None,
                    });
                }
                self.model_values.insert(text.clone());
            }
            return Ok(ConfigValue::ModelValue(text));
        }
        Err(syntax_error(
            line,
            "It was expecting a value, but did not find it.",
        ))
    }

    fn parse_value(&mut self, mut token: (Kind, String, u32)) -> Parsed<ConfigValue> {
        let mut sets = Vec::<PendingValues>::new();
        loop {
            let mut value = if token.0 != Kind::String && token.1 == "{" {
                token = self.advance()?;
                if token.1 != "}" {
                    sets.push(PendingValues::default());
                    continue;
                }
                ConfigValue::Set(Vec::new())
            } else {
                self.parse_scalar(token)?
            };
            loop {
                let Some(elements) = sets.last_mut() else {
                    return Ok(value);
                };
                elements.0.push(value);
                let separator = self.advance()?;
                match separator.1.as_str() {
                    "," => {
                        token = self.advance()?;
                        break;
                    }
                    "}" => value = ConfigValue::Set(sets.pop().expect("an open set").take()),
                    _ => {
                        return Err(syntax_error(
                            separator.2,
                            "It was expecting }, but did not find it.",
                        ));
                    }
                }
            }
        }
    }

    /// A module name in brackets after `=` or `<-`, which applies the assignment in that module.
    fn parse_module_scope(&mut self, operator: &str) -> Parsed<String> {
        let name = self.advance()?;
        if name.0 == Kind::End {
            return Err(syntax_error(
                name.2,
                &format!("Expected an identifier after {operator}[."),
            ));
        }
        let close = self.advance()?;
        if close.1 != "]" {
            return Err(syntax_error(
                close.2,
                "It was expecting ], but did not find it.",
            ));
        }
        Ok(name.1)
    }

    /// TLC reports a malformed argument list at the line of the CONSTANT keyword.
    fn parse_constants(&mut self, keyword_line: u32) -> Parsed<(Kind, String, u32)> {
        loop {
            if let Some(start) = self.entry_start.take() {
                self.record_raw_constant(start);
            }
            let first = self.advance()?;
            if first.0 == Kind::End
                || self.is_keyword(&self.dialect.token_image(first.0, first.1.clone()))
            {
                return Ok(first);
            }
            self.entry_start = (self.dialect == Dialect::Tlc).then_some(self.index - 1);
            let mut current = self.advance()?;
            let mut name = self.dialect.token_image(first.0, first.1);
            while current.1 == "!" {
                name = format!("{name}!{}", self.advance()?.1);
                current = self.advance()?;
            }
            if current.1 == "<-" {
                current = self.advance()?;
                if current.1 == "[" {
                    let module = self.parse_module_scope("<-")?;
                    let target = self.advance()?;
                    if target.0 == Kind::End {
                        return Err(syntax_error(
                            target.2,
                            "Expected an identifier after <-[mod].",
                        ));
                    }
                    self.config.substitutions.push(Substitution {
                        name,
                        target: self.dialect.token_image(target.0, target.1),
                        module: Some(module),
                    });
                    continue;
                }
                if current.0 == Kind::End {
                    return Err(syntax_error(current.2, "Expected an identifier after <-."));
                }
                self.config.substitutions.push(Substitution {
                    name,
                    target: self.dialect.token_image(current.0, current.1),
                    module: None,
                });
                continue;
            }
            let mut args = PendingValues::default();
            let has_args = current.1 == "(";
            if has_args {
                loop {
                    let token = self.advance()?;
                    args.0.push(self.parse_value(token)?);
                    current = self.advance()?;
                    if current.1 != "," {
                        break;
                    }
                }
                if current.1 != ")" {
                    return Err(syntax_error(keyword_line, ""));
                }
                current = self.advance()?;
            }
            if current.1 != "=" {
                return Err(syntax_error(
                    current.2,
                    "It was expecting = or <-, but did not find it.",
                ));
            }
            current = self.advance()?;
            let module = if current.1 == "[" {
                Some(self.parse_module_scope("=")?)
            } else {
                None
            };
            let token = if module.is_none() {
                current
            } else {
                self.advance()?
            };
            let value = self.parse_value(token)?;
            self.config.constants.push(ConstantAssignment {
                name,
                value,
                args: has_args.then(|| args.take()),
                module,
            });
        }
    }

    fn parse_names(
        &mut self,
        list: fn(&mut ModelConfig) -> &mut Vec<String>,
    ) -> Parsed<(Kind, String, u32)> {
        loop {
            let token = self.advance()?;
            if token.0 == Kind::End
                || self.is_keyword(&self.dialect.token_image(token.0, token.1.clone()))
            {
                return Ok(token);
            }
            list(&mut self.config).push(self.dialect.token_image(token.0, token.1));
        }
    }
}

fn get_single(keyword: &str) -> Option<fn(&mut ModelConfig) -> &mut Option<String>> {
    Some(match keyword {
        "INIT" => |config| &mut config.init,
        "NEXT" => |config| &mut config.next,
        "SPECIFICATION" => |config| &mut config.specification,
        "VIEW" => |config| &mut config.view,
        "SYMMETRY" => |config| &mut config.symmetry,
        "ALIAS" => |config| &mut config.alias,
        "_PERIODIC" => |config| &mut config.periodic,
        "_RL_REWARD" => |config| &mut config.rl_reward,
        _ => return None,
    })
}

fn get_list(keyword: &str) -> Option<fn(&mut ModelConfig) -> &mut Vec<String>> {
    Some(match keyword {
        "INVARIANT" | "INVARIANTS" => |config| &mut config.invariants,
        "PROPERTY" | "PROPERTIES" => |config| &mut config.properties,
        "CONSTRAINT" | "CONSTRAINTS" => |config| &mut config.constraints,
        "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => |config| &mut config.action_constraints,
        "POSTCONDITION" | "POSTCONDITIONS" => |config| &mut config.postconditions,
        "_POSSIBLE" => |config| &mut config.possible,
        _ => return None,
    })
}

fn get_unworded_string(text: &str, has_lone_return: bool) -> Option<&'static str> {
    let mut characters = text.chars();
    while let Some(character) = characters.next() {
        if character == '\\'
            && !matches!(characters.next(), Some('n' | 't' | 'r' | 'f' | '\\' | '"'))
        {
            return Some("a backslash in a configuration's string before no escape sequence");
        }
    }
    has_lone_return
        .then_some("a backslash in a string of a configuration with lone carriage returns")
}

pub fn parse_config(source: &str, version: TlcVersion) -> Result<ModelConfig, ConfigError> {
    parse(source, version, Dialect::Tlc)
}

pub fn parse_library_config(source: &str) -> Result<ModelConfig, ConfigError> {
    parse(source, TlcVersion::Master, Dialect::Library)
}

fn parse(source: &str, version: TlcVersion, dialect: Dialect) -> Result<ModelConfig, ConfigError> {
    let tokens = Tokenizer {
        dialect,
        uses_sany_lexer: dialect == Dialect::Tlc && version == TlcVersion::Master,
        source,
        index: 0,
        line: 1,
        line_start: 0,
        tokens: Vec::new(),
    }
    .run();
    let mut parser = Parser {
        dialect,
        tokens,
        has_lone_return: version == TlcVersion::V1_7_4
            && source.char_indices().any(|(index, character)| {
                character == '\r' && !source[index + 1..].starts_with('\n')
            }),
        index: 0,
        version,
        config: ModelConfig {
            check_deadlock: true,
            ..ModelConfig::default()
        },
        entry_start: None,
        model_values: std::collections::HashSet::new(),
    };
    let mut is_deadlock_set = false;
    let mut type_keywords: Vec<String> = Vec::new();
    let mut current = parser.advance()?;
    while current.0 != Kind::End {
        let keyword = dialect.token_image(current.0, current.1.clone());
        let line = current.2;
        let is_known = parser.is_keyword(&keyword);
        let advance_to_argument = |parser: &mut Parser| {
            let argument = parser.advance()?;
            if argument.0 == Kind::End {
                return Err(syntax_error(
                    line,
                    &format!("The keyword {keyword} was not followed by an identifier."),
                ));
            }
            Ok(argument)
        };
        if let Some(single) = get_single(&keyword).filter(|_| is_known) {
            let name = advance_to_argument(&mut parser)?;
            let slot = single(&mut parser.config);
            if slot.is_some() {
                return Err(duplicate_keyword_error(line, &keyword));
            }
            *slot = Some(dialect.token_image(name.0, name.1));
            current = parser.advance()?;
            continue;
        }
        if let Some(list) = get_list(&keyword).filter(|_| is_known) {
            current = parser.parse_names(list)?;
            continue;
        }
        if keyword == "CONSTANT" || keyword == "CONSTANTS" {
            current = parser.parse_constants(line)?;
            continue;
        }
        if keyword == "CHECK_DEADLOCK" {
            let value = advance_to_argument(&mut parser)?;
            if value.1 != "TRUE" && value.1 != "FALSE" {
                return Err(syntax_error(
                    value.2,
                    "It was expecting TRUE or FALSE, but did not find it.",
                ));
            }
            if is_deadlock_set {
                return Err(duplicate_keyword_error(line, &keyword));
            }
            is_deadlock_set = true;
            parser.config.check_deadlock = value.1 == "TRUE";
            current = parser.advance()?;
            continue;
        }
        if !is_known || !TYPE_KEYWORDS.contains(&keyword.as_str()) {
            return Err(syntax_error(
                line,
                "It was expecting a keyword, but did not find it.",
            ));
        }
        advance_to_argument(&mut parser)?;
        if type_keywords.contains(&keyword) {
            return Err(duplicate_keyword_error(line, &keyword));
        }
        type_keywords.push(keyword);
        current = parser.advance()?;
    }
    Ok(std::mem::take(&mut parser.config))
}
