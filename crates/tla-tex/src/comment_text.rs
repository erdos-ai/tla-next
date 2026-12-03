use std::collections::HashSet;
use std::sync::OnceLock;

use crate::Module;
use crate::symbols::{self, SymbolType, is_letter, is_string_char};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CKind {
    Builtin,
    Number,
    String,
    Ident,
    Other,
    Repeat,
    LeftQuote,
    RightQuote,
    Verb,
    Tex,
    ProofStep,
}

#[derive(Clone, Debug)]
pub(crate) struct CToken {
    pub text: String,
    pub kind: CKind,
    surrogate: Option<u16>,
    pub column: usize,
    pub is_tla: bool,
    pub is_ambiguous: bool,
}

impl CToken {
    pub fn width(&self) -> usize {
        if self.surrogate.is_some() {
            return 1;
        }
        self.text.encode_utf16().count() + if self.kind == CKind::String { 2 } else { 0 }
    }

    pub(crate) fn same_text(&self, other: &Self) -> bool {
        match self.surrogate {
            Some(unit) => other.surrogate == Some(unit),
            None => other.surrogate.is_none() && self.text == other.text,
        }
    }

    // Java tokenizes a supplementary code point as two OTHERs. Its UTF-8 writer
    // rejoins them only when the formatter hasn't inserted TeX between them.
    pub(crate) fn write_surrogate(&self, out: &mut String) -> bool {
        let Some(unit) = self.surrogate else {
            return false;
        };
        if (0xdc00..=0xdfff).contains(&unit) && out.ends_with('?') {
            out.pop();
            out.push_str(&self.text);
        } else {
            out.push('?');
        }
        true
    }

    pub(crate) fn symbol_type(&self) -> Option<SymbolType> {
        (self.kind == CKind::Builtin)
            .then(|| symbols::get(&self.text).map(|symbol| symbol.symbol_type))
            .flatten()
    }

    fn can_be_tla(&self) -> bool {
        self.is_tla || self.is_ambiguous
    }

    pub(crate) fn adjacent(&self, next: &Self) -> bool {
        self.column + self.width() == next.column
    }
}

pub(crate) fn ambiguous_tex(text: &str) -> Option<&'static str> {
    Some(match text {
        "_" => r"\_",
        "(" => "(",
        "[" => "[",
        ")" => ")",
        "]" => "]",
        "~" => r"\ensuremath{\sim}",
        "'" => r"\mbox{'}",
        "-" => "-",
        "+" => "+",
        "*" => "*",
        "/" => "/",
        "&" => r"\&",
        "#" => r"\#",
        ":" => ":",
        "..." => r"\.{\dots}",
        "$" => r"\.{\$}",
        "?" => r"\.{?}",
        "??" => r"\.{??}",
        "%" => r"\.{\%}",
        "!!" => r"\.{!!}",
        "," => ",",
        "!" => "!",
        "." => ".",
        "@" => "@",
        "--" => "--",
        _ => return None,
    })
}

pub(crate) fn repeat_char(byte: u8) -> Option<(&'static str, usize)> {
    Some(match byte {
        b'-' => (r"\cdash", 3),
        b'=' => (r"\ceqdash", 3),
        b'^' | b'#' | b'*' | b'+' => ("", 3),
        b'_' => (r"\usdash", 2),
        b'~' => (r"\tdash", 2),
        b'.' => ("", 4),
        _ => return None,
    })
}

fn is_word(word: &str) -> bool {
    static WORDS: OnceLock<HashSet<&str>> = OnceLock::new();
    let words = WORDS.get_or_init(|| include_str!("words.all").lines().collect());
    words.contains(word)
        || (word.as_bytes().first().is_some_and(u8::is_ascii_uppercase) && {
            let mut lower = word.to_owned();
            lower[..1].make_ascii_lowercase();
            words.contains(lower.as_str())
        })
}

#[derive(Clone, Copy, Default)]
pub(crate) struct QuoteState {
    single: bool,
    double: bool,
    pub(crate) error: Option<&'static str>,
}

#[derive(Clone, Copy)]
enum Fragment {
    Tex,
    Verb,
    Omit,
}

struct Lexer<'a> {
    module: &'a Module,
    quotes: &'a mut QuoteState,
    fragment: Option<Fragment>,
    fragment_text: String,
    column: usize,
    row: Vec<CToken>,
    lines: Vec<Vec<CToken>>,
}

impl Lexer<'_> {
    fn emit(&mut self, text: &str, kind: CKind) {
        if text.is_empty() && kind != CKind::String {
            return;
        }
        if kind == CKind::Verb && text.contains(r"\end{verbatim}") {
            self.quotes
                .error
                .get_or_insert(r"TLATeX's error for a verbatim comment containing \end{verbatim}");
        }
        let (is_tla, is_ambiguous) = if self.quotes.single && kind != CKind::Verb {
            (true, false)
        } else {
            match kind {
                CKind::Builtin if ambiguous_tex(text).is_some() => {
                    (false, self.module.is_used_builtin(text))
                }
                CKind::Builtin | CKind::String => (true, false),
                CKind::Number => (text.starts_with('\\'), !text.starts_with('\\')),
                CKind::Ident => match (is_word(text), self.module.is_ident(text)) {
                    (true, used) => (false, used),
                    (false, used) => (used, !used),
                },
                _ => (false, false),
            }
        };
        self.row.push(CToken {
            text: text.to_owned(),
            kind,
            surrogate: None,
            column: self.column,
            is_tla,
            is_ambiguous,
        });
    }

    fn end_fragment_line(&mut self, part: Fragment, closing: bool) {
        let text = std::mem::take(&mut self.fragment_text);
        let blank = text.trim_matches(|ch| ch <= ' ').is_empty();
        match part {
            Fragment::Tex if !closing || !blank => {
                self.emit(if text.is_empty() { " " } else { &text }, CKind::Tex);
            }
            Fragment::Verb if closing || !blank => self.emit(&text, CKind::Verb),
            _ => (),
        }
    }

    /// A fragment may span physical lines. A tilde in a discarded fragment also
    /// consumes the following character, even when that character is a newline.
    fn fragment(&mut self, part: Fragment, line: &str, mut pos: usize) -> (usize, bool) {
        let marker = match part {
            Fragment::Tex => '^',
            Fragment::Verb => '.',
            Fragment::Omit => '~',
        };
        while let Some(offset) = line[pos..].find(marker) {
            let end = pos + offset;
            if !matches!(part, Fragment::Omit) {
                self.fragment_text.push_str(&line[pos..end]);
            }
            pos = end + 1;
            if line.as_bytes().get(pos) == Some(&b'\'') {
                self.end_fragment_line(part, true);
                self.fragment = None;
                return (pos + 1, false);
            }
            if matches!(part, Fragment::Omit) {
                if pos == line.len() {
                    return (pos, true);
                }
                pos += line[pos..].chars().next().unwrap().len_utf8();
            } else {
                self.fragment_text.push(marker);
            }
        }
        if !matches!(part, Fragment::Omit) {
            self.fragment_text.push_str(&line[pos..]);
        }
        (line.len(), false)
    }

    fn line(&mut self, line: &str) {
        let bytes = line.as_bytes();
        let columns = (!line.is_ascii()).then(|| {
            let mut columns = vec![0; bytes.len() + 1];
            let mut column = 0;
            for (i, ch) in line.char_indices() {
                columns[i] = column;
                column += ch.len_utf16();
            }
            columns[line.len()] = column;
            columns
        });
        let column_at = |byte: usize| columns.as_ref().map_or(byte, |cols| cols[byte]);
        let mut pos = 0;
        let mut skip_newline = false;
        while pos < bytes.len() {
            if let Some(part) = self.fragment {
                let (next, skipped) = self.fragment(part, line, pos);
                pos = next;
                skip_newline = skipped;
                if self.fragment.is_none() {
                    self.column = column_at(pos);
                }
                continue;
            }
            let start = pos;
            let ch = bytes[pos];
            pos += 1;
            match ch {
                b' ' | b'\r' | 12 => (),
                ch if is_letter(ch) || ch.is_ascii_digit() => {
                    let mut digits = ch.is_ascii_digit();
                    while let Some(&next) = bytes.get(pos) {
                        if matches!(&line[start..pos], "WF_" | "SF_") {
                            break;
                        }
                        if !is_letter(next) && !next.is_ascii_digit() {
                            break;
                        }
                        digits &= next.is_ascii_digit();
                        pos += 1;
                    }
                    let word = &line[start..pos];
                    let kind = if digits {
                        CKind::Number
                    } else if symbols::get(word).is_some() {
                        CKind::Builtin
                    } else if word.bytes().all(|byte| byte == b'_') {
                        CKind::Repeat
                    } else {
                        CKind::Ident
                    };
                    self.emit(word, kind);
                }
                b'\\' if bytes.get(pos).is_some_and(|&byte| is_letter(byte)) => {
                    let radix = matches!(bytes[pos], b'b' | b'B' | b'o' | b'O' | b'h' | b'H')
                        && bytes.get(pos + 1).is_some_and(u8::is_ascii_digit);
                    pos += 1;
                    while bytes.get(pos).is_some_and(|&byte| {
                        if radix {
                            byte.is_ascii_digit()
                        } else {
                            is_letter(byte)
                        }
                    }) {
                        pos += 1;
                    }
                    let text = &line[start..pos];
                    let kind = if radix {
                        CKind::Number
                    } else if symbols::get(text).is_some() {
                        CKind::Builtin
                    } else {
                        CKind::Other
                    };
                    self.emit(text, kind);
                }
                b'"' if self.quotes.double => {
                    self.emit("\"", CKind::RightQuote);
                    self.quotes.double = false;
                }
                b'"' => {
                    let mut end = pos;
                    while let Some(&byte) = bytes.get(end) {
                        if is_string_char(byte) {
                            end += 1;
                        } else if byte == b'\\'
                            && bytes
                                .get(end + 1)
                                .is_some_and(|ch| b"\"\\tnfr".contains(ch))
                        {
                            end += 2;
                        } else {
                            break;
                        }
                    }
                    if bytes.get(end) == Some(&b'"')
                        && (self.quotes.single || self.module.is_string(&line[pos..end]))
                    {
                        self.emit(&line[pos..end], CKind::String);
                        pos = end + 1;
                    } else {
                        self.emit("\"", CKind::LeftQuote);
                        self.quotes.double = true;
                    }
                }
                b'`' => match bytes.get(pos) {
                    Some(b'`') => {
                        pos += 1;
                        self.emit("``", CKind::Other);
                    }
                    Some(b'^' | b'~' | b'.') => {
                        self.fragment = Some(match bytes[pos] {
                            b'^' => Fragment::Tex,
                            b'~' => Fragment::Omit,
                            _ => Fragment::Verb,
                        });
                        self.fragment_text = "  ".to_owned();
                        pos += 1;
                        continue;
                    }
                    _ => {
                        self.quotes.single = true;
                        self.column = column_at(start);
                        continue;
                    }
                },
                b'\'' if self.quotes.single => self.quotes.single = false,
                b'\'' if bytes.get(pos) == Some(&b'\'') => {
                    pos += 1;
                    self.emit("''", CKind::Other);
                }
                ch if !ch.is_ascii() => {
                    let ch = line[start..].chars().next().unwrap();
                    pos = start + ch.len_utf8();
                    self.emit(&line[start..pos], CKind::Other);
                    if ch.len_utf16() == 2 {
                        let mut units = [0; 2];
                        ch.encode_utf16(&mut units);
                        self.row.last_mut().unwrap().surrogate = Some(units[0]);
                        self.column = column_at(start) + 1;
                        self.emit(&line[start..pos], CKind::Other);
                        self.row.last_mut().unwrap().surrogate = Some(units[1]);
                    }
                }
                _ => {
                    if let Some((_, min)) = repeat_char(ch) {
                        while bytes.get(pos) == Some(&ch) {
                            pos += 1;
                        }
                        if pos - start >= min {
                            self.emit(&line[start..pos], CKind::Repeat);
                            // REPEAT_CHAR returns to START without updating the token column.
                            continue;
                        }
                    }
                    if symbols::is_prefix(&line[start..start + 1]) {
                        while pos < bytes.len()
                            && bytes[pos].is_ascii()
                            && symbols::is_prefix(&line[start..=pos])
                        {
                            pos += 1;
                        }
                        while pos > start + 1 && symbols::get(&line[start..pos]).is_none() {
                            pos -= 1;
                        }
                    }
                    let text = &line[start..pos];
                    self.emit(
                        text,
                        if symbols::get(text).is_some() {
                            CKind::Builtin
                        } else {
                            CKind::Other
                        },
                    );
                }
            }
            self.column = column_at(pos);
        }
        if !skip_newline {
            if let Some(part) = self.fragment {
                self.end_fragment_line(part, false);
            }
            if !matches!(self.fragment, Some(Fragment::Omit)) || !self.row.is_empty() {
                self.lines.push(std::mem::take(&mut self.row));
            }
            self.column = 0;
        }
    }
}

fn proof_steps(line: &mut Vec<CToken>) {
    let mut input = std::mem::take(line).into_iter();
    while let Some(mut token) = input.next() {
        if token.text == "<"
            && let [number, end, rest @ ..] = input.as_slice()
            && number.kind == CKind::Number
            && token.adjacent(number)
            && end.text == ">"
            && number.adjacent(end)
        {
            token.text.push_str(&number.text);
            token.text.push('>');
            token.kind = CKind::ProofStep;
            let mut consumed = 2;
            if let [suffix, tail @ ..] = rest
                && end.adjacent(suffix)
                && matches!(suffix.kind, CKind::Number | CKind::Ident)
            {
                token.text.push_str(&suffix.text);
                consumed += 1;
                if tail
                    .first()
                    .is_some_and(|next| suffix.adjacent(next) && next.text == ".")
                {
                    token.text.push('.');
                    consumed += 1;
                }
            }
            input.nth(consumed - 1);
        }
        line.push(token);
    }
}

fn punctuation(line: &mut [CToken]) {
    for item in 0..line.len() {
        if line[item].is_tla {
            continue;
        }
        let prev_adj = item > 0 && line[item - 1].adjacent(&line[item]);
        let next_adj = item + 1 < line.len() && line[item].adjacent(&line[item + 1]);
        let next_ident = next_adj && line[item + 1].kind == CKind::Ident;
        match line[item].text.as_str() {
            "'" if next_ident => {
                line[item].is_ambiguous = false;
                line[item + 1].is_ambiguous = false;
                line[item + 1].is_tla = false;
            }
            "-" if prev_adj => {
                if item + 1 == line.len()
                    && line[item - 1].kind == CKind::Ident
                    && !line[item - 1].is_tla
                {
                    line[item - 1].is_ambiguous = false;
                    line[item].is_ambiguous = false;
                }
                if next_ident && (!line[item - 1].is_tla || !line[item + 1].is_tla) {
                    line[item - 1].is_ambiguous = false;
                    line[item].is_ambiguous = false;
                    line[item + 1].is_ambiguous = false;
                }
            }
            "+" if prev_adj && line[item - 1].text == "TLA" => {
                line[item - 1].is_ambiguous = false;
                line[item].is_ambiguous = false;
            }
            _ => (),
        }
    }

    for item in 0..line.len() {
        let prev_adj = item > 0 && line[item - 1].adjacent(&line[item]);
        match line[item].text.as_str() {
            "." if line
                .get(item + 1)
                .is_some_and(|next| line[item].adjacent(next) && next.kind == CKind::Ident) =>
            {
                line[item].is_tla = true;
                line[item + 1].is_tla = true;
                if prev_adj {
                    line[item - 1].is_tla = true;
                }
            }
            "(" | "[" if prev_adj => {
                line[item - 1].is_tla = true;
                line[item].is_tla = true;
            }
            _ => (),
        }
    }
}

fn uppercase(word: &str) -> bool {
    word.bytes().all(|byte| byte.is_ascii_uppercase())
}

fn capitalization(line: &mut [CToken]) {
    for item in 0..line.len() {
        let tok = &line[item];
        if tok.kind != CKind::Ident || !tok.is_ambiguous {
            continue;
        }
        let word = &tok.text;
        let lowercase = |text: &str| text.bytes().all(|byte| byte.is_ascii_lowercase());
        let capitalized = word.as_bytes()[0].is_ascii_uppercase() && lowercase(&word[1..]);
        let at_start = item == 0 || {
            let prev = &line[item - 1];
            matches!(prev.text.as_str(), "." | "(" | ")")
                || matches!(prev.kind, CKind::LeftQuote | CKind::RightQuote)
                || prev.column + prev.width() + 2 <= tok.column
        };
        if !(lowercase(word)
            || uppercase(word) && is_word(&word.to_ascii_lowercase())
            || capitalized && at_start)
        {
            line[item].is_tla = true;
        }
    }
    let prose_capitals =
        |tok: &CToken| tok.kind == CKind::Ident && !tok.is_tla && uppercase(&tok.text);
    for item in 0..line.len() {
        if line[item].kind == CKind::Builtin
            && uppercase(&line[item].text)
            && (item
                .checked_sub(1)
                .is_some_and(|i| prose_capitals(&line[i]))
                || line.get(item + 1).is_some_and(prose_capitals))
        {
            line[item].kind = CKind::Ident;
            line[item].is_tla = false;
        }
    }
}

fn adjust_is_tla(lines: &mut [Vec<CToken>], tla_comments: bool) {
    use SymbolType::{Infix, LeftParen, Postfix, Prefix, RightParen};

    let mut nesting = 0;
    for line in lines.iter_mut() {
        punctuation(line);
        capitalization(line);
        for token in line.iter_mut() {
            let inside = nesting > 0;
            token.is_tla |= inside;
            let symbol = token.symbol_type();
            if token.is_tla && symbol == Some(LeftParen) {
                nesting += 1;
            } else if inside && (symbol == Some(RightParen) || token.text == "]_") {
                nesting -= 1;
            }
        }
    }

    for row in 0..lines.len() {
        for item in 0..lines[row].len() {
            let token = &lines[row][item];
            if token.is_tla || !token.is_ambiguous {
                continue;
            }
            let prev = if item > 0 {
                Some((row, item - 1))
            } else {
                row.checked_sub(1)
                    .and_then(|r| Some((r, lines[r].len().checked_sub(1)?)))
            };
            let next = if item + 1 < lines[row].len() {
                Some((row, item + 1))
            } else {
                lines
                    .get(row + 1)
                    .filter(|line| !line.is_empty())
                    .map(|_| (row + 1, 0))
            };
            let word = matches!(token.kind, CKind::Ident | CKind::Number);
            let operator = token.symbol_type();
            let prev = prev.filter(|&(r, i)| {
                let neighbor = &lines[r][i];
                neighbor.can_be_tla()
                    && (matches!(operator, Some(Infix | Postfix))
                        || word
                            && !tla_comments
                            && matches!(neighbor.symbol_type(), Some(Infix | Prefix)))
            });
            let next = next.filter(|&(r, i)| {
                let neighbor = &lines[r][i];
                neighbor.can_be_tla()
                    && (matches!(operator, Some(Prefix | Infix))
                        || word && matches!(neighbor.symbol_type(), Some(Infix | Postfix)))
            });
            if word && tla_comments || prev.is_some() || next.is_some() {
                lines[row][item].is_tla = true;
            }
            for (r, i) in prev.into_iter().chain(next) {
                lines[r][i].is_tla = true;
            }
        }
    }

    let names: HashSet<_> = lines
        .iter()
        .flatten()
        .filter(|token| token.kind == CKind::Ident && token.is_tla && !is_word(&token.text))
        .map(|token| token.text.clone())
        .collect();
    for token in lines.iter_mut().flatten() {
        if token.is_ambiguous && names.contains(&token.text) {
            token.is_tla = true;
        }
        if matches!(token.kind, CKind::Verb | CKind::Tex) {
            token.is_tla = false;
        }
    }
}

pub(crate) fn tokens(
    module: &Module,
    lines: &[String],
    quotes: &mut QuoteState,
) -> Vec<Vec<CToken>> {
    let mut lexer = Lexer {
        module,
        quotes,
        fragment: None,
        fragment_text: String::new(),
        column: 0,
        row: Vec::new(),
        lines: Vec::new(),
    };
    for line in lines {
        lexer.line(line);
    }
    if matches!(lexer.fragment, Some(Fragment::Omit)) {
        lexer
            .quotes
            .error
            .get_or_insert("TLATeX's error for an unterminated omitted comment fragment");
    }
    for line in &mut lexer.lines {
        proof_steps(line);
    }
    adjust_is_tla(&mut lexer.lines, module.options.tla_comments);
    lexer.lines
}
