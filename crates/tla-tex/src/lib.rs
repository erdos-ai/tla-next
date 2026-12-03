//! TLATeX aligns what the module's author lined up in columns. It writes an alignment file that
//! puts each token that aligns at its place, has LaTeX measure how far each sits from the margin,
//! reads the widths back from LaTeX's log, and writes the module with the space before each token
//! that keeps the columns. LaTeX's measures are the only input besides the module, so
//! [`alignment_file`] and [`latex_file`] are pure, and whoever runs LaTeX hands its log to
//! [`set_dimensions`].
//!
//! PlusCal algorithms use a separate token grammar and currently decline.

mod comment_text;
mod comment_token;
mod format_comments;
mod symbols;
mod tla_file;
pub use comment_token::CommentKind;
pub use tla_file::tla_file;

use comment_token::RawComment;
use std::collections::HashSet;
use std::sync::OnceLock;
mod tokenize;

use symbols::SymbolType;

/// Why a module can't be typeset natively yet.
#[derive(Debug, PartialEq, Eq)]
pub struct NotYet(pub String);

impl NotYet {
    fn new(reason: &str) -> Self {
        NotYet(reason.to_owned())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum ParseError {
    NotYet(NotYet),
    UnexpectedEof {
        message: &'static str,
        frame: &'static str,
    },
}

impl From<NotYet> for ParseError {
    fn from(reason: NotYet) -> Self {
        Self::NotYet(reason)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    BuiltIn,
    Number,
    String,
    Ident,
    Dashes,
    EndModule,
    ProofStep,
    Comment(CommentKind),
    Prolog,
    Epilog,
}

type Position = (usize, usize);

#[derive(Clone, Debug)]
pub struct Token {
    string: String,
    column: usize,
    kind: Kind,
    raw_comment: Option<RawComment>,
    above_align: Option<Position>,
    below_align: Option<Position>,
    pre_space: f32,
    subscript: bool,
    is_alignment_point: bool,
    dist_from_margin: f32,
    needs_space: bool,
}

impl Token {
    fn new(string: String, column: usize, kind: Kind) -> Self {
        Token {
            string,
            column,
            kind,
            raw_comment: None,
            above_align: None,
            below_align: None,
            pre_space: 0.0,
            subscript: false,
            is_alignment_point: false,
            dist_from_margin: 0.0,
            needs_space: false,
        }
    }

    fn width(&self) -> usize {
        match self.kind {
            Kind::String => self.string.len() + 2,
            Kind::Comment(_) | Kind::Prolog | Kind::Epilog => {
                self.string.encode_utf16().count()
                    + self.raw_comment.map_or(0, RawComment::delimiter_width)
            }
            _ => self.string.len(),
        }
    }

    fn is_comment(&self) -> bool {
        matches!(self.kind, Kind::Comment(_))
    }

    fn symbol(&self) -> Option<&'static symbols::Symbol> {
        match self.kind {
            Kind::BuiltIn => symbols::get(&self.string),
            _ => None,
        }
    }
}

/// TLATeX's options that change the LaTeX it writes (`tla2tex.Parameters`).
#[derive(Clone, Debug, PartialEq)]
pub struct Options {
    /// `-ptSize`: 10, 11 or 12.
    pub pt_size: i32,
    /// `-textwidth`, `-textheight`, `-hoffset` and `-voffset`, in points.
    pub text_width: i32,
    pub text_height: i32,
    pub h_offset: i32,
    pub v_offset: i32,
    /// `-shade`, with the gray of `-grayLevel`.
    pub shading: bool,
    pub gray_level: f32,
    /// `-style`: the package used in place of `tlatex.sty`, without its extension.
    pub user_style: Option<String>,
    /// Interpret comment identifiers as TLA+ (`-tlaComment`).
    pub tla_comments: bool,
    /// Include the prose around the module unless suppressed by the caller.
    pub print_prolog: bool,
    pub print_epilog: bool,
    /// `-number`.
    pub line_numbers: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            pt_size: 10,
            text_width: 360,
            text_height: 541,
            h_offset: 0,
            v_offset: 0,
            shading: false,
            gray_level: string_to_float(".85"),
            user_style: None,
            line_numbers: false,
            tla_comments: false,
            print_prolog: true,
            print_epilog: true,
        }
    }
}

/// A tokenized module, with its alignments found.
pub struct Module {
    spec: Vec<Vec<Token>>,
    options: Options,
    idents: HashSet<String>,
    strings: HashSet<String>,
    builtins: HashSet<String>,
    alignment_quotes: OnceLock<comment_text::QuoteState>,
}

impl Module {
    fn is_ident(&self, word: &str) -> bool {
        self.idents.contains(word) || self.strings.contains(word)
    }

    fn is_string(&self, word: &str) -> bool {
        self.strings.contains(word)
    }

    fn is_used_builtin(&self, word: &str) -> bool {
        self.builtins.contains(word)
    }
}

/// Tokenizes `text` and finds its alignments, as `TokenizeSpec.Tokenize` and
/// `FindAlignments.FindAlignments` do.
pub fn parse(text: &str, options: Options) -> Result<Module, ParseError> {
    parse_with_progress(text, options, |_| {})
}

/// Parse as in `parse`, announcing the start of each phase of `TLA.runTranslation` for `-debug`.
pub fn parse_with_progress(
    text: &str,
    options: Options,
    mut starting: impl FnMut(&'static str),
) -> Result<Module, ParseError> {
    starting("TokenizeSpec.Tokenize");
    let spec = tokenize::tokenize(text)?;
    let mut module = Module {
        spec,
        options,
        idents: HashSet::new(),
        strings: HashSet::new(),
        builtins: HashSet::new(),
        alignment_quotes: OnceLock::new(),
    };
    for line in &mut module.spec {
        for token in &*line {
            let table = match token.kind {
                Kind::Ident => &mut module.idents,
                Kind::String => &mut module.strings,
                Kind::BuiltIn => &mut module.builtins,
                _ => continue,
            };
            if !table.contains(&token.string) {
                table.insert(token.string.clone());
            }
        }
        tokenize::find_proof_steps(line);
    }
    starting("TokenizeSpec.FixPlusCal");
    starting("CommentToken.ProcessComments");
    comment_token::process_comments(&mut module.spec);
    starting("FormatComments.Initialize");
    starting("FindAlignments.FindAlignments");
    module.find_alignments();
    if format_comments::needs_validation(&module) {
        output::validate_comments(&module)?;
    }
    Ok(module)
}

fn string_to_float(text: &str) -> f32 {
    parse_float(text).unwrap_or(0.0)
}

/// `Misc.stringToFloat` keeps at most 18 characters for Java's signed long conversion.
pub fn parse_float(text: &str) -> Option<f32> {
    let digits = text.replacen('.', "", 1);
    let kept = digits.get(..digits.len().min(18))?;
    let value = parse_long(kept)? as f32;
    if let Some(point) = text.find('.') {
        let exponent = kept.len().saturating_sub(point) as u32;
        Some(value / 10_i64.pow(exponent) as f32)
    } else {
        let mut multiplier = 1.0_f32;
        for _ in 18..digits.len() {
            multiplier *= 10.0;
            if multiplier.is_infinite() {
                break;
            }
        }
        Some(value * multiplier)
    }
}

fn parse_long(text: &str) -> Option<i64> {
    let unsigned = text.strip_prefix(['-', '+']).unwrap_or(text);
    if unsigned.is_empty() || !unsigned.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

/// Java prints scientific notation outside [0.001, 10000000), with a decimal
/// point in the mantissa even when it is an integer.
pub fn java_float(value: f32) -> Option<String> {
    if value.is_nan() {
        return Some("NaN".into());
    }
    if value.is_infinite() {
        return Some(
            if value.is_sign_negative() {
                "-Infinity"
            } else {
                "Infinity"
            }
            .into(),
        );
    }
    if value != 0.0 && !(1e-3..1e7).contains(&value.abs()) {
        let scientific = format!("{value:E}");
        let (mantissa, exponent) = scientific.split_once('E')?;
        let decimal = if mantissa.contains('.') { "" } else { ".0" };
        return Some(format!("{mantissa}{decimal}E{exponent}"));
    }
    let mut text = value.to_string();
    if !text.contains('.') {
        text.push_str(".0");
    }
    Some(text)
}

/// `Misc.floatToString`: Java's `Float.toString`, cut to `places` decimals.
pub fn float_to_string(value: f32, places: usize) -> String {
    let mut tenth = 1.0_f32;
    for _ in 0..places {
        tenth /= 10.0;
    }
    if value <= tenth {
        return "0".to_owned();
    }
    let mut text = value.to_string();
    if !value.is_finite() {
        return if value.is_nan() { "NaN" } else { "Infinity" }.to_owned();
    }
    if !text.contains('.') {
        if value >= 1e7 {
            return text;
        }
        text.push_str(".0");
    }
    let point = text.find('.').expect("a point");
    text.truncate(text.len().min(point + places + 1));
    text
}

fn texify(text: &str) -> String {
    let mut result = String::new();
    for c in text.chars() {
        match c {
            '_' => result.push_str("\\_"),
            '{' => result.push_str("\\{"),
            '}' => result.push_str("\\}"),
            '\\' => result.push_str("\\ensuremath{\\backslash}"),
            '&' => result.push_str("\\&"),
            '%' => result.push_str("\\%"),
            '$' => result.push_str("\\$"),
            '#' => result.push_str("\\#"),
            '~' => result.push_str("\\ensuremath{\\sim}"),
            '^' => result.push_str("\\ensuremath{\\ct}"),
            '<' => result.push_str("\\ensuremath{<}"),
            '>' => result.push_str("\\ensuremath{>}"),
            '|' => result.push_str("\\ensuremath{|}"),
            c => result.push(c),
        }
    }
    result
}

fn texify_ident(text: &str) -> String {
    let mut out = text.to_owned();
    let mut next = out.find('_');
    while let Some(index) = next {
        if index == 0 {
            out.insert(0, '\\');
        } else {
            out.replace_range(index..index + 1, "\\_");
        }
        next = out[(index + 2).min(out.len())..]
            .find('_')
            .map(|found| found + index + 2);
    }
    out
}

fn fix_string(text: &str) -> String {
    let mut result = String::new();
    for c in texify(text).chars() {
        match c {
            ' ' => result.push_str("\\ "),
            '-' => result.push_str("{-}"),
            c => result.push(c),
        }
    }
    result
}

fn proof_step_string(text: &str) -> String {
    let angle = text.find('>').expect("a proof step's >");
    format!(
        "\\@pfstepnum{{{}}}{{{}}}",
        &text[1..angle],
        &text[angle + 1..]
    )
}

fn break_string_out(out: &mut String, text: &str) {
    const MAX: usize = 78;
    let mut rest = text;
    let mut cut = false;
    while rest.len() > MAX {
        // Java's String indices count UTF-16 code units, including both halves
        // of a supplementary character in a raw TeX or verbatim fragment.
        let mut units = 0;
        let boundary = rest.char_indices().find_map(|(index, ch)| {
            units += ch.len_utf16();
            (units > MAX).then_some(index)
        });
        let Some(boundary) = boundary else { break };
        let Some(index) = rest[..boundary].rfind(' ').or_else(|| rest.find(' ')) else {
            break;
        };
        if rest[..index].encode_utf16().take(MAX / 4 + 1).count() <= MAX / 4 {
            break;
        }
        cut = true;
        let line = rest[..index].trim_start_matches(' ');
        rest = &rest[index..];
        if !line.is_empty() {
            out.push(' ');
            out.push_str(line);
            out.push('\n');
        }
    }
    if cut {
        let rest = rest.trim_start_matches(' ');
        if !rest.is_empty() {
            out.push(' ');
            out.push_str(rest);
            out.push('\n');
        }
    } else {
        out.push_str(rest);
        out.push('\n');
    }
}

fn start_output(options: &Options) -> String {
    let mut out = String::from("\\batchmode %% Suppresses most terminal output.\n");
    if options.pt_size == 10 {
        out.push_str("\\documentclass{article}\n");
    } else {
        out.push_str(&format!(
            "\\documentclass[{}pt]{{article}}\n",
            options.pt_size
        ));
    }
    if options.shading {
        let gray = java_float(options.gray_level).expect("a gray level between 0 and 1");
        out.push_str(&format!(
            "\\usepackage{{color}}\n\\definecolor{{boxshade}}{{gray}}{{{gray}}}\n"
        ));
    }
    out.push_str(&format!(
        "\\setlength{{\\textwidth}}{{{}pt}}\n",
        options.text_width
    ));
    out.push_str(&format!(
        "\\setlength{{\\textheight}}{{{}pt}}\n",
        options.text_height
    ));
    if options.h_offset != 0 {
        out.push_str(&format!(
            "\\addtolength{{\\hoffset}}{{{}pt}}\n",
            options.h_offset
        ));
    }
    if options.v_offset != 0 {
        out.push_str(&format!(
            "\\addtolength{{\\voffset}}{{{}pt}}\n",
            options.v_offset
        ));
    }
    match &options.user_style {
        None => {
            for line in include_str!("tlatex.sty").lines() {
                out.push_str(line);
                out.push('\n');
            }
        }
        Some(style) => out.push_str(&format!("\\usepackage{{{style}}}\n")),
    }
    out.push_str("\\begin{document}\n\\tlatex\n");
    out
}

impl Module {
    fn left_space(&self, columns: i64) -> f32 {
        string_to_float("4.1") * columns as f32 * self.options.pt_size as f32 / 10.0
    }

    fn token(&self, (line, item): Position) -> &Token {
        &self.spec[line][item]
    }

    fn token_mut(&mut self, (line, item): Position) -> &mut Token {
        &mut self.spec[line][item]
    }

    fn first_line(&self) -> usize {
        self.spec
            .iter()
            .position(|line| line.first().is_some_and(|token| token.kind != Kind::Prolog))
            .unwrap_or(self.spec.len())
    }

    fn set_subscripts(&mut self) {
        for line in &mut self.spec {
            let mut start: Option<usize> = None;
            let mut depth = 0;
            for item in 0..line.len() {
                let symbol_type = line[item].symbol().map(|symbol| symbol.symbol_type);
                match start {
                    None => {
                        if symbol_type == Some(SymbolType::Subscripted)
                            || (line[item].kind == Kind::BuiltIn && line[item].string == "^")
                        {
                            start = Some(item + 1);
                        }
                    }
                    Some(first) => {
                        if (depth == 0 && symbol_type != Some(SymbolType::LeftParen))
                            || (depth == 1 && symbol_type == Some(SymbolType::RightParen))
                        {
                            depth = 0;
                            for token in &mut line[first..=item] {
                                token.subscript = true;
                            }
                            start = None;
                        } else if symbol_type == Some(SymbolType::LeftParen) {
                            depth += 1;
                        } else if symbol_type == Some(SymbolType::RightParen) {
                            depth -= 1;
                        }
                    }
                }
            }
        }
    }

    fn covering_position(&self, (line, item): Position, ignore_left: bool) -> Option<Position> {
        let column = self.spec[line][item].column;
        let line = self.lines_above(line).find(|&above| {
            let tokens = &self.spec[above];
            let first = usize::from(ignore_left && self.left_comment(above));
            tokens
                .get(first)
                .is_some_and(|token| token.column <= column)
        })?;
        let tokens = &self.spec[line];
        let mut item = 0;
        let mut non_subscript = 0;
        let mut dash_found = tokens[0].kind == Kind::Dashes;
        while !dash_found && item + 1 < tokens.len() && tokens[item + 1].column <= column {
            if tokens[item + 1].kind == Kind::Dashes {
                dash_found = true;
            }
            item += 1;
            if !tokens[item].subscript {
                non_subscript = item;
            }
        }
        (!dash_found).then_some((line, non_subscript))
    }

    fn lines_above(&self, line: usize) -> impl Iterator<Item = usize> + '_ {
        (0..line).rev().take_while(|&i| {
            self.spec[i]
                .first()
                .is_none_or(|token| token.kind != Kind::Prolog)
        })
    }

    fn left_comment(&self, line: usize) -> bool {
        self.spec[line].len() > 1 && self.spec[line][0].is_comment()
    }

    fn right_comment(&self, (line, item): Position) -> bool {
        item + 1 == self.spec[line].len() && self.spec[line][item].is_comment()
    }

    fn first_after_left_comment(&self, (line, item): Position) -> bool {
        item == 0 || (item == 1 && self.spec[line][0].is_comment())
    }

    fn blocking_position(&self, position: Position) -> Option<Position> {
        let column = self.token(position).column;
        self.lines_above(position.0).find_map(|above| {
            self.spec[above]
                .iter()
                .enumerate()
                .skip(usize::from(self.left_comment(above)))
                .find(|(_, token)| token.column >= column && !token.subscript)
                .map(|(item, _)| (above, item))
        })
    }

    fn align_right_comment(&mut self, position: Position) {
        let blocking = self.blocking_position(position);
        if is_multi_continuation(self.token(position)) {
            if let Some(above) = blocking {
                let token = self.token(above);
                let start = if token.kind == Kind::Comment(CommentKind::BeginMulti) {
                    Some(above)
                } else {
                    token.above_align
                };
                self.token_mut(position).above_align = start;
                self.token_mut(above).below_align = Some(position);
            }
        } else if let Some(above) = blocking
            && self.right_comment(above)
            && self.token(above).column == self.token(position).column
            && self
                .token(above)
                .above_align
                .map_or(above.1 > 0, |start| self.token(start).below_align.is_some())
        {
            self.token_mut(position).above_align =
                Some(self.token(above).above_align.unwrap_or(above));
            self.token_mut(above).below_align = Some(position);
        } else if self.first_after_left_comment(position) {
            self.token_mut(position).above_align = self.covering_position(position, true);
        }
    }

    fn find_alignments(&mut self) {
        self.set_subscripts();
        for line in self.first_line()..self.spec.len() {
            if self.spec[line]
                .first()
                .is_some_and(|token| token.kind == Kind::Epilog)
            {
                break;
            }
            let mut prev_infix_inner = false;
            for item in 0..self.spec[line].len() {
                let position = (line, item);
                if self.spec[line][item].subscript {
                    prev_infix_inner = false;
                    continue;
                }
                if self.right_comment(position) {
                    self.align_right_comment(position);
                    prev_infix_inner = false;
                }
                if prev_infix_inner {
                    let left_above = self.spec[line][item - 1]
                        .above_align
                        .expect("an infix-inner aligned token to the left");
                    if left_above.1 + 1 < self.spec[left_above.0].len() {
                        let after = (left_above.0, left_above.1 + 1);
                        if self.covering_position(position, true) == Some(after)
                            && !self.token(after).is_comment()
                            && self.token(position).column == self.token(after).column
                        {
                            self.token_mut(position).above_align = Some(after);
                        }
                    }
                    prev_infix_inner = false;
                } else if item == 0 && self.left_comment(line) {
                    self.token_mut(position).above_align = self.covering_position(position, false);
                } else if self.first_after_left_comment(position)
                    && (item != 0 || !self.token(position).is_comment())
                {
                    self.token_mut(position).above_align = self.covering_position(position, true);
                } else {
                    let covering = self.covering_position(position, true);
                    let class = |token: &Token| token.symbol().map_or(0, |s| s.alignment_type);
                    let token_class = class(self.token(position));
                    let same_column = covering.is_some_and(|cover| {
                        self.token(cover).column == self.token(position).column
                    });
                    if let Some(cover) = covering
                        && same_column
                        && token_class != 0
                        && token_class == class(self.token(cover))
                    {
                        self.token_mut(cover).below_align = Some(position);
                        self.token_mut(position).above_align =
                            Some(self.token(cover).above_align.unwrap_or(cover));
                        prev_infix_inner = true;
                    } else if let Some(cover) = covering
                        && (item == 1 || (item == 2 && self.left_comment(line)))
                        && same_column
                        && self.spec[line][item - 1]
                            .symbol()
                            .is_some_and(|symbol| symbol.symbol_type == SymbolType::Infix)
                        && self.spec[line][item - 1].above_align.is_some()
                    {
                        let left_above = self.spec[line][item - 1].above_align.expect("checked");
                        if left_above.0 == cover.0 && left_above.1 + 1 == cover.1 {
                            self.token_mut(position).above_align = Some(cover);
                        } else if self.first_after_left_comment(cover) {
                            self.token_mut(position).above_align = Some(cover);
                            self.token_mut(cover).below_align = Some(position);
                        }
                    }
                }
            }
        }
        for line in 0..self.spec.len() {
            for item in 0..self.spec[line].len() {
                if let Some(above) = self.spec[line][item].above_align {
                    if item > 0 {
                        self.spec[line][item].is_alignment_point = true;
                    }
                    if above.1 != 0 {
                        self.token_mut(above).is_alignment_point = true;
                    }
                }
                if let Some(below) = self.spec[line][item].below_align {
                    if item > 0 {
                        self.spec[line][item].is_alignment_point = true;
                    }
                    // TLATeX tests the line here where the item is meant.
                    if below.0 != 0 {
                        self.token_mut(below).is_alignment_point = true;
                    }
                }
            }
        }
    }

    fn builtin_tex(&self, line: usize, item: usize, in_sub: &mut bool, out: &mut String) {
        let token = &self.spec[line][item];
        let symbol = token.symbol().expect("a built-in symbol");
        let next_is_sub = self.spec[line]
            .get(item + 1)
            .is_some_and(|next| next.subscript);
        if !*in_sub
            && (symbol.symbol_type == SymbolType::Subscripted || token.string == "^")
            && next_is_sub
        {
            *in_sub = true;
            if symbol.symbol_type == SymbolType::Subscripted {
                out.push(' ');
                out.push_str(symbol.tex);
                out.push_str("_{");
            } else {
                out.push_str(" ^{");
            }
        } else {
            out.push(' ');
            out.push_str(symbol.tex);
        }
    }

    fn total_indent(&self, (line, item): Position) -> f32 {
        let mut value = 0.0_f32;
        for token in &self.spec[line][..=item] {
            value += token.pre_space;
        }
        value + self.spec[line][item].dist_from_margin
    }
}

fn is_multi_continuation(token: &Token) -> bool {
    matches!(
        token.kind,
        Kind::Comment(CommentKind::Multi | CommentKind::Null)
    )
}

mod output;
pub use output::{alignment_file, latex_file};

/// `LaTeXOutput.SetDimensions`: reads each alignment point's distance from the margin from the
/// log LaTeX wrote for the alignment file, and sets the space before each token.
pub fn set_dimensions(module: &mut Module, log: &str) -> Result<(), NotYet> {
    for text in log.lines() {
        let Some(rest) = text.strip_prefix("\\%{") else {
            continue;
        };
        let parsed = (|| {
            let (line, rest) = rest.split_once("}{")?;
            let (item, rest) = rest.split_once("}{")?;
            let (dist, _) = rest.split_once('p')?;
            Some((
                line.parse::<usize>().ok()?,
                item.parse::<usize>().ok()?,
                dist,
            ))
        })();
        let Some((line, item, dist)) = parsed else {
            return Err(NotYet::new("a LaTeX log line TLATeX doesn't expect"));
        };
        let Some(token) = module
            .spec
            .get_mut(line)
            .and_then(|tokens| tokens.get_mut(item))
        else {
            return Err(NotYet::new("a LaTeX log that names no token"));
        };
        token.dist_from_margin = string_to_float(dist);
    }
    let mut positions: Vec<(usize, usize, usize)> = Vec::new();
    for (line, tokens) in module.spec.iter().enumerate() {
        for (item, token) in tokens.iter().enumerate() {
            positions.push((line, item, token.column));
        }
    }
    positions.sort_by_key(|&(line, _, column)| (column, line));
    for (line, item, _) in positions {
        let position = (line, item);
        if module.token(position).below_align.is_some() {
            let own = module.total_indent(position);
            let mut max = own;
            let mut below = module.token(position).below_align;
            while let Some(next) = below {
                let indent = module.total_indent(next);
                if indent > max {
                    max = indent;
                }
                below = module.token(next).below_align;
            }
            module.token_mut(position).pre_space = max - own;
            let gap = |(line, item): Position| -> Option<i64> {
                (!module.first_after_left_comment((line, item))).then(|| {
                    let left = &module.spec[line][item - 1];
                    module.spec[line][item].column as i64 - (left.column + left.width()) as i64
                })
            };
            let mut extra = gap(position).unwrap_or(i64::from(i32::MAX));
            let mut below = module.token(position).below_align;
            while let Some(next) = below {
                if let Some(space) = gap(next)
                    && space < extra
                {
                    extra = space;
                }
                below = module.token(next).below_align;
            }
            if extra == i64::from(i32::MAX) {
                extra = 0;
            }
            extra -= 1;
            if extra > 0 {
                module.token_mut(position).pre_space += module.left_space(extra);
            }
        }
        let saved = module.token(position).pre_space;
        match module.token(position).above_align {
            None => {
                if item == 0 {
                    module.token_mut(position).pre_space =
                        module.left_space(module.token(position).column as i64);
                } else if item == 1 && module.left_comment(line) {
                    module.token_mut(position).pre_space = module
                        .left_space(module.token(position).column as i64)
                        - module.spec[line][0].pre_space;
                } else {
                    let left = &module.spec[line][item - 1];
                    let extra = module.spec[line][item].column as i64
                        - (left.column + left.width()) as i64
                        - 1;
                    if extra > 0 {
                        module.token_mut(position).pre_space = module.left_space(extra);
                    }
                }
                if module.token(position).pre_space < saved {
                    module.token_mut(position).pre_space = saved;
                }
            }
            Some(above) => {
                module.token_mut(position).pre_space = 0.0;
                let space = module.total_indent(above) - module.total_indent(position)
                    + module.left_space(
                        module.token(position).column as i64 - module.token(above).column as i64,
                    );
                let token = module.token_mut(position);
                token.pre_space = space.max(saved);
                if token.pre_space < 0.0 {
                    token.pre_space = 0.0;
                }
            }
        }
    }
    Ok(())
}
