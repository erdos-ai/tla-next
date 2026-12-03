use std::fmt::Write;

use crate::comment_text::{self, CKind, CToken};
use crate::symbols::{self, SymbolType};
use crate::{
    CommentKind, Kind, Module, break_string_out, float_to_string, proof_step_string, texify,
    texify_ident,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CommentType {
    OneLine,
    ZeroWidth,
    Paragraph,
    RightMulti,
}

impl CommentType {
    fn has_paragraphs(self) -> bool {
        matches!(self, Self::Paragraph | Self::RightMulti)
    }
}

fn is_align_token(text: &str) -> bool {
    matches!(
        text,
        "=>" | "\\cdot"
            | "<=>"
            | "\\equiv"
            | "~>"
            | "-+->"
            | "\\ll"
            | "\\gg"
            | "\\"
            | "\\cap"
            | "\\intersect"
            | "\\cup"
            | "\\union"
            | "/\\"
            | "\\/"
            | "\\land"
            | "\\lor"
            | "\\X"
            | "-"
            | "+"
            | "*"
            | "^"
            | "|"
            | "||"
            | "&"
            | "&&"
            | "++"
            | "--"
            | "**"
            | "^^"
            | "|-"
            | "|="
            | "-|"
            | "=|"
            | "<:"
            | ":>"
            | ":="
            | "::="
            | "(+)"
            | "(-)"
            | "\\oplus"
            | "\\ominus"
            | "(.)"
            | "\\odot"
            | "(/)"
            | "\\oslash"
            | "(\\X)"
            | "\\otimes"
            | "\\uplus"
            | "\\sqcap"
            | "\\sqcup"
            | "\\div"
            | "\\star"
            | "\\o"
            | "\\circ"
            | "\\bigcirc"
            | "\\bullet"
            | "\\in"
            | "\\notin"
            | "="
            | "#"
            | "/="
            | "<"
            | ">"
            | "=<"
            | ">="
            | "\\prec"
            | "\\succ"
            | "\\preceq"
            | "\\succeq"
            | "\\sim"
            | "\\simeq"
            | "\\approx"
            | "\\doteq"
            | "\\asymp"
            | "\\sqsubset"
            | "\\sqsupset"
            | "\\sqsubseteq"
            | "\\sqsupseteq"
            | "\\propto"
            | ":"
            | "->"
            | "|->"
            | "<-"
            | "=="
            | "ELSE"
            | "THEN"
            | "LET"
            | "IN"
            | "[]"
            | ".."
            | "..."
            | "$"
            | "$$"
            | "%"
            | "%%"
            | "##"
            | "@@"
            | "\\times"
            | "\\leq"
            | "\\geq"
            | "\\mod"
            | "\\wr"
            | "\\cong"
            | "-."
            | "@"
    )
}

fn adjacent(tokens: &[CToken], item: usize) -> bool {
    item > 0 && item < tokens.len() && tokens[item - 1].adjacent(&tokens[item])
}

fn touches_both(tokens: &[CToken], item: usize) -> bool {
    adjacent(tokens, item) && adjacent(tokens, item + 1)
}

fn aligned(left: &[CToken], right: &[CToken]) -> bool {
    let mut next = 0;
    for (i, token) in left.iter().enumerate() {
        if !(is_align_token(&token.text) || token.kind == CKind::Repeat) || touches_both(left, i) {
            continue;
        }
        while next < right.len() && right[next].column <= token.column {
            let index = next;
            next += 1;
            let other = &right[index];
            if other.column == token.column && other.same_text(token) && !touches_both(right, index)
            {
                return true;
            }
        }
    }
    false
}

fn table_column(line: &[CToken], item: usize) -> Option<usize> {
    let token = line.get(item)?;
    let prev = &line[item - 1];
    let gap = token.column.saturating_sub(prev.column + prev.width());
    (gap >= 2
        || (gap == 1 && prev.kind == CKind::Builtin && !matches!(prev.text.as_str(), "." | ",")))
    .then_some(token.column)
}

fn one_line_paragraphs(lines: &[Vec<CToken>]) -> Vec<bool> {
    let mut single = vec![false; lines.len()];
    let mut prev_aligned = false;
    for (i, tokens) in lines.iter().enumerate() {
        let next = lines.get(i + 1).map_or(&[][..], Vec::as_slice);
        let this_aligned = aligned(tokens, next);
        single[i] = this_aligned
            || tokens.iter().all(|t| t.is_tla)
            || (prev_aligned && !next.is_empty() && tokens[0].column > next[0].column);
        prev_aligned = this_aligned;
    }
    for (i, tokens) in lines.iter().enumerate() {
        if let (Some(a), Some(b)) = (
            tokens.first(),
            lines.get(i + 1).and_then(|line| line.first()),
        ) {
            let same_label = a.same_text(b)
                && a.is_tla == b.is_tla
                && (a.kind != CKind::Ident || (a.text.len() >= 4 && a.is_ambiguous) || a.is_tla);
            if same_label || (a.kind == CKind::Number && b.kind == CKind::Number) {
                single[i] = true;
                if lines.get(i + 2).is_none_or(Vec::is_empty) {
                    single[i + 1] = true;
                }
            }
        }
        if tokens.iter().all(|t| t.kind == CKind::Repeat) {
            single[i] = true;
        }
    }
    for item in 1..=5 {
        let mut row = 0;
        while row < lines.len() {
            let start = row;
            row += 1;
            if let Some(col) = table_column(&lines[start], item) {
                while row < lines.len() && table_column(&lines[row], item) == Some(col) {
                    row += 1;
                }
                if row - start >= 3 {
                    single[start..row - 1].fill(true);
                    if lines.get(row).is_none_or(Vec::is_empty) {
                        single[row - 1] = true;
                    }
                }
            }
        }
    }
    single
}

#[derive(Default)]
struct Paragraph {
    pop: usize,
    nest: bool,
    label: Option<usize>,
    first_indent: usize,
    hanging_indent: usize,
}

#[derive(Default)]
enum Line {
    Blank,
    #[default]
    Continue,
    Start(Paragraph),
}

const MARGIN_LEVELS: usize = 200;

pub(super) fn needs_validation(module: &Module) -> bool {
    if module.spec.iter().flatten().any(|t| {
        matches!(t.kind, Kind::Comment(_) | Kind::Prolog | Kind::Epilog)
            && (t.string.contains("`.") || t.string.contains("`~"))
    }) {
        return true;
    }
    let is_paragraph_line = |token: &crate::Token| {
        matches!(
            token.kind,
            Kind::Prolog | Kind::Epilog | Kind::Comment(CommentKind::Par | CommentKind::Multi)
        )
    };
    module.spec.len() >= MARGIN_LEVELS
        && module
            .spec
            .split(|line| !line.is_empty() && !line.iter().any(is_paragraph_line))
            .any(|block| {
                block.len() >= MARGIN_LEVELS
                    && block
                        .iter()
                        .flatten()
                        .any(|token| token.column + token.string.len() >= MARGIN_LEVELS)
            })
}

fn paragraphs(lines: &[Vec<CToken>], margin: usize) -> Option<Vec<Line>> {
    let single = one_line_paragraphs(lines);
    let mut shapes = Vec::with_capacity(lines.len());
    let mut margins = vec![margin];
    while shapes.len() < lines.len() {
        let i = shapes.len();
        let tokens = &lines[i];
        let Some(first) = tokens.first() else {
            shapes.push(Line::Blank);
            continue;
        };
        let mut par = Paragraph::default();
        let mut end = i + 1;
        let special = first.kind == CKind::Verb || (first.kind == CKind::Tex && tokens.len() == 1);
        let mut new_margin = first.column;
        if special {
            while lines
                .get(end)
                .and_then(|line| line.first())
                .is_some_and(|t| t.kind == first.kind)
            {
                end += 1;
            }
        } else if !single[i]
            && end < lines.len()
            && !single[end]
            && let Some(next) = lines[end].first()
            && next.column >= first.column
        {
            new_margin = next.column;
            end += 1;
            while end < lines.len()
                && !single[end]
                && lines[end].first().is_some_and(|t| t.column == new_margin)
            {
                end += 1;
            }
        }
        if first.kind == CKind::Verb {
            par.pop = margins.len() - 1;
            margins.truncate(1);
        } else {
            while *margins.last().unwrap() > new_margin.min(first.column) {
                margins.pop();
                par.pop += 1;
            }
            let prior = *margins.last().unwrap();
            par.first_indent = first.column - prior;
            if !special {
                par.nest = prior != new_margin;
                if par.nest {
                    if margins.len() == MARGIN_LEVELS {
                        return None;
                    }
                    margins.push(new_margin);
                }
                if first.column < new_margin {
                    par.label = tokens
                        .iter()
                        .rposition(|t| t.column <= new_margin)
                        .filter(|&item| tokens[item].column == new_margin);
                }
                par.hanging_indent = if let Some(item) = par.label {
                    let prev = &tokens[item - 1];
                    new_margin.saturating_sub(prev.column + prev.width())
                } else {
                    new_margin - first.column
                };
            }
        }
        shapes.push(Line::Start(par));
        shapes.resize_with(end, Line::default);
    }
    Some(shapes)
}

fn left_space(columns: usize, pt_size: i32) -> String {
    float_to_string(2.5 * columns as f32 * pt_size as f32 / 10.0, 2)
}

fn separate_math_words(prev: &CToken, token: &CToken) -> bool {
    prev.is_tla
        && token.is_tla
        && token.kind != CKind::RightQuote
        && prev.kind != CKind::LeftQuote
        && matches!(
            token.symbol_type(),
            None | Some(SymbolType::Prefix | SymbolType::Keyword)
        )
        && matches!(
            prev.symbol_type(),
            None | Some(SymbolType::Postfix | SymbolType::Keyword)
        )
}

fn token_tex(token: &CToken, repeat_on_own_line: bool, continuing: bool, more: bool) -> String {
    let text = &token.text;
    match token.kind {
        CKind::Builtin if token.is_tla => {
            let mut tex = symbols::get(text).expect("a built-in token").tex.to_owned();
            if text.len() > 1 && text.ends_with('_') {
                tex.push_str("\\_");
            }
            tex
        }
        CKind::Builtin => comment_text::ambiguous_tex(text)
            .unwrap_or("null")
            .to_owned(),
        CKind::Number | CKind::Other => texify(text),
        CKind::String => format!("\\@w{{{}}}", texify(text)),
        CKind::ProofStep => proof_step_string(text),
        CKind::Ident => texify_ident(text),
        CKind::Repeat => {
            let (command, _) =
                comment_text::repeat_char(text.as_bytes()[0]).expect("a repeat token");
            let mut tex = if command.is_empty() {
                texify(text)
            } else {
                format!("{command}{{{}}}", token.width())
            };
            if repeat_on_own_line {
                if continuing {
                    tex.insert_str(0, "{\\par}");
                }
                if more {
                    tex.push_str("{\\par}");
                }
            }
            tex
        }
        CKind::LeftQuote | CKind::RightQuote => {
            let quote = if token.kind == CKind::LeftQuote {
                "``"
            } else {
                "''"
            };
            if token.is_tla {
                format!("\\mbox{{{quote}}}")
            } else {
                quote.to_owned()
            }
        }
        CKind::Tex => text.clone(),
        CKind::Verb => texify(text),
    }
}

struct Writer<'a> {
    out: &'a mut String,
    text: String,
    math: bool,
    verbatim: bool,
    paragraph: bool,
}

impl Writer<'_> {
    fn flush(&mut self) {
        if !self.text.is_empty() {
            break_string_out(self.out, &self.text);
            self.text.clear();
        }
    }

    fn close_math(&mut self, suffix: &str) {
        if self.math {
            self.text.push('}');
            self.text.push_str(suffix);
            self.math = false;
        }
    }

    fn close_paragraph(&mut self) {
        if !self.paragraph {
            return;
        }
        self.close_math("%");
        self.flush();
        if self.verbatim {
            self.out.push_str("\\end{verbatim}\n\\end{minipage}\n");
            self.verbatim = false;
        }
        self.out.push_str("\\end{cpar}%\n");
        self.paragraph = false;
    }

    fn verb(&mut self, token: &CToken, start_of_line: bool) {
        self.close_math("");
        if start_of_line {
            if !self.verbatim {
                self.out
                    .push_str("\\begin{minipage}[t]{\\linewidth}\n\\begin{verbatim}\n");
                self.verbatim = true;
                self.text.extend(std::iter::repeat_n(' ', token.column));
            }
            writeln!(self.out, "{}{}", self.text, token.text).unwrap();
            self.text.clear();
        } else {
            self.text.push_str(&texify(&token.text));
        }
    }
}

pub(crate) fn write_comment(
    out: &mut String,
    lines: &[String],
    kind: CommentType,
    indent_or_width: f32,
    module: &Module,
    quotes: &mut comment_text::QuoteState,
) {
    if lines.is_empty() {
        return;
    }
    let tokens = comment_text::tokens(module, lines, quotes);
    let margin = tokens
        .iter()
        .filter_map(|row| row.first().map(|t| t.column))
        .min()
        .unwrap_or(999)
        .min(999);
    let pt = module.options.pt_size;
    let shapes = if kind.has_paragraphs() {
        let Some(shapes) = paragraphs(&tokens, margin) else {
            quotes
                .error
                .get_or_insert("TLATeX's limit of 200 nested comment margins");
            return;
        };
        shapes
    } else {
        (0..tokens.len()).map(|_| Line::Continue).collect()
    };
    let start = shapes.iter().position(|s| !matches!(s, Line::Blank));
    let end = shapes.iter().rposition(|s| !matches!(s, Line::Blank));
    let Some((mut line, end)) = start
        .zip(end)
        .filter(|_| kind.has_paragraphs() || !tokens[0].is_empty())
    else {
        if kind == CommentType::OneLine {
            out.push_str("\\@y{}%\n");
        }
        return;
    };

    match kind {
        CommentType::OneLine | CommentType::ZeroWidth => {
            out.push_str(if kind == CommentType::OneLine {
                "\\@y{"
            } else {
                "\\@z{"
            });
            let column = tokens[0][0].column;
            if column > 0 {
                write!(out, "\\@s{{{}}}", left_space(column - 1, pt)).unwrap();
            }
            out.push_str("%\n");
        }
        CommentType::Paragraph => {
            let indent = if indent_or_width < -1.0 {
                left_space(margin, pt)
            } else {
                float_to_string(indent_or_width, 2)
            };
            writeln!(out, "\\begin{{lcom}}{{{indent}}}%").unwrap();
        }
        CommentType::RightMulti => writeln!(
            out,
            "\\begin{{mcom}}{{{}}}%",
            float_to_string(indent_or_width, 2)
        )
        .unwrap(),
    }
    let mut writer = Writer {
        out,
        text: String::new(),
        math: false,
        verbatim: false,
        paragraph: false,
    };
    while line <= end {
        let mut label = None;
        match &shapes[line] {
            Line::Blank => {
                writer.close_paragraph();
                let blanks = shapes[line..]
                    .iter()
                    .take_while(|s| matches!(s, Line::Blank))
                    .count();
                writeln!(
                    writer.out,
                    "\\vshade{{{}}}%",
                    float_to_string(5.0 * blanks as f32, 2)
                )
                .unwrap();
                line += blanks;
                continue;
            }
            Line::Start(par) => {
                writer.close_paragraph();
                let flag = |b| if b { "T" } else { "F" };
                label = par.label;
                writeln!(
                    writer.out,
                    "\\begin{{cpar}}{{{}}}{{{}}}{{{}}}{{{}}}{{{}}}{{{}%",
                    par.pop,
                    flag(par.nest),
                    flag(label.is_some()),
                    left_space(par.first_indent, pt),
                    left_space(par.hanging_indent, pt),
                    if label.is_some() { "" } else { "}" }
                )
                .unwrap();
                writer.paragraph = true;
            }
            Line::Continue => {}
        }
        let row = &tokens[line];
        for (item, token) in row.iter().enumerate() {
            let at_label = Some(item) == label;
            if at_label {
                writer.close_math("");
                writer.text.push_str("}%");
                writer.flush();
                label = None;
            }
            if token.kind == CKind::Verb {
                let verbatim_block = kind.has_paragraphs() && label.is_none() && item == 0;
                if verbatim_block && writer.math {
                    quotes.error.get_or_insert(
                        "TLATeX's assertion for a verbatim line after a math expression",
                    );
                }
                writer.verb(token, verbatim_block);
                continue;
            }
            if writer.verbatim {
                writer.out.push_str("\\end{verbatim}%\n\\end{minipage}\n");
                writer.verbatim = false;
            }
            if !token.is_tla || token.kind == CKind::Tex {
                writer.close_math("");
            }
            let beginning = matches!(shapes[line], Line::Start(_)) && (item == 0 || at_label);
            if !beginning && !adjacent(row, item) {
                let prev = if item != 0 {
                    Some(&row[item - 1])
                } else {
                    line.checked_sub(1).and_then(|i| tokens[i].last())
                };
                let gap = if item > 0 {
                    token
                        .column
                        .saturating_sub(row[item - 1].column + row[item - 1].width())
                } else {
                    0
                };
                if gap >= 5 {
                    write!(writer.text, "\\@s{{{}}}", left_space(gap, pt)).unwrap();
                } else if prev.is_some_and(|p| separate_math_words(p, token)) {
                    writer.text.push_str("} \\ensuremath{");
                } else {
                    writer.text.push(' ');
                }
            }
            if !writer.math && token.is_tla {
                writer.text.push_str("\\ensuremath{");
                writer.math = true;
            }
            if !token.write_surrogate(&mut writer.text) {
                writer.text.push_str(&token_tex(
                    token,
                    row.len() == 1,
                    matches!(shapes[line], Line::Continue),
                    matches!(shapes.get(line + 1), Some(Line::Continue)),
                ));
            }
        }
        writer.flush();
        line += 1;
    }
    writer.close_paragraph();
    writer.close_math("");
    match kind {
        CommentType::OneLine | CommentType::ZeroWidth => {
            writer.text.push_str("}%");
            writer.flush();
        }
        CommentType::Paragraph => writer.out.push_str("\\end{lcom}%\n"),
        CommentType::RightMulti => writer.out.push_str("\\end{mcom}%\n"),
    }
}
