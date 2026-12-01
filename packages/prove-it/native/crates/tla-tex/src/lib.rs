//! TLATeX's `tla2tex.TLA`, which typesets a TLA+ module as LaTeX (`tlatools/src/tla2tex`).
//!
//! TLATeX aligns what the module's author lined up in columns. It writes an alignment file that
//! puts each token that aligns at its place, has LaTeX measure how far each sits from the margin,
//! reads the widths back from LaTeX's log, and writes the module with the space before each token
//! that keeps the columns. LaTeX's measures are the only input besides the module, so
//! [`alignment_file`] and [`latex_file`] are pure, and whoever runs LaTeX hands its log to
//! [`set_dimensions`].
//!
//! Comments, PlusCal, and text around the module go through TLATeX's comment formatter, which
//! isn't ported: such a module declines.

mod symbols;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    BuiltIn,
    Number,
    String,
    Ident,
    Dashes,
    EndModule,
    ProofStep,
}

/// A position in the token grid: (line, item).
type Position = (usize, usize);

#[derive(Clone, Debug)]
pub struct Token {
    string: String,
    column: usize,
    kind: Kind,
    above_align: Option<Position>,
    below_align: Option<Position>,
    pre_space: f32,
    subscript: bool,
    is_alignment_point: bool,
    dist_from_margin: f32,
    /// A proof step's `needsSpace`.
    needs_space: bool,
}

impl Token {
    fn new(string: String, column: usize, kind: Kind) -> Self {
        Token {
            string,
            column,
            kind,
            above_align: None,
            below_align: None,
            pre_space: 0.0,
            subscript: false,
            is_alignment_point: false,
            dist_from_margin: 0.0,
            needs_space: false,
        }
    }

    /// `Token.getWidth`: a string's width counts its quotes.
    fn width(&self) -> usize {
        match self.kind {
            Kind::String => self.string.len() + 2,
            _ => self.string.len(),
        }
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
        }
    }
}

/// A tokenized module, with its alignments found.
pub struct Module {
    spec: Vec<Vec<Token>>,
    options: Options,
}

/// Tokenizes `text` and finds its alignments, as `TokenizeSpec.Tokenize` and
/// `FindAlignments.FindAlignments` do.
pub fn parse(text: &str, options: Options) -> Result<Module, NotYet> {
    let spec = tokenize::tokenize(text)?;
    let mut module = Module { spec, options };
    module.find_alignments();
    Ok(module)
}

/// `Misc.stringToFloat`, for a decimal of at most 18 digits.
fn string_to_float(text: &str) -> f32 {
    parse_float(text).unwrap_or(0.0)
}

/// `Misc.stringToFloat`, or `None` where Java's `Long.parseLong` throws. A text of more than 18
/// digits, or of none, is `None` too, as TLATeX handles those apart.
pub fn parse_float(text: &str) -> Option<f32> {
    let digits = text.replacen('.', "", 1);
    if digits.is_empty() || digits.len() > 18 {
        return None;
    }
    let value = parse_long(&digits)?;
    match text.find('.') {
        None => Some(value as f32),
        Some(point) => Some(value as f32 / 10_i64.pow((digits.len() - point) as u32) as f32),
    }
}

/// Java's `Long.parseLong`: an optional sign and ASCII digits.
fn parse_long(text: &str) -> Option<i64> {
    let unsigned = text.strip_prefix(['-', '+']).unwrap_or(text);
    if unsigned.is_empty() || !unsigned.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

/// Java's `Float.toString` for a value of at least 10^-3 and below 10^7, or zero.
pub fn java_float(value: f32) -> Option<String> {
    if value != 0.0 && !(1e-3..1e7).contains(&value.abs()) {
        return None;
    }
    let mut text = format!("{value}");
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
    let mut text = format!("{value}");
    if !text.contains('.') {
        text.push_str(".0");
    }
    let point = text.find('.').expect("a point");
    text.truncate(text.len().min(point + places + 1));
    text
}

/// `Misc.TeXify`.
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

/// `Misc.TeXifyIdent`: an underscore is escaped, and a leading one makes a command.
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

/// `LaTeXOutput.FixString`.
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

/// `LaTeXOutput.PfStepString`.
fn proof_step_string(text: &str) -> String {
    let angle = text.find('>').expect("a proof step's >");
    format!(
        "\\@pfstepnum{{{}}}{{{}}}",
        &text[1..angle],
        &text[angle + 1..]
    )
}

/// Writes `text` as `Misc.BreakStringOut` does: lines of at most 78 characters, broken at spaces,
/// each continuation starting with a space.
fn break_string_out(out: &mut String, text: &str) {
    const MAX: usize = 78;
    let mut rest = text;
    let mut done = false;
    let mut cut = false;
    while !done && rest.len() > MAX {
        let last_space = rest[..MAX]
            .rfind(' ')
            .or_else(|| rest.find(' '))
            .map_or(-1, |index| index as i64);
        if last_space <= (MAX / 4) as i64 {
            done = true;
        } else {
            cut = true;
            let index = last_space as usize;
            let line = rest[..index].trim_start_matches(' ');
            rest = &rest[index..];
            if !line.is_empty() {
                out.push(' ');
                out.push_str(line);
                out.push('\n');
            }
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

/// `LaTeXOutput.StartLaTeXOutput`.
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
    if options.shading {
        out.push_str("\\setboolean{shading}{true}\n");
    }
    out
}

impl Module {
    /// `Parameters.LaTeXLeftSpace`: the width of `columns` spaces.
    fn left_space(&self, columns: i64) -> f32 {
        string_to_float("4.1") * columns as f32 * self.options.pt_size as f32 / 10.0
    }

    fn token(&self, (line, item): Position) -> &Token {
        &self.spec[line][item]
    }

    fn token_mut(&mut self, (line, item): Position) -> &mut Token {
        &mut self.spec[line][item]
    }

    /// The first line after the prolog, which holds only blank lines once a prolog declines.
    fn first_line(&self) -> usize {
        self.spec
            .iter()
            .position(|line| !line.is_empty())
            .unwrap_or(self.spec.len())
    }

    /// `FindAlignments.setSubscriptField`: marks the tokens of a subscript or a superscript.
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

    /// `FindAlignments.coveringPosition`: the token above `position` that covers its column.
    fn covering_position(&self, (line, item): Position) -> Option<Position> {
        let column = self.spec[line][item].column;
        let line = (0..line).rev().find(|&above| {
            self.spec[above]
                .first()
                .is_some_and(|first| first.column <= column)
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

    /// `FindAlignments.FindAlignments`, for a module without comments.
    fn find_alignments(&mut self) {
        self.set_subscripts();
        for line in self.first_line()..self.spec.len() {
            let mut prev_infix_inner = false;
            for item in 0..self.spec[line].len() {
                let position = (line, item);
                if self.spec[line][item].subscript {
                    prev_infix_inner = false;
                    continue;
                }
                if prev_infix_inner {
                    // AfterInfixInner alignment.
                    let left_above = self.spec[line][item - 1]
                        .above_align
                        .expect("an infix-inner aligned token to the left");
                    if left_above.1 + 1 < self.spec[left_above.0].len() {
                        let after = (left_above.0, left_above.1 + 1);
                        if self.covering_position(position) == Some(after)
                            && self.token(position).column == self.token(after).column
                        {
                            self.token_mut(position).above_align = Some(after);
                        }
                    }
                    prev_infix_inner = false;
                } else if item == 0 {
                    self.spec[line][0].above_align = self.covering_position(position);
                } else {
                    let covering = self.covering_position(position);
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
                        // InfixInner alignment.
                        self.token_mut(cover).below_align = Some(position);
                        self.token_mut(position).above_align =
                            Some(self.token(cover).above_align.unwrap_or(cover));
                        prev_infix_inner = true;
                    } else if let Some(cover) = covering
                        && item == 1
                        && same_column
                        && self.spec[line][0]
                            .symbol()
                            .is_some_and(|symbol| symbol.symbol_type == SymbolType::Infix)
                        && self.spec[line][0].above_align.is_some()
                    {
                        // InfixArg alignment.
                        let left_above = self.spec[line][0].above_align.expect("checked");
                        if left_above.0 == cover.0 && left_above.1 + 1 == cover.1 {
                            self.token_mut(position).above_align = Some(cover);
                        } else if cover.1 == 0 {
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

    /// The TeX of a built-in token, opening a subscript or superscript when one follows.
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

    /// `TotalIndent`: the space before the tokens of the line up to `position`, and its distance
    /// from the margin.
    fn total_indent(&self, (line, item): Position) -> f32 {
        let mut value = 0.0_f32;
        for token in &self.spec[line][..=item] {
            value += token.pre_space;
        }
        value + self.spec[line][item].dist_from_margin
    }
}

/// `LaTeXOutput.WriteAlignmentFile`: the file LaTeX measures the alignment points with.
pub fn alignment_file(module: &Module) -> String {
    let mut out = start_output(&module.options);
    let mut in_begin_module = false;
    let mut in_sub = false;
    for line in module.first_line()..module.spec.len() {
        let tokens = &module.spec[line];
        let mut out_line = String::from("\\fl{");
        for (item, token) in tokens.iter().enumerate() {
            if in_sub && !token.subscript {
                in_sub = false;
                out_line.push('}');
            }
            if token.is_alignment_point {
                out_line.push_str(&format!("}}\\al{{{line}}}{{{item}}}{{"));
            }
            match token.kind {
                Kind::BuiltIn => module.builtin_tex(line, item, &mut in_sub, &mut out_line),
                Kind::Number | Kind::Ident => {
                    out_line.push(' ');
                    out_line.push_str(&texify(&token.string));
                }
                Kind::String => {
                    out_line.push_str(&format!("\\@w{{{}}}", fix_string(&token.string)));
                }
                Kind::ProofStep => {
                    out_line.push_str(&proof_step_string(&token.string));
                    if token.needs_space {
                        out_line.push_str("\\ ");
                    }
                }
                Kind::Dashes => {
                    let dash = dash_command(tokens, item, &mut in_begin_module);
                    out_line.push_str(&format!("}}{dash}\\cl{{"));
                }
                Kind::EndModule => out_line.push_str("}\\bottombar\\cl{"),
            }
        }
        if in_sub {
            out_line.push('}');
            in_sub = false;
        }
        out_line.push('}');
        break_string_out(&mut out, &out_line);
    }
    out.push_str("\\end{document}\n");
    out
}

/// The rule a run of dashes draws: the left or right of a module's header, or a bar.
fn dash_command(tokens: &[Token], item: usize, in_begin_module: &mut bool) -> &'static str {
    if *in_begin_module {
        *in_begin_module = false;
        "\\moduleRightDash"
    } else if tokens
        .get(item + 1)
        .is_some_and(|next| next.string == "MODULE")
    {
        *in_begin_module = true;
        "\\moduleLeftDash"
    } else {
        "\\midbar"
    }
}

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
            // The token begins an inner alignment.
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
                (item >= 1).then(|| {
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

/// `LaTeXOutput.WriteLaTeXFile`: the typeset module, once [`set_dimensions`] has read LaTeX's
/// measures.
pub fn latex_file(module: &Module) -> String {
    let mut out = start_output(&module.options);
    let spec = &module.spec;
    let mut line = module.first_line();
    let mut in_begin_module = false;
    let mut in_sub = false;
    while line < spec.len() {
        if spec[line].is_empty() {
            let mut blank = 0;
            while line < spec.len() && spec[line].is_empty() {
                blank += 1;
                line += 1;
            }
            let space = string_to_float("8.0") * blank as f32;
            out.push_str(&format!("\\@pvspace{{{}pt}}%\n", float_to_string(space, 2)));
            continue;
        }
        let mut out_line = String::from("\\@x{");
        if module.options.line_numbers {
            out_line.push_str(&format!(
                "\\makebox[0pt][r]{{\\scriptsize {}\\hspace{{1em}}}}",
                line + 1
            ));
        }
        for (item, token) in spec[line].iter().enumerate() {
            if in_sub && !token.subscript {
                in_sub = false;
                out_line.push('}');
            }
            if token.pre_space >= string_to_float("0.01") {
                out_line.push_str(&format!("\\@s{{{}}}", float_to_string(token.pre_space, 2)));
            }
            match token.kind {
                Kind::BuiltIn => module.builtin_tex(line, item, &mut in_sub, &mut out_line),
                Kind::Number => {
                    out_line.push(' ');
                    out_line.push_str(&texify(&token.string));
                }
                Kind::Ident => {
                    out_line.push(' ');
                    out_line.push_str(&texify_ident(&token.string));
                }
                Kind::String => {
                    out_line.push_str(&format!("\\@w{{{}}}", fix_string(&token.string)));
                }
                Kind::ProofStep => {
                    out_line.push_str(&proof_step_string(&token.string));
                    if token.needs_space {
                        out_line.push_str("\\ ");
                    }
                }
                Kind::Dashes => {
                    let dash = dash_command(&spec[line], item, &mut in_begin_module);
                    out_line.push_str(&format!("}}{dash}\\@xx{{"));
                }
                Kind::EndModule => out_line.push_str("}\\bottombar\\@xx{"),
            }
        }
        if in_sub {
            out_line.push('}');
            in_sub = false;
        }
        out_line.push_str("}%");
        break_string_out(&mut out, &out_line);
        line += 1;
    }
    out.push_str("\\end{document}\n");
    out
}
