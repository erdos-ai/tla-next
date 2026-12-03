use super::{
    CommentKind, Kind, Module, Position, Token, break_string_out, fix_string, float_to_string,
    is_multi_continuation, proof_step_string, start_output, string_to_float, texify, texify_ident,
};
use crate::comment_text::QuoteState;
use crate::format_comments::{CommentType, write_comment};

/// `LaTeXOutput.WriteAlignmentFile`: the file LaTeX measures the alignment points with.
pub fn alignment_file(module: &Module) -> String {
    let (out, quotes) = render_alignment(module);
    let _ = module.alignment_quotes.set(quotes);
    out
}

fn render_alignment(module: &Module) -> (String, QuoteState) {
    let mut quotes = QuoteState::default();
    let mut out = start_output(&module.options);
    if module.options.shading {
        out.push_str("\\setboolean{shading}{true}\n");
    }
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
                Kind::Comment(CommentKind::OneLine) if item != 0 => {
                    out_line.push('%');
                    break_string_out(&mut out, &out_line);
                    out_line.clear();
                    write_comment(
                        &mut out,
                        std::slice::from_ref(&token.string),
                        CommentType::OneLine,
                        0.0,
                        module,
                        &mut quotes,
                    );
                }
                Kind::Comment(_) | Kind::Epilog | Kind::Prolog => {}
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
    (out, quotes)
}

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

fn write_prolog(out: &mut String, module: &Module, quotes: &mut QuoteState) -> Position {
    let spec = &module.spec;
    let mut line = spec
        .iter()
        .position(|tokens| !tokens.is_empty())
        .unwrap_or(spec.len());
    let mut item = 0;
    if spec
        .get(line)
        .and_then(|tokens| tokens.first())
        .is_some_and(|token| token.kind == Kind::Prolog)
    {
        let mut lines = Vec::new();
        while let Some(tokens) = spec.get(line) {
            if let Some(first) = tokens.first() {
                if first.kind != Kind::Prolog {
                    break;
                }
                lines.push(first.string.clone());
                if tokens.len() > 1 {
                    item = 1;
                    break;
                }
            } else {
                lines.push(String::new());
            }
            line += 1;
        }
        if module.options.print_prolog {
            write_comment(out, &lines, CommentType::Paragraph, 0.0, module, quotes);
        }
    }
    (line, item)
}

fn write_paragraph(
    out: &mut String,
    module: &Module,
    position: Position,
    quotes: &mut QuoteState,
) -> usize {
    let token = module.token(position);
    let mut lines = vec![format!("{}{}", " ".repeat(token.column + 2), token.string)];
    let mut line = position.0;
    while let Some(tokens) = module.spec.get(line + 1) {
        match tokens.first() {
            None => lines.push(String::new()),
            Some(token) if token.kind == Kind::Comment(CommentKind::Par) => {
                lines.push(token.string.clone())
            }
            Some(_) => break,
        }
        line += 1;
    }
    write_comment(out, &lines, CommentType::Paragraph, -2.0, module, quotes);
    line
}

fn write_box(
    out: &mut String,
    out_line: &mut String,
    module: &Module,
    start: Position,
    quotes: &mut QuoteState,
) -> usize {
    let mut lines = Vec::new();
    let mut last = start;
    let mut whole_lines = start.1 == 0;
    while let Some(next) = module.token(last).below_align {
        let token = module.token(next);
        match token.kind {
            Kind::Comment(CommentKind::Multi) => lines.push(token.string.clone()),
            Kind::Comment(CommentKind::Null) => {
                whole_lines &= next.1 == 0;
                last = next;
                break;
            }
            _ => break,
        }
        whole_lines &= next.1 == 0;
        last = next;
    }
    let indent = module.total_indent(start);
    if whole_lines {
        write_comment(out, &lines, CommentType::Paragraph, indent, module, quotes);
        last.0
    } else {
        end_line(out, out_line);
        let width = module.options.text_width as f32 - indent;
        write_comment(out, &lines, CommentType::RightMulti, width, module, quotes);
        start.0
    }
}

fn end_line(out: &mut String, out_line: &mut String) {
    out_line.push_str("}%");
    break_string_out(out, out_line);
}

fn end_of_box(module: &Module, line: usize) -> Option<(usize, usize)> {
    let first = module.spec[line].first()?;
    if !is_multi_continuation(first) {
        return None;
    }
    let mut last = (line, 0);
    while let Some(next) = module.token(last).below_align {
        if !is_multi_continuation(module.token(next)) {
            break;
        }
        if next.1 != 0 {
            return None;
        }
        last = next;
    }
    Some((last.0, line - first.above_align?.0))
}

/// `LaTeXOutput.WriteLaTeXFile`: the typeset module, once [`crate::set_dimensions`] has read LaTeX's
/// measures.
pub fn latex_file(module: &Module) -> String {
    render_document(module).0
}

pub(super) fn validate_comments(module: &Module) -> Result<(), super::NotYet> {
    let (_, comments) = render_document(module);
    if let Some(error) = comments.error {
        return Err(super::NotYet::new(error));
    }
    Ok(())
}

fn render_document(module: &Module) -> (String, QuoteState) {
    let mut out = start_output(&module.options);
    let spec = &module.spec;
    // The Java comment lexer carries its quote state from the alignment pass into this pass.
    let mut quotes = *module
        .alignment_quotes
        .get_or_init(|| render_alignment(module).1);
    let (mut line, mut first_item) = write_prolog(&mut out, module, &mut quotes);
    if module.options.shading {
        out.push_str("\\setboolean{shading}{true}\n");
    }
    let mut done = false;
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
        if let Some((last, count)) = end_of_box(module, line) {
            out.push_str(&format!("\\multivspace{{{count}}}%\n"));
            line = last + 1;
            continue;
        }
        let mut open_line = true;
        let mut out_line = String::from("\\@x{");
        if module.options.line_numbers {
            out_line.push_str(&format!(
                "\\makebox[0pt][r]{{\\scriptsize {}\\hspace{{1em}}}}",
                line + 1
            ));
        }
        let start = std::mem::take(&mut first_item);
        for (item, token) in spec[line].iter().enumerate().skip(start) {
            if done {
                break;
            }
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
                Kind::Comment(CommentKind::OneLine) => {
                    end_line(&mut out, &mut out_line);
                    let kind = if item == 0 && spec[line].len() > 1 {
                        CommentType::ZeroWidth
                    } else {
                        CommentType::OneLine
                    };
                    write_comment(
                        &mut out,
                        std::slice::from_ref(&token.string),
                        kind,
                        0.0,
                        module,
                        &mut quotes,
                    );
                    out_line = String::from(r"\@xx{");
                }
                Kind::Comment(CommentKind::BeginMulti) => {
                    line = write_box(&mut out, &mut out_line, module, (line, item), &mut quotes);
                    open_line = false;
                    break;
                }
                Kind::Comment(CommentKind::Multi | CommentKind::Null) => {}
                Kind::Comment(CommentKind::Par) => {
                    line = write_paragraph(&mut out, module, (line, item), &mut quotes);
                    open_line = false;
                    break;
                }
                Kind::Epilog => {
                    if item != 0 {
                        end_line(&mut out, &mut out_line);
                        line += 1;
                    }
                    if module.options.print_epilog {
                        out.push_str("\\setboolean{shading}{false}\n");
                        let lines = spec[line..]
                            .iter()
                            .map(|tokens| {
                                tokens
                                    .first()
                                    .map(|token| token.string.clone())
                                    .unwrap_or_default()
                            })
                            .collect::<Vec<_>>();
                        write_comment(
                            &mut out,
                            &lines,
                            CommentType::Paragraph,
                            0.0,
                            module,
                            &mut quotes,
                        );
                        line = spec.len();
                    }
                    done = true;
                    open_line = false;
                    break;
                }
                Kind::Prolog => unreachable!("the prolog precedes module tokens"),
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
        if open_line {
            end_line(&mut out, &mut out_line);
        }
        line += 1;
    }
    out.push_str("\\end{document}\n");
    (out, quotes)
}
