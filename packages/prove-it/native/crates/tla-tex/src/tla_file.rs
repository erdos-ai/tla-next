use crate::{CommentKind, Kind, Module, Token};

fn unmatched_delete(s: &str) -> bool {
    s.rfind("^'") < s.rfind("`^")
}

fn remove_deletions(mut s: &str) -> String {
    let mut result = String::new();
    while let Some((prefix, deleted)) = s.split_once("`^") {
        result.push_str(prefix);
        let Some((_, rest)) = deleted.split_once("^'") else {
            return result;
        };
        s = rest;
    }
    result.push_str(s);
    result
}

fn blank(s: &str) -> bool {
    s.chars().all(|c| c <= ' ')
}

#[derive(Default)]
struct Deletions {
    deleting: bool,
    lines_below: usize,
}

impl Deletions {
    fn next_line<'a>(token: &Token, module: &'a Module) -> Option<&'a Token> {
        let (line, item) = token.below_align?;
        let next = &module.spec[line][item];
        matches!(
            next.kind,
            Kind::Comment(CommentKind::Multi | CommentKind::Null)
        )
        .then_some(next)
    }

    fn multiline<'a>(
        &mut self,
        token: &'a Token,
        module: &'a Module,
    ) -> Option<(&'a Token, String)> {
        let mut token = token;
        for _ in 0..self.lines_below {
            token = Self::next_line(token, module)?;
        }
        loop {
            let s = if self.deleting {
                format!("`^{}", token.string)
            } else {
                token.string.clone()
            };
            self.deleting = unmatched_delete(&s);
            let text = remove_deletions(&s);
            if !blank(&text) {
                return Some((token, text));
            }
            if !self.deleting {
                return Some((token, " ".repeat(token.string.encode_utf16().count())));
            }
            token = Self::next_line(token, module)?;
            self.lines_below += 1;
        }
    }
}

/// Reconstructs TLA+ source as TLATeX does for `-tlaOut`, omitting deleted comment regions.
pub fn tla_file(module: &Module) -> String {
    let mut file = String::new();
    let mut deletions = Deletions::default();
    for line in &module.spec {
        let mut output = String::new();
        let mut column = 0;
        let mut null_comment = false;
        for token in line {
            output.push_str(&" ".repeat(token.column.saturating_sub(column)));
            column = token.column + token.width();
            match token.kind {
                Kind::String => {
                    output.push('"');
                    output.push_str(&token.string);
                    output.push('"');
                }
                Kind::Comment(kind) => {
                    if kind == CommentKind::BeginMulti {
                        deletions = Deletions::default();
                    }
                    let (token, text) = if matches!(kind, CommentKind::Multi | CommentKind::Null) {
                        let Some(pair) = deletions.multiline(token, module) else {
                            null_comment = true;
                            continue;
                        };
                        pair
                    } else {
                        let mut text = remove_deletions(&token.string);
                        let removed =
                            token.string.encode_utf16().count() - text.encode_utf16().count();
                        text.push_str(&" ".repeat(removed));
                        (token, text)
                    };
                    let (open, close) = token.raw_comment.expect("comment delimiters").delimiters();
                    output.push_str(open);
                    output.push_str(
                        &text
                            .replace("`~", "  ")
                            .replace("~'", "  ")
                            .replace("`.", "  ")
                            .replace(".'", "  "),
                    );
                    output.push_str(close);
                }
                _ => output.push_str(&token.string),
            }
        }
        if !(null_comment && line.len() == 1) {
            file.push_str(&output);
            file.push('\n');
        }
    }
    file
}
