use crate::{Kind, Position, Token};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RawComment {
    Normal,
    Line,
    BeginOverrun,
    EndOverrun,
    Overrun,
}

impl RawComment {
    pub(super) fn delimiters(self) -> (&'static str, &'static str) {
        match self {
            Self::Normal => ("(*", "*)"),
            Self::Line => (r"\*", ""),
            Self::BeginOverrun => ("(*", ""),
            Self::EndOverrun => ("", "*)"),
            Self::Overrun => ("", ""),
        }
    }

    pub(super) fn delimiter_width(self) -> usize {
        let (open, close) = self.delimiters();
        open.len() + close.len()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommentKind {
    OneLine,
    BeginMulti,
    Multi,
    Null,
    Par,
}

fn star_line(text: &str) -> bool {
    !text.is_empty()
        && text
            .bytes()
            .enumerate()
            .all(|(i, ch)| matches!(ch, b'*' | b'-') || (ch == b' ' && i >= 4))
}

pub(super) fn process_comments(spec: &mut [Vec<Token>]) {
    let mut begin: Option<(usize, Position)> = None;
    for (line_number, line) in spec.iter_mut().enumerate() {
        let Some(last) = line.len().checked_sub(1) else {
            begin = None;
            continue;
        };
        for (item, token) in line.iter_mut().enumerate() {
            let Some(raw) = token.raw_comment else {
                if item == last {
                    begin = None;
                }
                continue;
            };
            let kind = match raw {
                RawComment::Line | RawComment::Normal if item == last => {
                    let aligned = begin.filter(|(column, _)| *column == token.column);
                    match (star_line(&token.string), aligned) {
                        (true, None) => {
                            begin = Some((token.column, (line_number, item)));
                            CommentKind::BeginMulti
                        }
                        (true, Some((_, pos))) => {
                            begin = None;
                            token.above_align = Some(pos);
                            CommentKind::Null
                        }
                        (false, Some((_, pos))) => {
                            token.above_align = Some(pos);
                            CommentKind::Multi
                        }
                        (false, None) => {
                            begin = None;
                            CommentKind::OneLine
                        }
                    }
                }
                RawComment::BeginOverrun if item == 0 => CommentKind::Par,
                RawComment::EndOverrun if item == last => CommentKind::Par,
                RawComment::Overrun => CommentKind::Par,
                _ => CommentKind::OneLine,
            };
            if item == last && !matches!(raw, RawComment::Line | RawComment::Normal) {
                begin = None;
            }
            token.kind = Kind::Comment(kind);
        }
    }
}
