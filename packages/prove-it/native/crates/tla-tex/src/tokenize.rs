use crate::symbols::{self, SymbolType};
use crate::{CommentKind, Kind, NotYet, ParseError, RawComment, Token};

/// `CharReader`: hands out the characters of the input's lines, a tab as spaces to the next
/// multiple of 8, `\n` at the end of each line and `\t` once the lines run out.
struct Reader {
    lines: Vec<Vec<char>>,
    line: usize,
    column: usize,
    vcolumn: usize,
    tab_to_spaces: bool,
}

impl Reader {
    fn new(text: &str) -> Self {
        // BufferedReader.readLine: a line ends at \n, \r or \r\n, and a final terminator starts no
        // empty line.
        let mut lines = Vec::new();
        let bytes = text.as_bytes();
        let mut start = 0;
        let mut index = 0;
        while index < bytes.len() {
            match bytes[index] {
                b'\n' => {
                    lines.push(text[start..index].chars().collect());
                    start = index + 1;
                }
                b'\r' => {
                    lines.push(text[start..index].chars().collect());
                    if bytes.get(index + 1) == Some(&b'\n') {
                        index += 1;
                    }
                    start = index + 1;
                }
                _ => {}
            }
            index += 1;
        }
        if start < bytes.len() {
            lines.push(text[start..].chars().collect());
        }
        Reader {
            lines,
            line: 0,
            column: 0,
            vcolumn: 0,
            tab_to_spaces: false,
        }
    }

    fn get_next_char(&mut self) -> char {
        let Some(current) = self.lines.get(self.line) else {
            return '\t';
        };
        if self.tab_to_spaces {
            self.vcolumn += 1;
            if self.vcolumn.is_multiple_of(8) {
                self.tab_to_spaces = false;
            }
            return ' ';
        }
        if current.len() == self.column {
            self.line += 1;
            self.column = 0;
            self.vcolumn = 0;
            return '\n';
        }
        let read = current[self.column];
        self.column += 1;
        self.vcolumn += read.len_utf16();
        if read == '\t' {
            if !self.vcolumn.is_multiple_of(8) {
                self.tab_to_spaces = true;
            }
            return ' ';
        }
        read
    }

    fn backspace(&mut self) -> Result<(), NotYet> {
        if self.column == 0 {
            return Err(NotYet::new(
                "a symbol TLATeX backs over the end of a line in",
            ));
        }
        self.column -= 1;
        self.vcolumn -= self.lines[self.line][self.column].len_utf16();
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Prolog,
    PrologDash,
    PrologDashes,
    PrologSpaces,
    PrologId,
    Start,
    Id,
    NumOrId,
    Bs,
    Num,
    NumOrBi,
    BsBuiltIn,
    BuiltIn,
    Dash1,
    Dash2,
    Dash3,
    Dashes,
    Eq1,
    Eq2,
    Eq3,
    Eqs,
    LeftParen,
    String,
    EscString,
    Epilog,
    Done,
}

struct Tokenizer {
    reader: Reader,
    spec: Vec<Vec<Token>>,
    line: Vec<Token>,
    next_char: char,
    token: String,
    token1: String,
    token2: String,
    token3: String,
    col1: usize,
    col2: usize,
    col3: usize,
    mdepth: i32,
    col: usize,
    ncol: usize,
    state: State,
}

fn is_space(c: char) -> bool {
    c == ' ' || c == '\x0c' || c == '\r'
}

fn is_letter(c: char) -> bool {
    c.is_ascii() && symbols::is_letter(c as u8)
}

impl Tokenizer {
    fn skip_next_char(&mut self) {
        self.ncol = self.reader.vcolumn;
        self.next_char = self.reader.get_next_char();
    }

    fn add_next_char(&mut self) {
        self.token.push(self.next_char);
        self.skip_next_char();
    }

    fn goto_start(&mut self) {
        self.state = State::Start;
        self.col = self.ncol;
    }

    fn token_out(&mut self, kind: Kind) {
        if !self.token.is_empty() || kind == Kind::String {
            self.line
                .push(Token::new(std::mem::take(&mut self.token), self.col, kind));
        }
        self.token.clear();
    }

    fn comment_out(&mut self, raw: RawComment) {
        let mut token = Token::new(
            std::mem::take(&mut self.token),
            self.col,
            Kind::Comment(CommentKind::OneLine),
        );
        token.raw_comment = Some(raw);
        self.line.push(token);
    }

    fn read_comment(&mut self, line_comment: bool) -> Result<(), ParseError> {
        self.token.clear();
        self.skip_next_char();
        let outer = usize::from(!line_comment);
        let mut depth = outer;
        let mut continued = false;
        loop {
            let c = self.next_char;
            match c {
                '\n' | '\t' if line_comment => {
                    self.comment_out(RawComment::Line);
                    break;
                }
                '\n' => {
                    self.comment_out(if continued {
                        RawComment::Overrun
                    } else {
                        RawComment::BeginOverrun
                    });
                    self.skip_next_char();
                    self.start_new_line();
                    continued = true;
                }
                '\t' => {
                    return Err(ParseError::UnexpectedEof {
                        message: "Input ended in the middle of a multi-line comment",
                        frame: "TokenizeSpec.Tokenize(TokenizeSpec.java:1567)",
                    });
                }
                '(' => {
                    self.skip_next_char();
                    if self.next_char == '*' {
                        self.skip_next_char();
                        depth += 1;
                    } else if depth == outer {
                        self.token.push('(');
                    }
                }
                '*' if depth > 0 => {
                    self.skip_next_char();
                    if self.next_char == ')' {
                        self.skip_next_char();
                        depth -= 1;
                        if !line_comment && depth == 0 {
                            self.comment_out(if continued {
                                RawComment::EndOverrun
                            } else {
                                RawComment::Normal
                            });
                            break;
                        }
                    } else if depth == outer {
                        self.token.push('*');
                    }
                }
                '-' if !line_comment && depth == 1 => {
                    let start = self.token.len();
                    self.add_next_char();
                    if self.next_char == '-' {
                        self.add_next_char();
                        while is_letter(self.next_char) {
                            self.add_next_char();
                        }
                        if matches!(&self.token[start..], "--algorithm" | "--fair") {
                            return Err(NotYet::new("a PlusCal algorithm in the module").into());
                        }
                        // TokenizeSpec.C_DASH_DASH reenters COMMENT even on an overrun.
                        continued = false;
                    }
                }
                _ if depth == outer => self.add_next_char(),
                _ => self.skip_next_char(),
            }
        }
        self.goto_start();
        Ok(())
    }

    fn start_new_line(&mut self) {
        self.spec.push(std::mem::take(&mut self.line));
        self.col = 0;
    }

    fn error(&self, message: &str) -> ParseError {
        NotYet::new(&format!("a module TLATeX reports as malformed ({message})")).into()
    }

    fn step(&mut self) -> Result<(), ParseError> {
        let c = self.next_char;
        match self.state {
            State::Start => {
                if is_space(c) {
                    self.skip_next_char();
                    self.goto_start();
                } else if is_letter(c) {
                    self.add_next_char();
                    self.state = State::Id;
                } else if c.is_ascii_digit() {
                    self.add_next_char();
                    self.state = State::NumOrId;
                } else if c == '\\' {
                    self.add_next_char();
                    self.state = State::Bs;
                } else if c == '-' {
                    self.add_next_char();
                    self.state = State::Dash1;
                } else if c == '=' {
                    self.add_next_char();
                    self.state = State::Eq1;
                } else if c == '(' {
                    self.skip_next_char();
                    self.state = State::LeftParen;
                } else if c == '"' {
                    self.skip_next_char();
                    self.state = State::String;
                } else if c == '\n' {
                    self.skip_next_char();
                    self.start_new_line();
                    self.goto_start();
                } else if symbols::is_prefix(&c.to_string()) {
                    self.add_next_char();
                    self.state = State::BuiltIn;
                } else if c == '\t' {
                    return Err(ParseError::UnexpectedEof {
                        message: "Input ended before end of module",
                        frame: "TokenizeSpec.Tokenize(TokenizeSpec.java:985)",
                    });
                } else {
                    return Err(self.error("Illegal lexeme"));
                }
            }
            State::Id => {
                if self.token == "WF_" || self.token == "SF_" {
                    self.token_out(Kind::BuiltIn);
                    self.goto_start();
                } else if is_letter(c) || c.is_ascii_digit() {
                    self.add_next_char();
                } else if symbols::get(&self.token).is_some() {
                    if self.token == "MODULE" {
                        self.mdepth += 1;
                    }
                    self.token_out(Kind::BuiltIn);
                    self.goto_start();
                } else {
                    self.token_out(Kind::Ident);
                    self.goto_start();
                }
            }
            State::NumOrId => {
                if c.is_ascii_digit() {
                    self.add_next_char();
                } else if is_letter(c) {
                    self.add_next_char();
                    self.state = State::Id;
                } else {
                    self.token_out(Kind::Number);
                    self.goto_start();
                }
            }
            State::Bs => {
                if "bBoOhH".contains(c) {
                    self.add_next_char();
                    self.state = State::NumOrBi;
                } else if is_letter(c) {
                    self.state = State::BsBuiltIn;
                } else if c == '*' {
                    self.read_comment(true)?;
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::NumOrBi => {
                self.state = if c.is_ascii_digit() {
                    State::Num
                } else {
                    State::BsBuiltIn
                };
            }
            State::Num => {
                if c.is_ascii_digit() {
                    self.add_next_char();
                } else if is_letter(c) {
                    self.add_next_char();
                    if self.token.starts_with('\\') {
                        return Err(self.error("Illegal lexeme"));
                    }
                    self.state = State::Id;
                } else {
                    self.token_out(Kind::Number);
                    self.goto_start();
                }
            }
            State::BsBuiltIn => {
                if is_letter(c) && c != '_' {
                    self.add_next_char();
                } else if symbols::get(&self.token).is_some() {
                    self.token_out(Kind::BuiltIn);
                    self.goto_start();
                } else {
                    return Err(self.error("Illegal lexeme"));
                }
            }
            State::BuiltIn => {
                let mut extended = self.token.clone();
                extended.push(c);
                if symbols::is_prefix(&extended) {
                    self.add_next_char();
                } else {
                    if symbols::get(&self.token).is_none() {
                        // TLATeX backs up to the longest symbol, and leaves ncol where it was.
                        self.reader.backspace()?;
                        while symbols::get(&self.token).is_none() {
                            self.reader.backspace()?;
                            if self.token.is_empty() {
                                return Err(self.error("Illegal lexeme"));
                            }
                            self.token.pop();
                        }
                        self.next_char = self.reader.get_next_char();
                    }
                    self.token_out(Kind::BuiltIn);
                    self.goto_start();
                }
            }
            State::Dash1 | State::Dash2 => {
                if c == '-' {
                    self.add_next_char();
                    self.state = if self.state == State::Dash1 {
                        State::Dash2
                    } else {
                        State::Dash3
                    };
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::Dash3 => {
                if c == '-' {
                    self.add_next_char();
                    self.state = State::Dashes;
                } else {
                    return Err(self.error("Illegal lexeme"));
                }
            }
            State::Dashes => {
                if c == '-' {
                    self.add_next_char();
                } else {
                    self.token_out(Kind::Dashes);
                    self.goto_start();
                }
            }
            State::Eq1 | State::Eq2 => {
                if c == '=' {
                    self.add_next_char();
                    self.state = if self.state == State::Eq1 {
                        State::Eq2
                    } else {
                        State::Eq3
                    };
                } else {
                    self.state = State::BuiltIn;
                }
            }
            State::Eq3 => {
                if c == '=' {
                    self.add_next_char();
                    self.state = State::Eqs;
                } else {
                    return Err(self.error("Illegal lexeme"));
                }
            }
            State::Eqs => {
                if c == '=' {
                    self.add_next_char();
                } else {
                    self.mdepth -= 1;
                    self.token_out(Kind::EndModule);
                    if self.mdepth > 0 {
                        self.goto_start();
                    } else if self.mdepth == 0 {
                        self.state = State::Epilog;
                    } else {
                        return Err(self.error("Extra end-of-module lexeme"));
                    }
                }
            }
            State::LeftParen => {
                if c == '*' {
                    self.read_comment(false)?;
                } else {
                    self.token = "(".into();
                    self.state = State::BuiltIn;
                }
            }
            State::String => {
                if c == '\\' {
                    self.add_next_char();
                    self.state = State::EscString;
                } else if c == '"' {
                    self.skip_next_char();
                    self.token_out(Kind::String);
                    self.goto_start();
                } else if c.is_ascii() && symbols::is_string_char(c as u8) {
                    self.add_next_char();
                } else {
                    return Err(self.error("Illegal character in string"));
                }
            }
            State::EscString => {
                if "\"\\tnfr".contains(c) {
                    self.add_next_char();
                    self.state = State::String;
                } else {
                    return Err(self.error("Illegal character following \\ in string"));
                }
            }
            State::Prolog => {
                if c == '-' {
                    self.token1 = std::mem::take(&mut self.token);
                    self.col1 = self.col;
                    self.col = self.ncol;
                    self.token = "-".into();
                    self.skip_next_char();
                    self.state = State::PrologDash;
                } else if c == '\n' {
                    self.token_out(Kind::Prolog);
                    self.skip_next_char();
                    self.start_new_line();
                } else if c == '\t' {
                    return Err(ParseError::UnexpectedEof {
                        message: "Input ended before beginning of module",
                        frame: "TokenizeSpec.Tokenize(TokenizeSpec.java:1624)",
                    });
                } else {
                    self.add_next_char();
                }
            }
            State::PrologDash => {
                if c == '-' {
                    self.add_next_char();
                    if self.token.len() == 4 {
                        self.state = State::PrologDashes;
                    }
                } else {
                    self.token = format!("{}{}", self.token1, self.token);
                    self.col = self.col1;
                    self.state = State::Prolog;
                }
            }
            State::PrologDashes => {
                if c == '-' {
                    self.add_next_char();
                } else {
                    self.token2 = std::mem::take(&mut self.token);
                    self.col2 = self.col;
                    self.col = self.ncol;
                    self.state = State::PrologSpaces;
                }
            }
            State::PrologSpaces => {
                if c == ' ' {
                    self.add_next_char();
                } else if is_letter(c) {
                    self.token3 = std::mem::take(&mut self.token);
                    self.col3 = self.ncol;
                    self.state = State::PrologId;
                } else {
                    self.token = format!("{}{}", self.token1, self.token2);
                    self.col = self.col1;
                    self.state = State::Prolog;
                }
            }
            State::PrologId => {
                if is_letter(c) {
                    self.add_next_char();
                } else if self.token == "MODULE" {
                    self.token = std::mem::take(&mut self.token1);
                    self.col = self.col1;
                    self.token_out(Kind::Prolog);
                    self.token = std::mem::take(&mut self.token2);
                    self.col = self.col2;
                    self.token_out(Kind::Dashes);
                    self.token = "MODULE".into();
                    self.col = self.col3;
                    self.token_out(Kind::BuiltIn);
                    self.mdepth = 1;
                    self.goto_start();
                } else {
                    self.token = format!("{}{}{}", self.token1, self.token2, self.token3);
                    self.col = self.col1;
                    self.state = State::Prolog;
                }
            }
            State::Epilog => {
                if c == '\n' || c == '\t' {
                    self.token_out(Kind::Epilog);
                    if c == '\n' {
                        self.skip_next_char();
                        self.start_new_line();
                    } else {
                        self.state = State::Done;
                    }
                } else {
                    self.add_next_char();
                }
            }
            State::Done => unreachable!("the loop stops at Done"),
        }
        Ok(())
    }
}

pub fn tokenize(text: &str) -> Result<Vec<Vec<Token>>, ParseError> {
    let mut tokenizer = Tokenizer {
        reader: Reader::new(text),
        spec: Vec::new(),
        line: Vec::new(),
        next_char: '\0',
        token: String::new(),
        token1: String::new(),
        token2: String::new(),
        token3: String::new(),
        col1: 0,
        col2: 0,
        col3: 0,
        mdepth: 0,
        col: 0,
        ncol: 0,
        state: State::Prolog,
    };
    tokenizer.next_char = tokenizer.reader.get_next_char();
    while tokenizer.state != State::Done {
        tokenizer.step()?;
    }
    Ok(tokenizer.spec)
}

pub(super) fn find_proof_steps(line: &mut Vec<Token>) {
    let input = std::mem::take(line);
    let mut index = 0;
    while index < input.len() {
        let is_step = index + 2 < input.len()
            && input[index].string == "<"
            && input[index + 1].column == input[index].column + 1
            && input[index + 1].kind == Kind::Number
            && input[index + 2].string == ">"
            && input[index + 2].column == input[index + 1].column + input[index + 1].width();
        if !is_step {
            line.push(input[index].clone());
            index += 1;
            continue;
        }
        let mut count = 3;
        let mut needs_space = true;
        let mut text = format!("<{}>", input[index + 1].string);
        if index + 3 < input.len()
            && input[index + 3].column == input[index + 2].column + 1
            && matches!(input[index + 3].kind, Kind::Number | Kind::Ident)
        {
            text.push_str(&input[index + 3].string);
            count = 4;
            if index + 4 < input.len()
                && input[index + 4].column == input[index + 3].column + input[index + 3].width()
                && input[index + 4].string == "."
            {
                text.push('.');
                count = 5;
            }
        }
        if let Some(next) = input.get(index + count)
            && next.kind == Kind::BuiltIn
            && symbols::get(&next.string).is_some_and(|symbol| {
                matches!(
                    symbol.symbol_type,
                    SymbolType::Infix | SymbolType::Punctuation
                )
            })
        {
            needs_space = false;
        }
        let mut step = Token::new(text, input[index].column, Kind::ProofStep);
        step.needs_space = needs_space;
        line.push(step);
        index += count;
    }
}
