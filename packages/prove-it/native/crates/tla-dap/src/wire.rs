//! The base protocol: each message is a `Content-Length` header, a blank line and that many
//! bytes of JSON.

use std::io::{self, BufRead, Write};

use crate::json::{self, Json};

/// The next message, or `None` where the stream ended between messages.
pub fn read_message(reader: &mut impl BufRead) -> io::Result<Option<Json>> {
    let mut length = None;
    let mut line = String::new();
    loop {
        line.clear();
        if reader.read_line(&mut line)? == 0 {
            return if length.is_none() {
                Ok(None)
            } else {
                Err(io::ErrorKind::UnexpectedEof.into())
            };
        }
        let header = line.trim_end_matches(['\r', '\n']);
        if header.is_empty() {
            if length.is_some() {
                break;
            }
            continue;
        }
        if let Some((name, value)) = header.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            length = Some(value.trim().parse::<usize>().map_err(invalid)?);
        }
    }
    let mut body = vec![0; length.unwrap_or(0)];
    reader.read_exact(&mut body)?;
    let text = String::from_utf8(body).map_err(invalid)?;
    json::parse(&text).map(Some).map_err(invalid)
}

pub fn write_message(writer: &mut impl Write, message: &Json) -> io::Result<()> {
    let body = message.to_text();
    write!(writer, "Content-Length: {}\r\n\r\n{body}", body.len())?;
    writer.flush()
}

fn invalid(error: impl ToString) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_it_writes() {
        let mut bytes = Vec::new();
        let first = Json::object([("seq", Json::int(1)), ("type", Json::str("request"))]);
        let second = Json::object([("seq", Json::int(2)), ("text", Json::str("é"))]);
        write_message(&mut bytes, &first).unwrap();
        write_message(&mut bytes, &second).unwrap();
        assert!(bytes.starts_with(b"Content-Length: 26\r\n\r\n{\"seq\":1"));
        let mut reader = io::BufReader::new(&bytes[..]);
        assert_eq!(read_message(&mut reader).unwrap(), Some(first));
        assert_eq!(read_message(&mut reader).unwrap(), Some(second));
        assert_eq!(read_message(&mut reader).unwrap(), None);
    }

    #[test]
    fn cut_message_is_an_error() {
        let mut reader = io::BufReader::new(&b"Content-Length: 10\r\n\r\n{}"[..]);
        assert!(read_message(&mut reader).is_err());
    }
}
