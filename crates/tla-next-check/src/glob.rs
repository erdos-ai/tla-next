use std::path::Path;

use crate::host::Host;
use crate::host_path::Platform;

const MAGIC: [char; 4] = ['*', '?', '[', '{'];
const UNSUPPORTED: &str = "globs with this pattern";

pub(crate) fn spec_paths(
    inputs: &[String],
    is_tlc: bool,
    configured: bool,
    host: &dyn Host,
) -> Result<Vec<String>, &'static str> {
    let mut paths = Vec::new();
    for input in inputs {
        if is_tlc && host.platform() == Platform::Windows && input.contains(['*', '?']) {
            return Err("an invalid wildcard in a Windows TLC module path");
        }
        if is_tlc || !input.contains(MAGIC) {
            paths.push(match input.strip_suffix(".cfg") {
                Some(stem) => format!("{stem}.tla"),
                None if input.ends_with(".tla") => input.clone(),
                None => format!("{input}.tla"),
            });
            continue;
        }
        let mut matches = Vec::new();
        for pattern in alternatives(input)? {
            expand(host, &pattern, &mut matches)?;
        }
        matches.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        matches.dedup();
        for path in matches {
            let Some(stem) = path
                .strip_suffix(".cfg")
                .or_else(|| path.strip_suffix(".tla"))
            else {
                continue;
            };
            if configured || host.is_file(Path::new(&format!("{stem}.cfg"))) {
                paths.push(format!("{stem}.tla"));
            }
        }
    }
    Ok(paths)
}

fn alternatives(pattern: &str) -> Result<Vec<String>, &'static str> {
    let Some((before, rest)) = pattern.split_once('{') else {
        return Ok(vec![pattern.to_string()]);
    };
    let (options, after) = rest.split_once('}').ok_or(UNSUPPORTED)?;
    if options.contains(['{', '[', ']']) || !options.contains(',') || after.contains('{') {
        return Err(UNSUPPORTED);
    }
    Ok(options
        .split(',')
        .map(|option| format!("{before}{option}{after}"))
        .collect())
}

enum Token {
    Star,
    Any,
    Literal(u16),
    Class {
        negated: bool,
        ranges: Vec<std::ops::RangeInclusive<u16>>,
    },
}

fn tokens(pattern: &str) -> Result<Vec<Token>, &'static str> {
    let mut chars = pattern.chars().peekable();
    let mut tokens = Vec::new();
    while let Some(ch) = chars.next() {
        tokens.push(match ch {
            '*' => Token::Star,
            '?' => Token::Any,
            '[' => {
                let negated = chars.next_if(|c| matches!(c, '!' | '^')).is_some();
                let mut ranges = Vec::new();
                loop {
                    let first = chars.next().ok_or(UNSUPPORTED)?;
                    if first == ']' && !ranges.is_empty() {
                        break;
                    }
                    let last = if chars.next_if_eq(&'-').is_some() {
                        chars.next().ok_or(UNSUPPORTED)?
                    } else {
                        first
                    };
                    if !first.is_ascii()
                        || !last.is_ascii()
                        || first > last
                        || matches!(first, '[' | ']')
                        || matches!(last, '[' | ']')
                    {
                        return Err(UNSUPPORTED);
                    }
                    ranges.push(first as u16..=last as u16);
                }
                Token::Class { negated, ranges }
            }
            literal => {
                tokens.extend(
                    literal
                        .encode_utf16(&mut [0; 2])
                        .iter()
                        .copied()
                        .map(Token::Literal),
                );
                continue;
            }
        });
    }
    Ok(tokens)
}

fn matches_name(pattern: &[Token], name: &str, nocase: bool) -> bool {
    if name.starts_with('.') {
        let dot = u16::from(b'.');
        let accepts_hidden = match pattern.first() {
            Some(Token::Literal(unit)) => *unit == dot,
            Some(Token::Class {
                negated: false,
                ranges,
            }) => {
                matches!(ranges.as_slice(), [range] if *range.start() == dot && *range.end() == dot)
            }
            _ => false,
        };
        if !accepts_hidden {
            return false;
        }
    }
    let units: Vec<_> = name.encode_utf16().collect();
    let (mut token, mut index) = (0, 0);
    let mut star = None;
    while index < units.len() {
        let unit = units[index];
        let cases = if nocase && unit < 128 {
            let byte = unit as u8;
            [
                u16::from(byte.to_ascii_uppercase()),
                u16::from(byte.to_ascii_lowercase()),
            ]
        } else {
            [unit; 2]
        };
        let matches = match pattern.get(token) {
            Some(Token::Star) => {
                token += 1;
                star = Some((token, index));
                continue;
            }
            Some(Token::Any) => true,
            Some(Token::Literal(literal)) => cases.contains(literal),
            Some(Token::Class { negated, ranges }) => {
                cases
                    .iter()
                    .any(|value| ranges.iter().any(|range| range.contains(value)))
                    != *negated
            }
            None => false,
        };
        if matches {
            token += 1;
            index += 1;
        } else if let Some((after, consumed)) = &mut star {
            *consumed += 1;
            token = *after;
            index = *consumed;
        } else {
            return false;
        }
    }
    pattern[token..]
        .iter()
        .all(|token| matches!(token, Token::Star))
}

fn expand(host: &dyn Host, pattern: &str, found: &mut Vec<String>) -> Result<(), &'static str> {
    let platform = host.platform();
    let pattern = if platform == Platform::Windows {
        pattern.replace('\\', "/")
    } else {
        pattern.to_owned()
    };
    if pattern.ends_with('/')
        || pattern.ends_with("/.")
        || pattern.contains('\\')
        || ["?(", "*(", "@(", "+(", "!("]
            .iter()
            .any(|item| pattern.contains(item))
    {
        return Err(UNSUPPORTED);
    }
    let mut parts = pattern
        .split('/')
        .filter(|part| !part.is_empty() && *part != ".")
        .peekable();
    let mut root = if pattern.starts_with("//") && platform == Platform::Windows {
        "//"
    } else if pattern.starts_with('/') {
        "/"
    } else {
        ""
    }
    .to_string();
    if platform == Platform::Windows && pattern.as_bytes().get(1) == Some(&b':') {
        if pattern.as_bytes().get(2) != Some(&b'/') {
            return Err(UNSUPPORTED);
        }
        root = format!("{}/", parts.next().ok_or(UNSUPPORTED)?);
    }
    while parts.peek() == Some(&"..") && !platform.is_absolute(&root) {
        root = platform.join(&root, "..");
        parts.next();
    }
    let mut paths = vec![root];
    let nocase = platform == Platform::Windows || host.machine().system == "Darwin";
    let mut after_globstar = false;
    while let Some(part) = parts.next() {
        if part == "**" {
            while parts.peek() == Some(&"**") {
                parts.next();
            }
        }
        let last = parts.peek().is_none();
        let mut children = Vec::new();
        if part == ".." {
            return Err(UNSUPPORTED);
        }
        if part == "**" {
            let next = parts.peek().copied();
            let next_tokens = next.map(tokens).transpose()?;
            while let Some(path) = paths.pop() {
                let dir = Path::new(if path.is_empty() { "." } else { &path });
                for (name, kind) in host
                    .glob_entries(dir)
                    .ok_or("directory globs on this host")?
                {
                    let matches_next = next_tokens.as_ref().is_some_and(|tokens| {
                        matches_name(
                            tokens,
                            &name,
                            nocase && next.is_some_and(|part| part.contains(MAGIC)),
                        )
                    });
                    if name.starts_with('.') && !matches_next {
                        continue;
                    }
                    let child = platform.join(&path, &name);
                    if kind.is_dir() {
                        paths.push(child);
                    } else if kind.is_symlink()
                        && (matches_next || pattern.starts_with("./"))
                        && host.kind(Path::new(&child)) == crate::host::FileKind::Directory
                    {
                        return Err("a recursive glob through a directory link");
                    } else if last {
                        children.push(child);
                    }
                }
                children.push(path);
            }
        } else if part.contains(MAGIC) || (after_globstar && !last) {
            if nocase && !part.is_ascii() {
                return Err(UNSUPPORTED);
            }
            let tokens = tokens(part)?;
            for path in paths {
                let dir = Path::new(if path.is_empty() { "." } else { &path });
                for (name, kind) in host
                    .glob_entries(dir)
                    .ok_or("directory globs on this host")?
                {
                    if (last || kind.is_dir())
                        && matches_name(&tokens, &name, nocase && part.contains(MAGIC))
                    {
                        children.push(platform.join(&path, &name));
                    }
                }
            }
        } else {
            for path in paths {
                let child = platform.join(&path, part);
                if host
                    .glob_entry_exists(Path::new(&child))
                    .ok_or("reading a glob entry")?
                {
                    children.push(child);
                }
            }
        }
        paths = children;
        after_globstar = part == "**";
    }
    found.extend(paths.into_iter().map(|path| platform.get_java_path(&path)));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selects_hidden_files_utf16_names_and_directory_links_as_node() {
        let root = std::env::temp_dir().join(format!("tla-next-glob-names-{}", std::process::id()));
        std::fs::create_dir_all(root.join("sub")).unwrap();
        std::fs::create_dir_all(root.join("nested/specs")).unwrap();
        std::fs::create_dir_all(root.join("specs")).unwrap();
        for path in [
            ".a.tla",
            "abc.tla",
            "😀.tla",
            "sub/M.tla",
            "specs/A.tla",
            "nested/specs/B.tla",
        ] {
            std::fs::write(root.join(path), []).unwrap();
        }
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("sub", root.join("link")).unwrap();
            std::os::unix::fs::symlink("missing", root.join("Broken.tla")).unwrap();
        }
        let host = crate::SystemHost::new(None);
        for (pattern, names) in [
            ("[.]*.tla", &[".a.tla"][..]),
            ("[.-.]*.tla", &[".a.tla"]),
            ("[.a]*.tla", &["abc.tla"]),
            ("?.tla", &[]),
            ("??.tla", &["😀.tla"]),
            ("*/M.tla", &["sub/M.tla"]),
            ("**/M.tla", &["sub/M.tla"]),
            ("**/specs/*.tla", &["nested/specs/B.tla", "specs/A.tla"]),
            #[cfg(unix)]
            ("link/*.tla", &["link/M.tla"]),
            #[cfg(unix)]
            ("{Broken,Missing}.tla", &["Broken.tla"]),
        ] {
            let arg = root.join(pattern).to_str().unwrap().to_owned();
            let paths = spec_paths(&[arg], false, true, &host).unwrap();
            let paths: Vec<_> = paths.iter().map(Path::new).collect();
            let expected: Vec<_> = names.iter().map(|name| root.join(name)).collect();
            assert_eq!(paths, expected, "{pattern}");
        }
        #[cfg(unix)]
        {
            let arg = root.join("**/link/*.tla").to_str().unwrap().to_owned();
            assert_eq!(
                spec_paths(&[arg], false, true, &host),
                Err("a recursive glob through a directory link")
            );
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}
