pub enum Error {
    Port(i32),
    Url(&'static str),
    Binding,
}

const SYNTAX: Error = Error::Url("invalid URL String");
const AUTHORITY: Error = Error::Url("invalid authority");

// java.rmi.Naming first parses a URI, then rejects fragments, queries and user info in that order.
pub fn lookup(url: &str, binding: &str) -> Result<(), Error> {
    let uri = url.strip_prefix("//").unwrap();
    let (rest, fragment) = split(uri, '#');
    let (rest, query) = split(rest, '?');
    let (authority, path) = split(rest, '/');
    let valid_extra = |part: &str| uri_chars(part, "/?@[]");
    if !fragment.is_none_or(valid_extra)
        || !query.is_none_or(valid_extra)
        || !path.is_none_or(|p| uri_chars(p, "/@"))
    {
        return Err(SYNTAX);
    }

    let (user, host_port) = authority
        .split_once('@')
        .map_or((None, authority), |(user, rest)| (Some(user), rest));
    let bracketed = authority.contains(['[', ']']);
    let port = if bracketed {
        let (address, rest) = host_port
            .strip_prefix('[')
            .and_then(|s| s.split_once(']'))
            .ok_or(SYNTAX)?;
        let (ipv6, scope) = split(address, '%');
        if !user.is_none_or(|s| uri_chars(s, ""))
            || ipv6_address(ipv6).is_none()
            || scope.is_some_and(|s| {
                s.is_empty()
                    || !s
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_'))
            })
        {
            return Err(SYNTAX);
        }
        Some(if rest.is_empty() {
            1099
        } else {
            port_number(rest.strip_prefix(':').ok_or(SYNTAX)?).ok_or(SYNTAX)?
        })
    } else {
        if !uri_chars(authority, "@") {
            return Err(SYNTAX);
        }
        let (host, number) = split(host_port, ':');
        let valid = if host.is_empty() {
            user.is_none()
        } else {
            hostname(host)
        };
        valid.then(|| port_number(number.unwrap_or(""))).flatten()
    };

    if fragment.is_some() {
        return Err(Error::Url("invalid character, '#', in URL name"));
    }
    if query.is_some() {
        return Err(Error::Url("invalid character, '?', in URL name"));
    }
    let port = port.ok_or(AUTHORITY)?;
    if user.is_some() {
        return Err(Error::Url("invalid character, '@', in URL host"));
    }
    if port > 65535 {
        return Err(Error::Port(port));
    }
    if path != Some(binding) {
        return Err(Error::Binding);
    }
    Ok(())
}

fn split(text: &str, delimiter: char) -> (&str, Option<&str>) {
    text.split_once(delimiter)
        .map_or((text, None), |(before, after)| (before, Some(after)))
}

fn port_number(number: &str) -> Option<i32> {
    if number.is_empty() {
        Some(1099)
    } else if number.bytes().all(|c| c.is_ascii_digit()) {
        number.parse().ok()
    } else {
        None
    }
}

fn uri_chars(text: &str, extra: &str) -> bool {
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch == '%' {
            if !(0..2).all(|_| chars.next().is_some_and(|c| c.is_ascii_hexdigit())) {
                return false;
            }
        } else if !(ch.is_ascii_alphanumeric()
            || "-_.!~*'()$,;:&=+".contains(ch)
            || extra.contains(ch)
            || !ch.is_ascii() && !ch.is_whitespace() && !ch.is_control())
        {
            return false;
        }
    }
    true
}

fn ipv4_address(text: &str) -> Option<std::net::Ipv4Addr> {
    let mut parts = text.split('.');
    let mut octets = [0; 4];
    for octet in &mut octets {
        let part = parts.next()?;
        if !part.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        *octet = part.parse().ok()?;
    }
    parts.next().is_none().then(|| octets.into())
}

fn ipv6_address(text: &str) -> Option<std::net::Ipv6Addr> {
    if let Some((prefix, tail)) = text.rsplit_once(':')
        && tail.contains('.')
    {
        let ipv4 = ipv4_address(tail)?;
        format!("{prefix}:{ipv4}").parse().ok()
    } else {
        text.parse().ok()
    }
}

pub fn socket_host(host: &str) -> std::borrow::Cow<'_, str> {
    if host.is_empty() {
        return "localhost".into();
    }
    if let Some(address) = host.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((ipv6, scope)) = address.split_once('%') {
            return format!("{}%{scope}", ipv6_address(ipv6).unwrap()).into();
        }
        return ipv6_address(address).unwrap().to_string().into();
    }
    match ipv4_address(host) {
        Some(ipv4) => ipv4.to_string().into(),
        None => host.into(),
    }
}

fn hostname(host: &str) -> bool {
    if ipv4_address(host).is_some() {
        return true;
    }
    let mut labels = host.strip_suffix('.').unwrap_or(host).split('.');
    let top = labels.clone().next_back().unwrap_or("");
    (!host.trim_end_matches('.').contains('.')
        || top.starts_with(|c: char| c.is_ascii_alphabetic()))
        && labels.all(|label| {
            label.starts_with(|c: char| c.is_ascii_alphanumeric())
                && !label.ends_with('-')
                && label
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'-')
        })
}
