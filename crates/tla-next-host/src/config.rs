use std::borrow::Cow;

use tla_dap::json::{self, Json};
use tla_front::config::parse_library_config;
use tla_front::dump::{self, Json as Field};
use tla_front::json::write_js_number;

use crate::hooks::HookResult;
use crate::value::HostValue;

fn array(value: &Json) -> Option<&[Json]> {
    match value {
        Json::Array(items) => Some(items),
        _ => None,
    }
}

fn values(items: &Json) -> Option<String> {
    Some(
        array(items)?
            .iter()
            .map(value_text)
            .collect::<Option<Vec<_>>>()?
            .join(", "),
    )
}

fn value_text(value: &Json) -> Option<String> {
    match value.get("kind")?.as_str()? {
        "Number" => {
            let Json::Number(number) = value.get("value")? else {
                return None;
            };
            let mut text = String::new();
            write_js_number(&mut text, *number);
            Some(text)
        }
        "String" => Some(format!("\"{}\"", value.get("value")?.as_str()?)),
        "Boolean" => match value.get("value")? {
            Json::Bool(value) => Some(if *value { "TRUE" } else { "FALSE" }.into()),
            _ => None,
        },
        "ModelValue" => Some(value.get("name")?.as_str()?.to_owned()),
        "Set" => Some(format!("{{{}}}", values(value.get("elements")?)?)),
        _ => None,
    }
}

fn scope(entry: &Json) -> Option<String> {
    match entry.get("module") {
        Some(module) => Some(format!("[{}] ", module.as_str()?)),
        None => Some(String::new()),
    }
}

/// Object property order does not affect whether a file represents the object.
fn represents(field: &Field, json: &Json) -> bool {
    match (field, json) {
        (Field::Bool(a), Json::Bool(b)) => a == b,
        (Field::Number(a), Json::Number(b)) => a == b,
        (Field::Text(a), Json::String(b)) => a.as_ref() == b,
        (Field::Array(a), Json::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| represents(a, b))
        }
        (Field::Object(a), Json::Object(b)) => {
            let mut fields = a
                .iter()
                .filter(|(_, value)| !matches!(value, Field::Undefined));
            fields.clone().count() == b.len()
                && fields
                    .all(|(key, value)| json.get(key).is_some_and(|item| represents(value, item)))
        }
        _ => false,
    }
}

fn to_text(config: &Json) -> Option<String> {
    let mut lines = Vec::new();
    for (field, keyword) in [
        ("init", "INIT"),
        ("next", "NEXT"),
        ("specification", "SPECIFICATION"),
        ("view", "VIEW"),
        ("symmetry", "SYMMETRY"),
        ("alias", "ALIAS"),
        ("periodic", "_PERIODIC"),
        ("rlReward", "_RL_REWARD"),
    ] {
        if let Some(name) = config.get(field) {
            lines.push(format!("{keyword} {}", name.as_str()?));
        }
    }
    for (field, keyword) in [
        ("invariants", "INVARIANT"),
        ("properties", "PROPERTY"),
        ("constraints", "CONSTRAINT"),
        ("actionConstraints", "ACTION_CONSTRAINT"),
        ("postconditions", "POSTCONDITION"),
        ("possible", "_POSSIBLE"),
    ] {
        let items = array(config.get(field)?)?;
        if !items.is_empty() {
            let names: Option<Vec<_>> = items.iter().map(Json::as_str).collect();
            lines.push(format!("{keyword} {}", names?.join(" ")));
        }
    }
    for assignment in array(config.get("constants")?)? {
        let name = assignment.get("name")?.as_str()?;
        let args = match assignment.get("args") {
            Some(args) => format!("({})", values(args)?),
            None => String::new(),
        };
        let value = value_text(assignment.get("value")?)?;
        lines.push(format!(
            "CONSTANT {name}{args} = {}{value}",
            scope(assignment)?
        ));
    }
    for substitution in array(config.get("substitutions")?)? {
        let name = substitution.get("name")?.as_str()?;
        let target = substitution.get("target")?.as_str()?;
        lines.push(format!(
            "CONSTANT {name} <- {}{target}",
            scope(substitution)?
        ));
    }
    let Json::Bool(deadlock) = config.get("checkDeadlock")? else {
        return None;
    };
    lines.push(format!(
        "CHECK_DEADLOCK {}",
        if *deadlock { "TRUE" } else { "FALSE" }
    ));
    let text = format!("{}\n", lines.join("\n"));
    represents(&dump::config(&parse_library_config(&text)), config).then_some(text)
}

/// JSON.stringify escapes unpaired surrogates. Feed those original units to the same source
/// adapter as parseConfig, so the JSON reader and the round-trip parser both see them losslessly.
fn json_source(source: &[u16]) -> Cow<'_, [u16]> {
    let mut copy = Vec::new();
    let mut start = 0;
    let mut index = 0;
    while index + 1 < source.len() {
        if source[index] != u16::from(b'\\') {
            index += 1;
            continue;
        }
        index += 2;
        if source[index - 1] != u16::from(b'u') {
            continue;
        }
        let Some(digits) = source.get(index..index + 4) else {
            break;
        };
        let unit = digits.iter().try_fold(0, |n, &digit| {
            char::from_u32(u32::from(digit))?
                .to_digit(16)
                .map(|d| n * 16 + d)
        });
        if let Some(unit @ 0xd800..=0xdfff) = unit {
            copy.extend_from_slice(&source[start..index - 2]);
            copy.push(unit as u16);
            start = index + 4;
        }
        index += 4;
    }
    if start == 0 {
        return Cow::Borrowed(source);
    }
    copy.extend_from_slice(&source[start..]);
    Cow::Owned(copy)
}

/// `formatConfig(serialized)` returns undefined for an object no configuration file holds.
pub fn format_config(arguments: &[HostValue]) -> HookResult {
    let [HostValue::Text(source)] = arguments else {
        return Err("formatConfig takes a serialized configuration".into());
    };
    Ok(tla_values::on_nesting_stack(|| {
        tla_front::utf16::with_source(&json_source(source), |source| {
            json::parse(source)
                .ok()
                .and_then(|json| to_text(&json))
                .map_or(HostValue::Undefined, |text| {
                    HostValue::Text(tla_front::utf16::to_units(&text))
                })
        })
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_a_model_with_unpaired_surrogates_and_literal_escape_text() {
        let input = r#"{"invariants":[],"properties":[],"constraints":[],"actionConstraints":[],
            "postconditions":[],"possible":[],"constants":[{"name":"S","value":{"kind":"String","value":"\ud800\\ud800"}}],
            "substitutions":[],"checkDeadlock":false}"#;
        let mut expected: Vec<u16> = "CONSTANT S = \"".encode_utf16().collect();
        expected.push(0xd800);
        expected.extend("\\ud800\"\nCHECK_DEADLOCK FALSE\n".encode_utf16());
        assert_eq!(
            format_config(&[HostValue::text(input)]).unwrap(),
            HostValue::Text(expected)
        );
    }
}
