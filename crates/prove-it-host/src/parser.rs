use tla_front::dump::{self, Json};

use crate::hooks::HookResult;
use crate::value::HostValue;

fn host_value(json: Json) -> HostValue {
    match json {
        Json::Undefined => HostValue::Undefined,
        Json::Null => HostValue::Null,
        Json::Bool(value) => HostValue::Bool(value),
        Json::Number(value) => HostValue::Number(value),
        Json::Text(text) => HostValue::Text(tla_front::utf16::to_units(&text)),
        Json::Array(items) => HostValue::Array(items.into_iter().map(host_value).collect()),
        Json::Object(fields) => HostValue::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name, host_value(value)))
                .collect(),
        ),
    }
}

fn parse(source: &HostValue, run: impl FnOnce(&str) -> Json + Send) -> HookResult {
    let HostValue::Text(units) = source else {
        return Err("the source must be a string".into());
    };
    Ok(tla_values::on_nesting_stack(|| {
        tla_front::utf16::with_source(units, |source| host_value(run(source)))
    }))
}

pub fn parse_module(arguments: &[HostValue]) -> HookResult {
    let [source] = arguments else {
        return Err("parseModule takes a source string".into());
    };
    parse(source, |source| {
        tla_front::lexer::tokenize_library(source)
            .and_then(|tokens| {
                let module = tla_front::parser::parse_library_module(source, &tokens)?;
                Ok(dump::module_graph(&module, &tokens))
            })
            .unwrap_or_else(|error| dump::syntax_error(&error))
    })
}

pub fn parse_config(arguments: &[HostValue]) -> HookResult {
    let [source] = arguments else {
        return Err("parseConfig takes a source string".into());
    };
    parse(source, |source| {
        dump::config_graph(tla_front::config::parse_library_config(source))
    })
}
