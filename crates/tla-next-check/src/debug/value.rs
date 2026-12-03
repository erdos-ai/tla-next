//! TLC's variables view uses an unquoted string at the top level and TLA+ syntax for children.

use tla_dap::Variable;
use tla_engine::UNASSIGNED;
use tla_values::print::format_value;
use tla_values::store::{
    KIND_ANY, KIND_BOOL, KIND_FUNCTION, KIND_INFINITE_SET, KIND_INT, KIND_LAZY_FUNCTION,
    KIND_MODEL, KIND_SET, KIND_STRING, KIND_TUPLE,
};
use tla_values::{Id, Store};

pub(super) fn variable(store: &Store, id: Id, name: String) -> Variable {
    let mut var = member(store, id, name);
    if id != UNASSIGNED
        && store.kind_of(id) == KIND_STRING
        && let Some(unquoted) = var
            .value
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
    {
        var.value = unquoted.to_owned();
    }
    var
}

pub(super) fn member(store: &Store, id: Id, name: String) -> Variable {
    if id == UNASSIGNED {
        return Variable {
            name,
            value: "?".to_owned(),
            type_name: "Evaluation pending... (value has not been determined yet)".to_owned(),
            children: Vec::new(),
        };
    }
    let kind = store.kind_of(id);
    let is_function = store.is_built_as_function(id);
    let size = store.size_of(id);
    let mut children = Vec::new();
    let type_name = match kind {
        KIND_BOOL => "BoolValue: a Boolean value",
        KIND_INT => "IntValue: an integer",
        KIND_STRING => "StringValue: a string",
        KIND_MODEL => "ModelValue: a model value",
        KIND_SET => {
            for &element in store.set_elements(id) {
                let mut child = member(store, element, String::new());
                child.name.clone_from(&child.value);
                children.push(child);
            }
            "SetEnumValue: a set of the form {e1, ... ,eN}"
        }
        KIND_FUNCTION | KIND_TUPLE => {
            let record = store.is_record(id);
            let tuple = kind == KIND_TUPLE && !is_function;
            let width = size.checked_ilog10().unwrap_or(0) as usize + 1;
            for index in 0..size {
                let key = if tuple {
                    format!("{:0width$}", index + 1)
                } else if kind == KIND_TUPLE {
                    (index + 1).to_string()
                } else {
                    let key = store.peek_key(id, index).expect("interned function key");
                    if record {
                        String::from_utf16_lossy(store.text_of(key))
                    } else {
                        format_value(store, key).unwrap_or_else(|_| "?".into())
                    }
                };
                children.push(member(store, store.get_range_value(id, index), key));
            }
            if record {
                "RecordValue: a record"
            } else if tuple {
                "TupleValue: a tuple"
            } else {
                "FcnRcdValue: a function  of the form (d1 :> e1 @@ ... @@ dN :> eN)"
            }
        }
        KIND_LAZY_FUNCTION => r"FcnLambdaValue: a function of the form  [x \in S |-> expr]",
        KIND_INFINITE_SET | KIND_ANY => "UserValue: a special set constant",
        _ => "",
    };
    Variable {
        name,
        value: format_value(store, id).unwrap_or_else(|_| "?".into()),
        type_name: type_name.to_owned(),
        children,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expands_record_sequence_and_set_using_tlc_names_and_string_quoting() {
        let mut store = Store::new();
        let word = store.str(&[b'x' as u16]);
        let field = store.str(&[b's' as u16]);
        let set = store.set_of(&[word]).unwrap();
        let sequence = store.tuple_of(&[set; 10]);
        let shape = store.create_record_shape(&[field]);
        let record = store.record_of(&shape, &[sequence]);
        let rendered = variable(&store, record, "r".to_owned());
        assert_eq!(rendered.type_name, "RecordValue: a record");
        let field = &rendered.children[0];
        assert_eq!(
            (&*field.name, &*field.type_name),
            ("s", "TupleValue: a tuple")
        );
        let first = &field.children[0];
        assert_eq!(first.name, "01");
        let element = &first.children[0];
        assert_eq!((&*element.name, &*element.value), ("\"x\"", "\"x\""));
        assert_eq!(variable(&store, word, "s".into()).value, "x");
    }
}
