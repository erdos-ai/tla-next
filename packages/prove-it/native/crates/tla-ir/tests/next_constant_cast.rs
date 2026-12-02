use tla_ir::{decode, encode};

fn bytes() -> Vec<u8> {
    std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../tests/conformance/ir/examples/specifications/transaction_commit/TCommit.ir"
    ))
    .unwrap()
}

#[test]
fn a_next_state_relation_failing_at_a_substituted_constant_round_trips() {
    let mut ir = decode(&bytes()).unwrap();
    assert_eq!(ir.model.startup.next_cast, None);
    for cast in [tla_ir::NextCast::Declaration, tla_ir::NextCast::Parameter] {
        ir.model.startup.next_cast = Some(cast);
        let decoded = decode(&encode(&ir)).unwrap();
        assert_eq!(decoded.model.startup.next_cast, Some(cast));
        assert_eq!(decoded.model.startup, ir.model.startup);
        assert_eq!(decoded.model.next_substitution, ir.model.next_substitution);
    }
}

#[test]
fn an_ir_without_the_cast_encodes_as_before() {
    let bytes = bytes();
    assert_eq!(encode(&decode(&bytes).unwrap()), bytes);
}

#[test]
fn effects_of_splitting_the_next_state_relation_round_trip() {
    let mut ir = decode(&bytes()).unwrap();
    let text = ir.texts.len() as tla_ir::TextId;
    ir.texts.push("the bound".into());
    ir.model.startup.split_effects = Some(tla_ir::SplitEffects {
        printed: vec![text],
        random_before: 0x123456789abc,
        random_after: 0xfedcba987654,
    });
    let decoded = decode(&encode(&ir)).unwrap();
    assert_eq!(decoded.model.startup, ir.model.startup);
    assert_eq!(decoded.texts[text as usize], ir.texts[text as usize]);
}
