use crate::decide::decide;
use prove_decide::{Limits, Verdict};

fn check(statement: &str, expected: Verdict) {
    let text = format!("theory Methods imports Constant Zenon begin lemma t: {statement} end");
    let verdict = decide(&text, &Limits::new(f64::INFINITY, None, None))
        .unwrap()
        .verdict;
    assert_eq!(verdict, expected, "{statement}");
}

#[test]
fn applies_rules_and_method_modifiers() {
    for statement in [
        r#"fixes P Q shows "P & Q ==> P" by (erule conjE)"#,
        r#"fixes P Q shows "P & Q ==> P" by (drule conjD1)"#,
        r#"fixes P Q shows "P & Q ==> (P & Q) & P" by (frule conjD1, rule conjI)"#,
        r#"fixes P Q shows "P & Q ==> P" by (elim conjE)"#,
        r#"fixes P shows "P ==> P" by assumption"#,
        r#"fixes P assumes p: "P" shows "P" proof - show "P" using p by this qed"#,
        r#"fixes P assumes p: "P" shows "P" by (insert p)"#,
        r#"fixes P assumes p: "P" shows "P" proof - show "P" using p by - qed"#,
        r#"fixes P shows "P ==> P" by succeed"#,
        r#"fixes P shows "P => P" by rule"#,
        r#"fixes P shows "P => P" by standard"#,
        r#"fixes P Q shows "P & Q ==> P" by clarify"#,
        r#"fixes P Q shows "P & Q ==> P" by safe"#,
        r#"fixes X Y shows "X = Y ==> X = Y" by (hypsubst, simp)"#,
        r#"fixes P shows "(P = P) & (P = P)" by (rule conjI, simp_all)"#,
        r#"fixes P shows "P = P" by (blast 1)"#,
        r#"fixes P shows "P = P" by (auto 1 1)"#,
        r#"fixes P shows "P = P" by (simp (no_asm))"#,
        r#"fixes P shows "P = P" by (simp (no_asm_simp))"#,
        r#"fixes P shows "P = P" by (simp (no_asm_use))"#,
        r#"fixes P shows "P = P" by (simp (asm_lr))"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "P ==> Q" by (blast intro!: pq)"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "P ==> Q" by (blast dest!: pq)"#,
        r#"fixes P Q assumes pq: "\<And>R. P ==> (Q ==> R) ==> R" shows "P ==> Q" by (blast elim!: pq)"#,
        r#"fixes P Q assumes pq: "\<And>R. P ==> (Q ==> R) ==> R" shows "P ==> Q" by (blast elim: pq)"#,
        r#"fixes P shows "P => P" by (clarify del: subsetI)"#,
        r#"fixes X Y assumes xy: "X = Y" shows "Y = X" by (simp only: flip: xy)"#,
        r#"fixes x y assumes xy: "x = y" shows "y == x" by (fold xy)"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "P ==> Q" by (iprover 8 intro: pq)"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "P ==> Q" by (iprover dest!: pq del: impI)"#,
        r#"fixes P Q shows "P => Q ==> P ==> Q" by (erule (1) impE)"#,
        r#"fixes P Q shows "P => Q ==> P ==> Q" by (drule (1) mp)"#,
        r#"fixes P Q shows "P => Q ==> P ==> (P => Q) & Q" by (frule (1) mp, rule conjI)"#,
        r#"fixes X Y shows "X = Y ==> X \<union> {} = Y" by (simp (no_asm_simp))"#,
    ] {
        check(statement, Verdict::Unsat);
    }
}

#[test]
fn rejects_invalid_refinements() {
    for statement in [
        r#"fixes P Q shows "P & Q ==> (P & Q) & P" by (drule conjD1, rule conjI)"#,
        r#"fixes P Q shows "P & Q ==> FALSE" by (erule conjE)"#,
        r#"fixes P Q shows "P ==> Q" by (frule conjD1)"#,
        r#"fixes P shows "P ==> P" by fail"#,
        r#"fixes P shows "P" by succeed"#,
        r#"fixes P shows "P" by rule"#,
        r#"fixes X shows "X \<union> {} = X" by (simp del: unionEmpty)"#,
        r#"fixes P Q assumes eq: "P = Q" shows "FALSE" by (fold eq)"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "Q" by (iprover 8 intro: pq)"#,
        r#"fixes P Q shows "P => Q ==> Q" by (frule (1) mp)"#,
        r#"fixes P Q shows "P & Q ==> P" by (erule (2147483647) conjE)"#,
        r#"fixes P Q assumes pq: "P ==> Q" shows "Q" by (auto intro!: pq)"#,
    ] {
        check(statement, Verdict::Unknown);
    }
}
