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

#[test]
fn certifies_goal_tactics_and_rule_attributes() {
    for statement in [
        r#"fixes p x y shows "(IF p THEN IF p THEN x ELSE y ELSE y) = (IF p THEN x ELSE y)" by auto"#,
        r#"fixes p shows "IF p THEN p ELSE p ==> p" by auto"#,
        r#"fixes p x y assumes h: "PROP simp_implies(Trueprop(p),Trueprop(x=y)) ==> (IF p THEN x ELSE x) = (IF p THEN y ELSE y)" shows "TRUE" by (simp cong: h)"#,
        r#"fixes x :: c shows "\<And>x. x=x" by (rule_tac a=x in refl)"#,
        r#"fixes P :: c shows "\<And>P. P=P" by (rule_tac a=P in refl)"#,
        r#"fixes y :: c shows "\<And>x. x=x" by (rename_tac y, rule_tac a=y in refl)"#,
        r#"fixes x :: c shows "\<And>y. x=x" by (rule_tac a=x in refl)"#,
        r#"shows "\<And>x. \<And>x. x = x" by (rule_tac a=xa in refl)"#,
        r#"shows "\<And>x. \<And>y. x = x" by (rule_tac a=x in refl)"#,
        r#"fixes x shows "\<And>y. x = x" by (rule_tac a=z for z in refl)"#,
        r#"fixes x :: c shows "\<And>y. x == x" by (rule_tac 'a=c and x=x in Pure.reflexive)"#,
        r#"fixes P shows "P ==> P" by (subgoal_tac q for q, assumption, assumption)"#,
        r#"fixes P Q shows "P ==> Q ==> Q" by (thin_tac x for x)"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule_tac A=z for z in conjI, rule p, rule q)"#,
        r#"shows "\<And>x. x = x" by (rule_tac a=x in refl)"#,
        r#"fixes P shows "P ==> P" by (subgoal_tac P P)"#,
        r#"shows "\<forall>x : x=x" by (rule allI[rename_abs y], rule refl)"#,
        r#"fixes P Q assumes p: "P" and q: "~P" shows "Q" using q by (rule p[swapped])"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule conjI[consumes -1, OF p q])"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule conjI[consumes, OF p q])"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "P ==> Q" by (auto iff: eq)"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "Q ==> P" by (force iff add: eq)"#,
        r#"fixes P assumes n: "~P" shows "P ==> FALSE" by (fastforce iff: n)"#,
        r#"fixes P assumes p: "P" shows "P" by (fastforce iff: p)"#,
        r#"fixes P Q R assumes eq: "R ==> (P <=> Q)" shows "R ==> P ==> Q" by (auto iff add: eq)"#,
        r#"fixes x shows "x = x" by (simp cong: condCong)"#,
        r#"fixes x shows "x = x" by (simp cong add: iff_cong)"#,
        r#"fixes x shows "x = x" by (simp cong del: imp_cong)"#,
        r#"fixes x shows "x = x" by (clarsimp cong add: condFullCong)"#,
        r#"fixes P Q shows "P & Q ==> P" by (erule_tac conjE)"#,
        r#"fixes P Q shows "P & Q ==> P" by (drule_tac conjD1)"#,
        r#"fixes P Q shows "P & Q ==> (P & Q) & P" by (frule_tac conjD1, rule_tac conjI)"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule_tac A=P and B=Q in conjI, rule p, rule q)"#,
        r#"fixes P Q shows "P & Q ==> P" by (erule_tac A=P in conjE)"#,
        r#"fixes P Q shows "P & Q ==> P" by (drule_tac A=P in conjD1)"#,
        r#"fixes P Q shows "P & Q ==> (P & Q) & P" by (frule_tac A=P in conjD1, rule conjI)"#,
        r#"fixes P assumes p: "P" shows "P" by (cut_tac p)"#,
        r#"fixes P Q assumes p: "P" and pq: "P ==> Q" shows "Q" by (cut_tac pq, assumption, rule p)"#,
        r#"fixes P Q assumes p: "P & Q" shows "P" by (cut_tac A=P and B=Q in conjD1, rule p)"#,
        r#"fixes P shows "P ==> P" by (subgoal_tac P)"#,
        r#"fixes P Q shows "Q ==> P ==> P" by (thin_tac Q)"#,
        r#"shows "\<And>x. x = x" by (rename_tac y, rule_tac a=y in refl)"#,
        r#"fixes P Q shows "P ==> Q ==> P & Q" by (rule conjI, rotate_tac [1-2] -1)"#,
        r#"fixes P Q shows "P ==> Q ==> P & Q" by (rule conjI, rotate_tac [!] -1)"#,
        r#"fixes P Q shows "P ==> Q ==> P & Q" by (rule conjI, rotate_tac [1-] 1)"#,
        r#"fixes P Q shows "P ==> Q ==> P & Q" by (rule conjI, rotate_tac [2])"#,
        r#"fixes P shows "P ==> ~P ==> FALSE" by contradiction"#,
        r#"fixes P Q shows "(P ==> Q) ==> P => Q" by atomize"#,
        r#"fixes P shows "P ==> P" by (atomize (full), rule impI)"#,
        r#"fixes x y assumes e: "x = y" shows "x = y" by (simplesubst e, rule refl)"#,
        r#"fixes x y assumes e: "x == y" shows "x = y" by (simplesubst e, rule refl)"#,
        r#"fixes x y shows "x = y ==> y = y" by (hypsubst_thin, rule refl)"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule conjI[rotated, OF q p])"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule conjI[rotated -1, OF q p])"#,
        r#"fixes P Q shows "P & Q ==> P" by (erule conjD1[elim_format])"#,
        r#"fixes P x y z assumes e: "x = y" shows "(IF P THEN x ELSE z) = (IF P THEN y ELSE z)" by (simp only: e)"#,
        r#"fixes P x y z assumes e: "x = y" shows "(IF P THEN x ELSE z) = (IF P THEN y ELSE z)" by (simp only: e cong: condCong cong del: condCong)"#,
        r#"fixes x y assumes h: "x ==> y" shows "x ==> y" by (rule h[rename_abs])"#,
        r#"fixes P Q assumes r: "P ==> Q" and h: P shows Q using h by (induct rule: r[consumes 1, rename_abs])"#,
        r#"fixes P shows "P ==> P" by (rotate_tac [2-3] 0)"#,
    ] {
        check(statement, Verdict::Unsat);
    }
}

#[test]
fn rejects_failed_goal_tactics_and_rule_attributes() {
    for statement in [
        r#"fixes p x y shows "(x = IF p THEN x ELSE y)" by auto"#,
        r#"fixes p x y shows "IF p THEN x = y" by auto"#,
        r#"fixes x :: c shows "\<And>x. x=x" by (rule_tac a=xa in refl)"#,
        r#"fixes x :: c shows "\<And>y. x=x" by (rule_tac a=y in refl)"#,
        r#"shows "\<And>x. \<And>x. x = x" by (rule_tac a=x in refl)"#,
        r#"shows "\<And>x. \<And>y. x = x" by (rule_tac a=y in refl)"#,
        r#"fixes P shows "P ==> P" by (thin_tac x for x)"#,
        r#"shows "TRUE" by (rule_tac 'a=c in trueI)"#,
        r#"fixes P assumes p: "P" shows "P" by (rule p[rename_abs y])"#,
        r#"fixes P Q assumes p: "P" shows "Q" by (rule p[swapped])"#,
        r#"fixes P assumes p: "P" shows "P" by (rule p[consumes nope])"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "Q" by (auto iff: eq)"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "Q ==> P" by (auto iff del: eq)"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "Q ==> P" by (auto iff?: eq)"#,
        r#"fixes P Q assumes eq: "P <=> Q" shows "P ==> P" by (auto iff add?: eq)"#,
        r#"fixes x assumes h: "x" shows "x = x" by (simp cong: h)"#,
        r#"fixes P shows "P" by (auto cong del: condCong)"#,
        r#"fixes P Q shows "P & Q ==> (P & Q) & P" by (drule_tac conjD1, rule_tac conjI)"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule_tac A=Q and B=P in conjI, rule p, rule q)"#,
        r#"fixes P shows "P" by (subgoal_tac P)"#,
        r#"fixes P Q shows "Q ==> P ==> P" by (thin_tac P)"#,
        r#"shows "\<And>x. x = x" by (rename_tac y z, rule_tac a=y in refl)"#,
        r#"fixes P shows "P ==> P" by (rotate_tac 2)"#,
        r#"fixes P shows "P ==> FALSE" by contradiction"#,
        r#"fixes P shows "P ==> P" by atomize"#,
        r#"fixes P assumes p: "P" shows "P" using p by (atomize (full))"#,
        r#"fixes x y assumes e: "x = y" shows "TRUE" by (simplesubst e, rule trueI)"#,
        r#"fixes x y shows "x = y ==> FALSE" by hypsubst_thin"#,
        r#"fixes P Q assumes p: "P" and q: "Q" shows "P & Q" by (rule conjI[rotated 3, OF q p])"#,
        r#"fixes P Q shows "P & Q ==> Q" by (erule conjD1[elim_format])"#,
        r#"fixes P x y z assumes e: "x = y" shows "(IF P THEN x ELSE z) = (IF P THEN y ELSE z)" by (simp only: e cong: condCong)"#,
    ] {
        check(statement, Verdict::Unknown);
    }
}

#[test]
fn classical_search_methods_match_isabelle() {
    for (method, split) in [
        ("safe_step", false),
        ("inst_step", false),
        ("clarify_step", false),
        ("step", true),
        ("slow_step", true),
        ("slow", true),
        ("best", true),
        ("deepen", true),
    ] {
        for (goal, proved) in [
            ("p ==> p", true),
            ("p", false),
            ("(p => p) & (p => p)", split),
        ] {
            let verdict = if proved {
                Verdict::Unsat
            } else {
                Verdict::Unknown
            };
            check(&format!(r#"fixes p shows "{goal}" by {method}"#), verdict);
        }
    }
    for method in ["fastforce", "slowsimp", "bestsimp"] {
        check(
            &format!(r#"fixes p shows "p \<union> {{}} = p" by {method}"#),
            Verdict::Unsat,
        );
        check(
            &format!(r#"fixes p shows "p" by {method}"#),
            Verdict::Unknown,
        );
    }
    for method in [
        "(deepen 0)",
        "(slow intro: refl)",
        "(fastforce simp only: refl)",
    ] {
        check(
            &format!(r#"fixes p shows "p ==> p" by {method}"#),
            Verdict::Unsat,
        );
    }
    check(
        r#"fixes p shows "p ==> p" by (deepen 11)"#,
        Verdict::Unknown,
    );
}

#[test]
fn locale_methods_remove_duplicate_subgoals() {
    for method in ["intro_locales", "unfold_locales"] {
        check(
            &format!(r#"fixes p shows "p & p ==> p & p" by (rule conjI, {method}, erule conjE)"#),
            Verdict::Unsat,
        );
        check(
            &format!(r#"fixes p assumes h: "p" shows "p" using h by {method}"#),
            Verdict::Unknown,
        );
    }
    check(
        r#"fixes p shows "p ==> p" by intro_classes"#,
        Verdict::Unknown,
    );
}

#[test]
fn sleeps_for_isabelle_real_arguments() {
    for method in ["(sleep 0)", "(sleep 0.001)", "(sleep -1)"] {
        check(
            &format!(r#"fixes p shows "p ==> p" by {method}"#),
            Verdict::Unsat,
        );
    }
    for method in ["sleep", "(sleep -0.001)", "(sleep 0E1)", r#"(sleep "0")"#] {
        check(
            &format!(r#"fixes p shows "p ==> p" by {method}"#),
            Verdict::Unknown,
        );
    }
    check(r#"fixes p shows "p" by (sleep 0)"#, Verdict::Unknown);
}
