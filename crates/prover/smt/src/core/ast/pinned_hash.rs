//! Ported from Z3 4.8.9's get_node_hash (src/ast/ast.cpp), MIT license.
//! The two hoisters enumerate sets in bucket order.
//! The recorded UFNIA port uses a later declaration hash that also mixes in the range.

use std::collections::HashMap;

use prove_num::Int;

use super::{
    AstManager, Expr, FAMILY_USER, KIND_QUANTIFIER, KIND_VAR, OP_ABS, OP_IS_INT, OP_MOD0, OP_NUM,
    OP_PATTERN, OP_TO_INT, OP_TO_REAL, SORT_BOOL, SORT_INT, SORT_REAL, Sort, Z3_ARITH_FAMILY,
    Z3_BASIC_FAMILY, Z3_NULL, Z3_PATTERN_FAMILY, Z3_USER_SORT_FAMILY, get_info_hash,
    get_integer_hash, get_symbol_hash,
};
use crate::util::error::SmtError;
use crate::util::hash::{ast_array_hash, mk_mix, signed_bytes_hash, string_hash};

#[derive(Default)]
pub(crate) struct PinnedHashes(HashMap<Expr, u32>);

impl PinnedHashes {
    pub(crate) fn get(&mut self, m: &AstManager, root: Expr) -> Result<u32, SmtError> {
        if let Some(&hash) = self.0.get(&root) {
            return Ok(hash);
        }
        let mut todo = vec![(root, false)];
        while let Some((expr, exiting)) = todo.pop() {
            if self.0.contains_key(&expr) {
                continue;
            }
            let args = m.get_arg_slice(expr);
            if !exiting && !args.is_empty() {
                todo.push((expr, true));
                todo.extend(args.iter().map(|&arg| (arg, false)));
                continue;
            }
            let hash = match m.kinds[expr as usize] {
                KIND_VAR => combine(
                    m.values[expr as usize] as u32,
                    sort_hash(m, m.sorts[expr as usize]),
                ),
                KIND_QUANTIFIER => {
                    let q = m.get_quantifier(expr)?;
                    mk_mix(
                        sequence(
                            &q.sorts,
                            |s| sort_hash(m, s),
                            if q.is_forall { 31 } else { 19 },
                        ),
                        q.patterns.len() as u32,
                        self.0[&q.body],
                    )
                }
                _ => {
                    let decl_hash = declaration_hash(m, expr)?;
                    sequence(args, |arg| self.0[&arg], decl_hash)
                }
            };
            self.0.insert(expr, hash);
        }
        Ok(self.0[&root])
    }
}

// util/hash.h's combine_hash changed after 4.8.9. Longer AST arrays still use Jenkins mix.
fn combine(mut a: u32, mut b: u32) -> u32 {
    b = b.wrapping_sub(a) ^ (a << 8);
    a = a.wrapping_sub(b);
    b ^= a << 16;
    b.wrapping_sub(a) ^ (a << 10)
}

fn sequence(items: &[i32], hash: impl Fn(i32) -> u32, init: u32) -> u32 {
    match *items {
        [] => init,
        [a] => combine(hash(a), init),
        [a, b] => combine(combine(hash(a), hash(b)), init),
        [a, b, c] => combine(combine(hash(a), hash(b)), combine(hash(c), init)),
        _ => {
            let hashes: Vec<_> = items.iter().copied().map(hash).collect();
            ast_array_hash(&hashes, |h| h, init)
        }
    }
}

fn sort_hash(m: &AstManager, sort: Sort) -> u32 {
    let (family, kind) = match sort {
        SORT_BOOL => (Z3_BASIC_FAMILY, 0),
        SORT_INT => (Z3_ARITH_FAMILY, 1),
        SORT_REAL => (Z3_ARITH_FAMILY, 0),
        // seq_decl_plugin::init registers its type parameter before any user sort.
        _ => (Z3_USER_SORT_FAMILY, (sort - 2) as u32),
    };
    combine(
        string_hash(&m.sort_names[sort as usize], 17),
        get_info_hash(family, kind, &[]),
    )
}

fn declaration_hash(m: &AstManager, expr: Expr) -> Result<u32, SmtError> {
    let decl = m.decls[expr as usize];
    let f = &m.func_decls[decl as usize];
    if f.family == FAMILY_USER {
        let mut hash = get_symbol_hash(&f.name);
        if f.is_skolem {
            hash = combine(hash, get_info_hash(Z3_NULL, Z3_NULL, &[]));
        }
        return Ok(sequence(&f.domain, |s| sort_hash(m, s), hash));
    }
    let sort = m.sorts[expr as usize];
    if decl == OP_NUM {
        let value = m.get_rational_value(expr);
        let integer = |v: &Int| match v.to_i64().and_then(|n| i32::try_from(n).ok()) {
            Some(small) => small as u32,
            None => get_integer_hash(v, signed_bytes_hash),
        };
        let rational = integer(value.num()).wrapping_add(integer(value.den()).wrapping_mul(3));
        // parameter::hash includes the low kind bits (PARAM_RATIONAL=3, PARAM_INT=0).
        let params = [(rational << 2) | 3, u32::from(sort == SORT_INT) << 2];
        return Ok(combine(
            string_hash(&m.sort_names[sort as usize], 17),
            get_info_hash(Z3_ARITH_FAMILY, 0, &params),
        ));
    }
    let sig = m.get_builtin_signature(decl, m.get_arg_slice(expr))?;
    let family = if decl == OP_PATTERN {
        Z3_PATTERN_FAMILY
    } else if decl < OP_NUM {
        Z3_BASIC_FAMILY
    } else {
        Z3_ARITH_FAMILY
    };
    // REM0 precedes MOD0 in 4.8.9's arith_op_kind.
    let kind = sig.kind
        + u32::from(matches!(
            decl,
            OP_MOD0 | OP_TO_REAL | OP_TO_INT | OP_IS_INT | OP_ABS
        ));
    let init = combine(string_hash(sig.name, 17), get_info_hash(family, kind, &[]));
    Ok(sequence(&sig.domain, |s| sort_hash(m, s), init))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::smtlib_parser::parse_smtlib;
    use crate::util::rlimit::ResourceLimit;
    use prove_decide::Limits;

    #[test]
    fn matches_z3_get_ast_hash_for_hoisted_terms() {
        let mut m = AstManager::new(ResourceLimit::new(&Limits::new(f64::INFINITY, None, None)));
        let mut hashes = PinnedHashes::default();
        let script = "(declare-sort Idv 0)
            (declare-fun smt__c () Bool)(declare-fun smt__a () Idv)(declare-fun smt__y () Int)
            (declare-fun smt__z () Int)(declare-fun smt__p (Int) Bool)(declare-fun smt__q (Idv) Bool)
            (assert (smt__q smt__a))(assert (= smt__c (smt__p smt__y)))
            (assert (forall ((x Int)) (smt__p x)))
            (assert (smt__p (+ smt__y smt__z)))(assert (smt__p (mod smt__y 3)))
            (assert (smt__p (ite smt__c smt__y smt__z)))";
        let p = parse_smtlib(script, &mut m, |_, _| Ok(())).unwrap();
        let [q, eq, forall, add, modulo, ite] = p.assertions.as_slice() else {
            panic!()
        };
        for (term, expected) in [
            (*q, 1396550203),
            (*eq, 2332850342),
            (*forall, 2257548061),
            (m.get_arg(*add, 0), 61810508),
            (m.get_arg(*modulo, 0), 1850528658),
            (m.get_arg(*ite, 0), 3055713700),
            (m.mk_numeral(&Int::one()), 2834022186),
            (m.mk_numeral(&Int::from(-3)), 1720972934),
            (
                m.mk_numeral(&((&Int::one() << 104) + (&Int::from(255) << 96))),
                3398286424,
            ),
            (
                m.mk_numeral(&((&Int::one() << 64) + Int::from(123))),
                3950746788,
            ),
        ] {
            assert_eq!(
                hashes.get(&m, term).unwrap(),
                expected,
                "{}",
                m.to_string(term)
            );
        }
    }
}
