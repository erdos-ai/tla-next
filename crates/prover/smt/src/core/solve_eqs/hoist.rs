//! Ported from Z3 4.8.9 (src/ast/rewriter/hoist_rewriter.cpp), MIT license.

use prove_decide::{IntMap, IntSet};

use crate::core::ast::pinned_hash::PinnedHashes;
use crate::core::ast::{AstManager, Decl, Expr, OP_AND, OP_EQ, OP_OR, Sort};
use crate::core::ast_util::mk_not;
use crate::core::expr_safe_replace::ExprSafeReplace;
use crate::core::rewriter_tpl::{LastResult, Reduced, RewriterConfig};
use crate::lp::union_find::{TrailStack, UnionFind, UnionFindUndo};
use crate::util::error::SmtError;
use crate::util::hashtable::ObjHashtable;

pub(super) struct HoistRewriter;

impl RewriterConfig for HoistRewriter {
    fn is_rewriting_patterns(&self) -> bool {
        false
    }

    fn reduce_app(
        &mut self,
        m: &mut AstManager,
        _last_result: &mut LastResult,
        decl: Decl,
        args: &[Expr],
        _sort: Sort,
    ) -> Result<Reduced, SmtError> {
        if m.func_decls[decl as usize].op != OP_OR || args.len() < 2 {
            return Ok(Reduced::Failed);
        }
        if !args
            .iter()
            .all(|&e| m.get_op(e) == OP_AND || (m.is_not(e) && m.get_op(m.get_arg(e, 0)) == OP_OR))
        {
            return Ok(Reduced::Failed);
        }
        m.with_temporaries_keeping(
            |m| hoist_common(m, args),
            |result| result.iter().copied().collect(),
        )
        .map(|result| result.map_or(Reduced::Failed, Reduced::Done))
    }
}

struct Conjuncts {
    predicates: Vec<Expr>,
    equalities: Vec<(usize, usize)>,
}

fn classes(count: usize, pairs: &[(usize, usize)]) -> UnionFind {
    let mut classes = UnionFind::new();
    let mut trail = TrailStack::<UnionFindUndo>::new();
    for _ in 0..count {
        classes.mk_var(&mut trail);
    }
    for &(left, right) in pairs {
        classes.merge(&mut trail, &mut (), left, right);
    }
    classes
}

fn intersect_equalities(
    count: usize,
    previous: &UnionFind,
    pairs: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let current = classes(count, pairs);
    let mut seen = IntSet::default();
    let mut common = Vec::new();
    for &(start, _) in pairs {
        if seen.contains(&start) {
            continue;
        }
        let mut roots = IntMap::default();
        let mut term = start;
        loop {
            seen.insert(term);
            let first = roots.entry(previous.find(term)).or_insert(term);
            if *first != term {
                common.push((term, *first));
            }
            term = current.next(term);
            if term == start {
                break;
            }
        }
    }
    common
}

fn hoist_common(m: &mut AstManager, args: &[Expr]) -> Result<Option<Expr>, SmtError> {
    let mut exprs = Vec::new();
    let mut indices = IntMap::default();
    let mut index = |term| {
        *indices.entry(term).or_insert_with(|| {
            exprs.push(term);
            exprs.len() - 1
        })
    };
    let mut conjunctions = Vec::with_capacity(args.len());
    for &arg in args {
        let negated = m.is_not(arg);
        let conjunction = if negated { m.get_arg(arg, 0) } else { arg };
        let mut predicates = Vec::new();
        let mut equalities = Vec::new();
        for term in m.get_args(conjunction) {
            let term = if negated { mk_not(m, term)? } else { term };
            if m.get_op(term) == OP_EQ {
                equalities.push((index(m.get_arg(term, 0)), index(m.get_arg(term, 1))));
            } else {
                predicates.push(term);
            }
        }
        conjunctions.push(Conjuncts {
            predicates,
            equalities,
        });
    }

    let mut conjunctions = conjunctions.into_iter();
    let first = conjunctions.next().expect("at least two disjuncts");
    let mut hashes = PinnedHashes::default();
    let mut predicates = ObjHashtable::new();
    for term in first.predicates {
        predicates.insert(term as u32, hashes.get(m, term)?);
    }
    let mut equalities = first.equalities;
    for other in conjunctions {
        let mut shared = ObjHashtable::new();
        for term in other.predicates {
            let hash = hashes.get(m, term)?;
            if predicates.contains(term as u32, hash) {
                shared.insert(term as u32, hash);
            }
        }
        predicates = shared;
        equalities = if equalities.is_empty() || other.equalities.is_empty() {
            Vec::new()
        } else {
            intersect_equalities(
                exprs.len(),
                &classes(exprs.len(), &equalities),
                &other.equalities,
            )
        };
        if predicates.is_empty() && equalities.is_empty() {
            return Ok(None);
        }
    }

    let mut subst = ExprSafeReplace::new();
    let mut result = Vec::new();
    for term in predicates.iter().map(|key| key as Expr) {
        if m.is_not(term) {
            subst.insert(m, m.get_arg(term, 0), m.false_expr);
        } else {
            subst.insert(m, term, m.true_expr);
        }
        result.push(term);
    }
    for (term, first) in equalities {
        let (term, first) = (exprs[term], exprs[first]);
        subst.insert(m, term, first);
        result.push(m.mk_eq(term, first)?);
    }
    let mut branches = Vec::with_capacity(args.len());
    for &arg in args {
        let branch = subst.apply(m, arg)?;
        m.release_later(branch)?;
        branches.push(branch);
    }
    subst.release(m)?;
    result.push(m.mk_or(&branches)?);
    m.mk_and(&result).map(Some)
}
