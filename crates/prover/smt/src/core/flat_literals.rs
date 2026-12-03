//! Ported from Z3 (src/ast/rewriter/bool_rewriter.cpp), MIT license.

use crate::core::ast::{AstManager, Expr};

pub struct FlatLiterals {
    pub list: Vec<Expr>,
    stamp: i32,
    literal_stamps: Vec<i32>,
    negated_atom_stamps: Vec<i32>,
}

impl Default for FlatLiterals {
    fn default() -> Self {
        FlatLiterals::new()
    }
}

impl FlatLiterals {
    pub fn new() -> FlatLiterals {
        FlatLiterals {
            list: Vec::new(),
            stamp: 0,
            literal_stamps: vec![0; 1024],
            negated_atom_stamps: vec![0; 1024],
        }
    }

    pub fn clear(&mut self) {
        self.list.clear();
        self.stamp = self.stamp.wrapping_add(1);
    }
}

impl AstManager {
    /// `flatLiterals.add`: adds a literal, and returns whether its complement is already there. An
    /// expression's arguments are older than it, so their handles are smaller.
    pub fn flat_literals_add(&mut self, literal: Expr) -> bool {
        let is_negated = self.is_not(literal);
        let atom = if is_negated {
            self.get_arg(literal, 0)
        } else {
            literal
        } as usize;
        let flat_literals = &mut self.flat_literals;
        let index = literal as usize;
        if index >= flat_literals.literal_stamps.len() {
            let size = (2 * flat_literals.literal_stamps.len()).max(index + 1);
            flat_literals.literal_stamps.resize(size, 0);
            flat_literals.negated_atom_stamps.resize(size, 0);
        }
        let stamp = flat_literals.stamp;
        if flat_literals.literal_stamps[index] == stamp {
            return false;
        }
        let complement_stamp = if is_negated {
            flat_literals.literal_stamps[atom]
        } else {
            flat_literals.negated_atom_stamps[atom]
        };
        if complement_stamp == stamp {
            return true;
        }
        flat_literals.list.push(literal);
        flat_literals.literal_stamps[index] = stamp;
        if is_negated {
            flat_literals.negated_atom_stamps[atom] = stamp;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use prove_decide::Limits;

    use crate::core::ast::{AstManager, SORT_BOOL, SmtSymbol};
    use crate::util::rlimit::ResourceLimit;

    #[test]
    fn finds_a_complementary_pair_and_drops_duplicates() {
        let limits = Limits::new(f64::INFINITY, None, None);
        let mut manager = AstManager::new(ResourceLimit::new(&limits));
        let decl = manager.mk_func_decl(SmtSymbol::Name("p".into()), &[], SORT_BOOL, false);
        let atom = manager.mk_app(decl, &[], SORT_BOOL).unwrap();
        let other = manager.mk_fresh_const(None, SORT_BOOL).unwrap();
        let negated = manager.mk_not(atom).unwrap();
        manager.flat_literals.clear();
        assert!(!manager.flat_literals_add(atom));
        assert!(!manager.flat_literals_add(other));
        assert!(!manager.flat_literals_add(atom));
        assert!(manager.flat_literals_add(negated));
        assert_eq!(manager.flat_literals.list, [atom, other]);
        manager.flat_literals.clear();
        assert!(!manager.flat_literals_add(negated));
        assert!(manager.flat_literals_add(atom));
        assert_eq!(manager.flat_literals.list, [negated]);
    }
}
