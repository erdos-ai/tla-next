//! Ported from Isabelle2025's Pure/variable.ML, the import and export of schematic variables.
//! Copyright (c) 1986-2025 University of Cambridge, Technische Universitaet Muenchen, and
//! contributors, see LICENSE.

use crate::error::Res;

use super::envir::{Envir, empty_envir, update};
use super::name::{NameContext, make_name_context, variant_list, variant_name};
use super::table::{IndexKey, update_table};
use super::term::{
    Name, Term, Typ, TypNode, add_free_names, add_vars, fold_atyps, fold_types, mk_free, mk_tfree,
};
use super::thm::{Instantiation, Thm, generalize, instantiate};
use super::types::{lookup_ty_env, norm_type};

/// Variable.trade with import true: fixes the schematic variables of a theorem as fresh free ones,
/// derives theorems from it, and makes those variables schematic again.
pub fn trade(derive: impl FnOnce(Thm) -> Res<Vec<Thm>>, thm: &Thm) -> Res<Vec<Thm>> {
    let vars = add_vars(&thm.prop, Vec::new());
    let names = variant_list(
        &thm.hyps
            .iter()
            .fold(add_free_names(&thm.prop, Vec::new()), |used, hyp| {
                add_free_names(hyp, used)
            }),
        &vars
            .iter()
            .map(|variable| variable.name().expect("a Var").clone())
            .collect::<Vec<Name>>(),
    );
    let derived = derive(instantiate(
        &vars
            .iter()
            .zip(&names)
            .map(|(variable, name)| Instantiation {
                variable: variable.clone(),
                term: mk_free(name.clone(), variable.ty().expect("a Var").clone()),
            })
            .collect::<Vec<_>>(),
        thm,
    )?)?;
    let index = derived
        .iter()
        .fold(thm.maxidx, |maxidx, result| maxidx.max(result.maxidx))
        + 1;
    derived
        .iter()
        .map(|result| generalize(&names, index, result))
        .collect()
}

fn visit_type_atoms(term: &Term, mut visit: impl FnMut(&Typ)) {
    fold_types(
        &mut |ty, ()| fold_atyps(&mut |atom, ()| visit(atom), ty, ()),
        term,
        (),
    );
}

pub(crate) struct FixedVars {
    pub env: Envir,
    pub types: Vec<Name>,
    pub terms: Vec<Name>,
}

impl FixedVars {
    pub fn new(conditions: &[Term], mut names: NameContext) -> Res<Self> {
        let mut env = empty_envir(-1);
        let mut types = Vec::new();
        for condition in conditions {
            visit_type_atoms(condition, |atom| {
                if let TypNode::TVar { name, index, sort } = &**atom {
                    let key = IndexKey {
                        name: name.clone(),
                        index: *index,
                    };
                    if lookup_ty_env(&env.tyenv, &key).is_none() {
                        let (fresh, next) = variant_name(name, &names);
                        names = next;
                        env.tyenv =
                            update_table(&env.tyenv, key, mk_tfree(fresh.clone(), sort.clone()));
                        types.push(fresh);
                    }
                }
            });
        }
        let mut terms = Vec::new();
        for var in conditions
            .iter()
            .fold(Vec::new(), |vars, term| add_vars(term, vars))
        {
            let (name, next) = variant_name(var.name().expect("a Var"), &names);
            names = next;
            let free = mk_free(
                name.clone(),
                norm_type(&env.tyenv, var.ty().expect("a Var")),
            );
            env = update(&var, free, &env)?;
            terms.push(name);
        }
        Ok(Self { env, types, terms })
    }
}

pub(crate) fn used_names(terms: &[&Term]) -> NameContext {
    let mut names = Vec::new();
    for term in terms {
        names = add_free_names(term, names);
        visit_type_atoms(term, |ty| {
            if let TypNode::TFree { name, .. } = &**ty {
                names.push(name.clone());
            }
        });
    }
    make_name_context(&names)
}
