// Ported from Z3 (src/math/lp/nra_solver.cpp, src/math/lp/nla_coi.cpp), MIT license, see
// z3-license.txt.
use std::collections::{HashMap, HashSet};

use prove_num::{Int, Rational, get_lcm};

use crate::lp::constraints::{KIND_EQ, KIND_GE, KIND_GT, KIND_LE, KIND_LT, KIND_NE, LarConstraint};
use crate::lp::explanation::Explanation;
use crate::lp::lar_solver::LarSolver;
use crate::lp::lar_term::LarTerm;
use crate::lp::nla_core::{Nla, get_val};
use crate::lp::nla_emonics::Emonics;
use crate::lp::nla_types::{Ineq, LemmaBuilder, mk_term_ineq};
use crate::nlsat::algebraic::{AlgebraicManager, Anum};
use crate::nlsat::atoms::FALSE_LITERAL;
use crate::nlsat::polynomial::{Monomial, Polynomial, PolynomialManager, Var};
use crate::nlsat::solver::NlsatSolver;
use crate::nlsat::types::{Atom, IneqAtom, IneqKind};
use crate::util::error::SmtError;
use crate::util::lbool::LBool;
use crate::util::ordered_map::OrderedSet;

#[derive(Default)]
struct Occurrences {
    constraints: Vec<usize>,
    monics: Vec<usize>,
    terms: Vec<usize>,
}

struct Cone {
    vars: HashSet<usize>,
    constraints: OrderedSet<usize>,
    monics: HashSet<usize>,
}

fn get_constraint_coeffs(
    lra: &LarSolver<'_>,
    constraint: &LarConstraint,
) -> Vec<(usize, Rational)> {
    match lra.columns[constraint.column].term {
        Some(term) => lra.terms[term]
            .iter()
            .map(|entry| (entry.0, entry.1.clone()))
            .collect(),
        None => vec![(constraint.column, Rational::one())],
    }
}

fn get_cone_of_influence(nla: &Nla<'_, '_>) -> Result<Cone, SmtError> {
    let lra = &*nla.lra;
    let mut occurrences: Vec<Occurrences> = Vec::new();
    occurrences.resize_with(lra.get_column_count(), Occurrences::default);
    for (index, constraint) in lra.constraints.constraints.iter().enumerate() {
        if !constraint.is_active {
            continue;
        }
        for entry in get_constraint_coeffs(lra, constraint) {
            occurrences[entry.0].constraints.push(index);
        }
    }
    for monic in &nla.emons.monics {
        for lp_var in &monic.vars {
            occurrences[*lp_var].monics.push(monic.variable);
        }
    }
    for term in &lra.terms {
        for entry in term.iter() {
            occurrences[entry.0].terms.push(term.column);
        }
    }
    let mut todo = nla.to_refine.elems.clone();
    let mut cone = Cone {
        vars: HashSet::new(),
        constraints: OrderedSet::new(),
        monics: HashSet::new(),
    };
    let mut index = 0;
    while index < todo.len() {
        let lp_var = todo[index];
        index += 1;
        if !cone.vars.insert(lp_var) {
            continue;
        }
        let occurring = &occurrences[lp_var];
        for constraint_index in &occurring.constraints {
            cone.constraints.insert(*constraint_index);
            let constraint = &lra.constraints.constraints[*constraint_index];
            for entry in get_constraint_coeffs(lra, constraint) {
                todo.push(entry.0);
            }
        }
        todo.extend_from_slice(&occurring.monics);
        for term_column in &occurring.terms {
            for entry in lra.get_term(*term_column)?.iter() {
                todo.push(entry.0);
            }
            todo.push(*term_column);
        }
        if lra.has_term(lp_var) {
            for entry in lra.get_term(lp_var)?.iter() {
                todo.push(entry.0);
            }
        }
        if nla.emons.is_monic_var(lp_var) {
            cone.monics.insert(lp_var);
            todo.extend_from_slice(&nla.emons.get(lp_var).vars);
        }
    }
    Ok(cone)
}

fn has_large_dyadic_denominator(value: &Rational) -> bool {
    let den = value.den();
    *den >= (Int::one() << 24) && (den & &(den - &Int::one())) == 0
}

fn is_dyadic_artifact(lra: &LarSolver<'_>, constraint: &LarConstraint) -> bool {
    constraint.is_auxiliary
        && (has_large_dyadic_denominator(&constraint.rhs.x)
            || get_constraint_coeffs(lra, constraint)
                .iter()
                .any(|entry| has_large_dyadic_denominator(&entry.1)))
}

struct Definitions {
    definitions: Vec<Option<Polynomial>>,
    denominators: Vec<Int>,
}

impl Definitions {
    fn monomial_columns(&self) -> HashMap<Monomial, (usize, Rational)> {
        let mut columns = HashMap::new();
        for (column, definition) in self.definitions.iter().enumerate() {
            if let Some(poly) = definition
                && poly.size() == 1
            {
                columns.entry(poly.monomial_at(0)).or_insert_with(|| {
                    (
                        column,
                        Rational::of(self.denominators[column].clone(), poly.coeff_at(0)),
                    )
                });
            }
        }
        columns
    }
}

fn atom_term(
    pm: &mut PolynomialManager,
    atom: &IneqAtom,
    columns: &HashMap<Monomial, (usize, Rational)>,
) -> Result<Option<(LarTerm, Rational)>, SmtError> {
    let mut product: Option<Polynomial> = None;
    for (polynomial, &even) in atom.polynomials.iter().zip(&atom.is_even) {
        let factor = if even {
            pm.mul(polynomial, polynomial)?
        } else {
            polynomial.clone()
        };
        product = Some(match product {
            None => factor,
            Some(previous) => pm.mul(&previous, &factor)?,
        });
    }
    let polynomial = product.unwrap_or_else(|| pm.one());
    let mut term = LarTerm::new();
    let mut bound = Rational::zero();
    for index in 0..polynomial.size() {
        let monomial = polynomial.monomial_at(index);
        let coeff = Rational::from_int(polynomial.coeff_at(index));
        if monomial == pm.unit() {
            bound = bound.sub(&coeff);
        } else if let Some((column, scale)) = columns.get(&monomial) {
            term.add_monomial(&coeff.mul(scale), *column);
        } else {
            return Ok(None);
        }
    }
    Ok(Some((term, bound)))
}

pub struct NraSolver {
    solver: NlsatSolver,
    values: Vec<Anum>,
    lp2nl: HashMap<usize, Var>,
}

impl Default for NraSolver {
    fn default() -> NraSolver {
        NraSolver {
            solver: NlsatSolver::new(None, None),
            values: Vec::new(),
            lp2nl: HashMap::new(),
        }
    }
}

impl NraSolver {
    pub fn am(&mut self) -> &mut AlgebraicManager {
        &mut self.solver.am
    }

    pub fn steps(&self) -> u64 {
        self.solver.steps()
    }

    fn mk_definitions(
        &mut self,
        emons: &Emonics,
        lra: &LarSolver<'_>,
        is_included: impl Fn(usize) -> bool,
    ) -> Result<Definitions, SmtError> {
        let solver = &mut self.solver;
        let mut definitions: Vec<Option<Polynomial>> = Vec::new();
        let mut denominators: Vec<Int> = Vec::new();
        for lp_var in 0..lra.columns.len() {
            if !is_included(lp_var) {
                definitions.push(None);
                denominators.push(Int::zero());
                continue;
            }
            let variable = solver.mk_var(lra.is_int(lp_var));
            self.lp2nl.insert(lp_var, variable);
            if emons.is_monic_var(lp_var) {
                let mut definition: Option<Polynomial> = None;
                let mut denominator = Int::one();
                for factor in &emons.get(lp_var).vars {
                    denominator = &denominators[*factor] * &denominator;
                    let factor_definition = definitions[*factor]
                        .clone()
                        .expect("a monomial's factor is included with it");
                    definition = Some(match definition {
                        None => factor_definition,
                        Some(definition) => solver.pm.mul(&definition, &factor_definition)?,
                    });
                }
                definitions.push(Some(
                    definition.unwrap_or_else(|| solver.pm.mk_var(variable, 1)),
                ));
                denominators.push(denominator);
                continue;
            }
            if lra.has_term(lp_var) {
                let term: Vec<(usize, Rational)> = lra
                    .get_term(lp_var)?
                    .iter()
                    .map(|entry| (entry.0, entry.1.clone()))
                    .collect();
                let denominator = term.iter().fold(Int::one(), |result, entry| {
                    get_lcm(
                        entry
                            .1
                            .div(&Rational::from_int(denominators[entry.0].clone()))
                            .den(),
                        &result,
                    )
                });
                let mut definition: Option<Polynomial> = None;
                for entry in &term {
                    let coeff = entry.1.mul(&Rational::of(
                        denominator.clone(),
                        denominators[entry.0].clone(),
                    ));
                    let constant = solver.pm.mk_const(coeff.num());
                    let scaled = solver.pm.mul(
                        &constant,
                        definitions[entry.0]
                            .as_ref()
                            .expect("a term's column is included with it"),
                    )?;
                    definition = Some(match definition {
                        None => scaled,
                        Some(definition) => solver.pm.add(&definition, &scaled),
                    });
                }
                definitions.push(Some(definition.unwrap_or_else(|| solver.pm.zero())));
                denominators.push(denominator);
                continue;
            }
            definitions.push(Some(solver.pm.mk_var(variable, 1)));
            denominators.push(Int::one());
        }
        Ok(Definitions {
            definitions,
            denominators,
        })
    }

    fn add_constraint(
        &mut self,
        lra: &LarSolver<'_>,
        constraint_index: usize,
        definitions: &Definitions,
    ) -> Result<u32, SmtError> {
        let solver = &mut self.solver;
        let constraint = &lra.constraints.constraints[constraint_index];
        let rhs = &constraint.rhs.x;
        let coeffs = get_constraint_coeffs(lra, constraint);
        let denominator = coeffs.iter().fold(rhs.den().clone(), |result, entry| {
            get_lcm(
                &result,
                entry
                    .1
                    .div(&Rational::from_int(
                        definitions.denominators[entry.0].clone(),
                    ))
                    .den(),
            )
        });
        let mut polynomial = solver
            .pm
            .mk_const(&(-(rhs.num() * &denominator) / rhs.den()));
        for entry in &coeffs {
            let coeff = entry.1.mul(&Rational::of(
                denominator.clone(),
                definitions.denominators[entry.0].clone(),
            ));
            let constant = solver.pm.mk_const(coeff.num());
            let product = solver.pm.mul(
                definitions.definitions[entry.0]
                    .as_ref()
                    .expect("a constraint's column is included with it"),
                &constant,
            )?;
            polynomial = solver.pm.add(&polynomial, &product);
        }
        let (kind, negated) = match constraint.kind {
            KIND_LE => (IneqKind::Gt, true),
            KIND_GE => (IneqKind::Lt, true),
            KIND_LT => (IneqKind::Lt, false),
            KIND_GT => (IneqKind::Gt, false),
            KIND_EQ => (IneqKind::Eq, false),
            KIND_NE => (IneqKind::Eq, true),
            kind => {
                return Err(SmtError::Invariant(format!(
                    "unknown LP constraint kind {kind}"
                )));
            }
        };
        let literal = solver.mk_ineq_literal(kind, &[polynomial], &[false]) ^ u32::from(negated);
        solver.mk_external_clause(&[literal], Some(constraint_index as u32));
        Ok(literal)
    }

    pub fn check(
        nla: &mut Nla<'_, '_>,
        max_conflicts: Option<u64>,
        budget: Option<u64>,
    ) -> Result<LBool, SmtError> {
        let result = NraSolver::check_in_scope(nla, max_conflicts, budget);
        nla.core.nra.solver.limit.detach();
        result
    }

    fn check_in_scope(
        nla: &mut Nla<'_, '_>,
        max_conflicts: Option<u64>,
        budget: Option<u64>,
    ) -> Result<LBool, SmtError> {
        let cone = {
            let nra = &mut nla.core.nra;
            nra.solver = NlsatSolver::new(Some(nla.limit), budget);
            nra.solver.max_conflicts = max_conflicts;
            nra.values.clear();
            nra.lp2nl.clear();
            get_cone_of_influence(nla)?
        };
        let core = &mut *nla.core;
        let lra = &*nla.lra;
        let definitions = core
            .nra
            .mk_definitions(&core.emons, lra, |lp_var| cone.vars.contains(&lp_var))?;
        for monic in &core.emons.monics {
            if cone.monics.contains(&monic.variable)
                && lra.is_int(monic.variable)
                && monic.vars.iter().any(|&column| !lra.is_int(column))
            {
                let column = monic.variable;
                let solver = &mut core.nra.solver;
                let variable = solver.pm.mk_var(core.nra.lp2nl[&column], 1);
                let scaled = solver
                    .pm
                    .mul_const(&definitions.denominators[column], &variable);
                let def = definitions.definitions[column]
                    .as_ref()
                    .expect("a monomial in the cone has a definition");
                let difference = solver.pm.sub(&scaled, def);
                let equality = solver.mk_ineq_literal(IneqKind::Eq, &[difference], &[false]);
                solver.mk_external_clause(&[equality], None);
            }
        }
        let mut skipped = OrderedSet::new();
        for constraint_index in cone.constraints.iter() {
            if is_dyadic_artifact(lra, &lra.constraints.constraints[*constraint_index]) {
                skipped.insert(*constraint_index);
                continue;
            }
            core.nra
                .add_constraint(lra, *constraint_index, &definitions)?;
        }
        loop {
            match nla.nra.solver.check()? {
                LBool::False => {
                    let mut explanation = Explanation::new();
                    for constraint_index in nla.nra.solver.get_core() {
                        explanation.push(constraint_index as usize);
                    }
                    LemmaBuilder::new(nla).add_explanation(nla, &explanation);
                    nla.set_use_nra_model(true);
                    return Ok(LBool::False);
                }
                LBool::True => {
                    nla.nra.solver.restore_order();
                    if NraSolver::validate_model(nla, Some((&cone, &skipped)))? == LBool::True {
                        return Ok(LBool::True);
                    }
                    if skipped.is_empty() {
                        break;
                    }
                    let nra = &mut nla.core.nra;
                    nra.values.clear();
                    for &index in skipped.iter() {
                        nra.add_constraint(nla.lra, index, &definitions)?;
                    }
                    skipped.clear();
                }
                LBool::Undef => break,
            }
        }
        NraSolver::validate_lp_assignment(nla)
    }

    fn validate_lp_assignment(nla: &mut Nla<'_, '_>) -> Result<LBool, SmtError> {
        nla.core.nra.lp2nl.clear();
        nla.core.nra.values.clear();
        NraSolver::validate_model(nla, None)
    }

    fn validate_model(
        nla: &mut Nla<'_, '_>,
        enforced: Option<(&Cone, &OrderedSet<usize>)>,
    ) -> Result<LBool, SmtError> {
        nla.lra.init_model();
        let core = &mut *nla.core;
        let lra = &*nla.lra;
        for (constraint_index, constraint) in lra.constraints.constraints.iter().enumerate() {
            if !constraint.is_active
                || core
                    .nra
                    .is_constraint_satisfied(&core.emons, lra, constraint)?
            {
                continue;
            }
            if enforced.is_some_and(|(cone, skipped)| {
                cone.constraints.contains(&constraint_index) && !skipped.contains(&constraint_index)
            }) {
                return Err(SmtError::Invariant(format!(
                    "nlsat's model violates constraint {constraint_index}"
                )));
            }
            return Ok(LBool::Undef);
        }
        for monic in &core.emons.monics {
            if core
                .nra
                .is_monic_satisfied(&core.emons, lra, monic.variable, &monic.vars)?
            {
                continue;
            }
            if enforced.is_some_and(|(cone, _)| cone.monics.contains(&monic.variable)) {
                return Err(SmtError::Invariant(format!(
                    "nlsat's model violates monomial {}",
                    monic.variable
                )));
            }
            return Ok(LBool::Undef);
        }
        for column in 0..lra.get_column_count() {
            if lra.is_int(column) {
                let value = core.nra.get_value(&core.emons, lra, column)?;
                if !core.nra.am().is_int(&value)? {
                    return Ok(LBool::Undef);
                }
            }
        }
        nla.set_use_nra_model(true);
        Ok(LBool::True)
    }

    pub fn value(nla: &mut Nla<'_, '_>, lp_var: usize) -> Result<Anum, SmtError> {
        let core = &mut *nla.core;
        core.nra.get_value(&core.emons, nla.lra, lp_var)
    }

    fn get_value(
        &mut self,
        emons: &Emonics,
        lra: &LarSolver<'_>,
        lp_var: usize,
    ) -> Result<Anum, SmtError> {
        for column in self.values.len()..=lp_var {
            let am = &mut self.solver.am;
            if emons.is_monic_var(column) {
                let mut product = Anum::new(Rational::one());
                for factor in &emons.get(column).vars {
                    product = am.mul(&product, &self.values[*factor])?;
                }
                self.values.push(product);
                continue;
            }
            if lra.has_term(column) {
                let mut sum = Anum::new(Rational::zero());
                for entry in lra.get_term(column)?.iter() {
                    let product = am.mul(&Anum::new(entry.1.clone()), &self.values[entry.0])?;
                    sum = am.add(&sum, &product)?;
                }
                self.values.push(sum);
                continue;
            }
            let value = match self.lp2nl.get(&column) {
                None => Anum::new(get_val(lra, column).clone()),
                Some(variable) => self.solver.get_value(*variable),
            };
            self.values.push(value);
        }
        Ok(self.values[lp_var].clone())
    }

    fn is_monic_satisfied(
        &mut self,
        emons: &Emonics,
        lra: &LarSolver<'_>,
        lp_var: usize,
        vars: &[usize],
    ) -> Result<bool, SmtError> {
        let mut product = Anum::new(Rational::one());
        for factor in vars {
            let value = self.get_value(emons, lra, *factor)?;
            product = self.solver.am.mul(&product, &value)?;
        }
        let value = self.get_value(emons, lra, lp_var)?;
        Ok(self.solver.am.compare(&value, &product)? == 0)
    }

    fn is_constraint_satisfied(
        &mut self,
        emons: &Emonics,
        lra: &LarSolver<'_>,
        constraint: &LarConstraint,
    ) -> Result<bool, SmtError> {
        let coeffs = get_constraint_coeffs(lra, constraint);
        let mut sum = Anum::new(constraint.rhs.x.neg());
        for entry in coeffs {
            let value = self.get_value(emons, lra, entry.0)?;
            let product = self.solver.am.mul(&Anum::new(entry.1), &value)?;
            sum = self.solver.am.add(&sum, &product)?;
        }
        let sign = self.solver.am.compare(&sum, &Anum::new(Rational::zero()))?;
        Ok(match constraint.kind {
            KIND_LE => sign <= 0,
            KIND_GE => sign >= 0,
            KIND_LT => sign < 0,
            KIND_GT => sign > 0,
            KIND_EQ => sign == 0,
            KIND_NE => sign != 0,
            kind => {
                return Err(SmtError::Invariant(format!(
                    "unknown LP constraint kind {kind}"
                )));
            }
        })
    }

    pub fn check_assignment(nla: &mut Nla<'_, '_>) -> Result<LBool, SmtError> {
        let result = NraSolver::check_assignment_in_scope(nla);
        nla.core.nra.solver.limit.detach();
        result
    }

    fn check_assignment_in_scope(nla: &mut Nla<'_, '_>) -> Result<LBool, SmtError> {
        let cone = {
            let nra = &mut nla.core.nra;
            nra.solver = NlsatSolver::new(Some(nla.limit), None);
            nra.lp2nl.clear();
            get_cone_of_influence(nla)?
        };
        let core = &mut *nla.core;
        let lra = &*nla.lra;
        let definitions = core.nra.mk_definitions(&core.emons, lra, |_| true)?;
        core.nra.values.clear();
        let assignment = (0..lra.columns.len())
            .map(|lp_var| Some(Anum::new(get_val(lra, lp_var).clone())))
            .collect::<Vec<_>>();
        let mut literal_constraints = HashMap::new();
        for constraint_index in cone.constraints.iter() {
            let literal = core
                .nra
                .add_constraint(lra, *constraint_index, &definitions)?;
            if literal == FALSE_LITERAL {
                let mut explanation = Explanation::new();
                explanation.push(*constraint_index);
                LemmaBuilder::new(nla).add_explanation(nla, &explanation);
                nla.is_check_feasible = true;
                return Ok(LBool::False);
            }
            literal_constraints.insert(literal, *constraint_index);
        }
        match core.nra.solver.check_assignment(&assignment)? {
            (LBool::False, clause) => NraSolver::add_lemma(
                nla,
                &clause,
                &literal_constraints,
                &definitions.monomial_columns(),
            ),
            (LBool::True, _) => NraSolver::validate_lp_assignment(nla),
            (LBool::Undef, _) => Ok(LBool::Undef),
        }
    }

    fn literal_ineq(
        &mut self,
        literal: u32,
        columns: &HashMap<Monomial, (usize, Rational)>,
    ) -> Result<Option<Ineq>, SmtError> {
        let atom = self
            .solver
            .get_atom(literal)
            .ok_or_else(|| SmtError::Invariant(format!("nlsat literal {literal} has no atom")))?;
        let Atom::Ineq(atom) = &*atom else {
            return Ok(None);
        };
        let Some((term, bound)) = atom_term(&mut self.solver.pm, atom, columns)? else {
            return Ok(None);
        };
        let kind = match (atom.kind, literal & 1 == 1) {
            (IneqKind::Eq, true) => KIND_NE,
            (IneqKind::Eq, false) => KIND_EQ,
            (IneqKind::Lt, true) => KIND_GE,
            (IneqKind::Lt, false) => KIND_LT,
            (IneqKind::Gt, true) => KIND_LE,
            (IneqKind::Gt, false) => KIND_GT,
        };
        Ok(Some(mk_term_ineq(term, kind, bound)))
    }

    fn add_lemma(
        nla: &mut Nla<'_, '_>,
        clause: &[u32],
        literal_constraints: &HashMap<u32, usize>,
        columns: &HashMap<Monomial, (usize, Rational)>,
    ) -> Result<LBool, SmtError> {
        let lemma = LemmaBuilder::new(nla);
        for literal in clause {
            if let Some(constraint_index) = literal_constraints.get(&(literal ^ 1)) {
                let mut explanation = Explanation::new();
                explanation.push(*constraint_index);
                lemma.add_explanation(nla, &explanation);
                continue;
            }
            match nla.nra.literal_ineq(*literal, columns) {
                Ok(Some(ineq)) if !nla.ineq_holds(&ineq) => {
                    lemma.add_ineq(nla, ineq);
                }
                result => {
                    nla.lemmas.pop();
                    return result.map(|_| LBool::Undef);
                }
            }
        }
        nla.is_check_feasible = true;
        Ok(LBool::False)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lp::constraints::ConstraintKind;
    use crate::lp::nla_core::tests::{NlaFixture, show_lemmas};
    use crate::nlsat::algebraic::AnumValue;

    fn activate_bounds(
        fixture: &mut NlaFixture<'_>,
        bounds: &[(usize, ConstraintKind, i64)],
    ) -> Vec<usize> {
        let constraints: Vec<usize> = bounds
            .iter()
            .map(|bound| {
                fixture
                    .lra
                    .mk_var_bound(bound.0, bound.1, &Rational::from(bound.2))
            })
            .collect();
        for constraint in &constraints {
            fixture.lra.activate(*constraint);
        }
        fixture.lra.find_feasible_solution();
        fixture.with_nla(|nla| nla.init_to_refine());
        constraints
    }

    fn get_core(
        is_square: bool,
        kind: ConstraintKind,
        bound: i64,
    ) -> (NlaFixture<'static>, Vec<usize>) {
        let mut fixture = NlaFixture::new();
        let x = fixture.lra.add_var(0, false);
        let y = fixture.lra.add_var(1, false);
        let m = fixture.lra.add_var(2, false);
        let factors = if is_square { [x, x] } else { [x, y] };
        fixture.with_nla(|nla| nla.add_monic(m, &factors));
        let constraints = activate_bounds(
            &mut fixture,
            &[
                (x, KIND_GE, 2),
                (x, KIND_LE, 2),
                (y, KIND_GE, 1),
                (y, KIND_LE, 1),
                (m, kind, bound),
            ],
        );
        (fixture, constraints)
    }

    #[test]
    fn refutes_x_y_le_1_at_x_2_and_y_1_with_a_lemma() {
        let (mut fixture, constraints) = get_core(false, KIND_LE, 1);
        assert_eq!(
            fixture.with_nla(NraSolver::check_assignment),
            Ok(LBool::False)
        );
        assert_eq!(fixture.core.lemmas.len(), 1);
        assert_eq!(show_lemmas(&fixture.core), ["[] {0,2,4}"]);
        assert!(
            fixture.core.lemmas[0]
                .expl
                .iter()
                .any(|index| index == constraints[4])
        );
        assert!(fixture.core.is_check_feasible);
    }

    #[test]
    fn refutes_x_x_le_1_at_x_2_with_a_lemma_factoring_x2_minus_1() {
        let (mut fixture, constraints) = get_core(true, KIND_LE, 1);
        assert_eq!(
            fixture.with_nla(NraSolver::check_assignment),
            Ok(LBool::False)
        );
        assert_eq!(fixture.core.lemmas.len(), 1);
        assert_eq!(show_lemmas(&fixture.core), ["[] {0,4}"]);
        assert!(
            fixture.core.lemmas[0]
                .expl
                .iter()
                .any(|index| index == constraints[4])
        );
    }

    #[test]
    fn refutes_x_x_eq_2_at_x_2_with_a_lemma_bounding_the_irrational_root_linearly() {
        let (mut fixture, constraints) = get_core(true, KIND_EQ, 2);
        assert_eq!(
            fixture.with_nla(NraSolver::check_assignment),
            Ok(LBool::False)
        );
        assert_eq!(fixture.core.lemmas.len(), 1);
        assert_eq!(show_lemmas(&fixture.core), ["[] {0,4}"]);
        assert!(
            fixture.core.lemmas[0]
                .expl
                .iter()
                .any(|index| index == constraints[4])
        );
    }

    fn get_square(
        kind: ConstraintKind,
        bound: i64,
    ) -> (NlaFixture<'static>, usize, usize, Vec<usize>) {
        let mut fixture = NlaFixture::new();
        let x = fixture.lra.add_var(0, false);
        let m = fixture.lra.add_var(1, false);
        fixture.with_nla(|nla| nla.add_monic(m, &[x, x]));
        let constraints = activate_bounds(&mut fixture, &[(x, KIND_GE, 1), (m, kind, bound)]);
        (fixture, x, m, constraints)
    }

    #[test]
    fn refutes_x_x_lt_1_with_a_lemma_over_the_constraints_of_nlsats_core() {
        let (mut fixture, _, _, constraints) = get_square(KIND_LT, 1);
        assert_eq!(
            fixture.with_nla(|nla| NraSolver::check(nla, None, None)),
            Ok(LBool::False)
        );
        assert_eq!(fixture.core.lemmas.len(), 1);
        assert_eq!(show_lemmas(&fixture.core), ["[] {0,1}"]);
        assert_eq!(fixture.core.nra.steps(), 32);
        assert!(fixture.core.lemmas[0].ineqs.is_empty());
        let mut expl: Vec<usize> = fixture.core.lemmas[0].expl.iter().collect();
        expl.sort_by_key(usize::to_string);
        assert_eq!(expl, constraints);
        assert!(fixture.core.is_using_nra_model);
    }

    #[test]
    fn finds_the_model_x_sqrt_2_of_x_x_eq_2_and_makes_it_nlas() {
        let (mut fixture, x, m, _) = get_square(KIND_EQ, 2);
        fixture.with_nla(|nla| {
            assert_eq!(NraSolver::check(nla, None, None), Ok(LBool::True));
            assert!(nla.is_using_nra_model);
            assert_eq!(nla.nra.steps(), 121);
            let value = NraSolver::value(nla, x).unwrap();
            let am = nla.nra.am();
            assert_eq!(am.is_rational(&value), Ok(false));
            let square = am.mul(&value, &value).unwrap();
            assert_eq!(am.compare(&square, &Anum::new(Rational::from(2))), Ok(0));
            let value = NraSolver::value(nla, m).unwrap();
            assert!(
                matches!(&*value.value(), AnumValue::Rational(value) if *value == Rational::from(2))
            );
        });
    }

    #[test]
    fn rechecks_skipped_dyadic_bounds_before_returning_a_verdict() {
        let small = Rational::of(Int::one(), Int::one() << 24);
        for (bound, expected) in [(0, LBool::True), (1, LBool::False)] {
            let mut fixture = NlaFixture::new();
            let x = fixture.lra.add_var(0, false);
            let m = fixture.lra.add_var(1, false);
            fixture.with_nla(|nla| nla.add_monic(m, &[x, x]));
            fixture.lra.constraints.is_auxiliary_mode = true;
            let fixed = fixture.lra.mk_var_bound(x, KIND_EQ, &small);
            fixture.lra.constraints.is_auxiliary_mode = false;
            fixture.lra.activate(fixed);
            let bounds = activate_bounds(&mut fixture, &[(m, KIND_GE, bound)]);
            fixture.with_nla(|nla| {
                assert!(nla.to_refine.has(m));
                assert_eq!(NraSolver::check(nla, None, None), Ok(expected));
                if expected == LBool::True {
                    let value = NraSolver::value(nla, m).unwrap();
                    assert_eq!(
                        nla.nra.am().compare(&value, &Anum::new(small.mul(&small))),
                        Ok(0)
                    );
                } else {
                    let explanation = &nla.lemmas[0].expl;
                    assert!(explanation.iter().any(|index| index == fixed));
                    assert!(explanation.iter().any(|index| index == bounds[0]));
                }
            });
        }
    }

    #[test]
    fn rejects_a_fractional_assignment_to_an_integer_column() {
        let mut fixture = NlaFixture::new();
        let x = fixture.lra.add_var(0, false);
        let m = fixture.lra.add_var(1, true);
        fixture.with_nla(|nla| nla.add_monic(m, &[x, x]));
        let half = Rational::of(Int::one(), Int::from(2));
        let fixed = fixture.lra.mk_var_bound(x, KIND_EQ, &half);
        fixture.lra.activate(fixed);
        activate_bounds(&mut fixture, &[(m, KIND_GE, 0)]);
        assert_eq!(
            fixture.with_nla(NraSolver::validate_lp_assignment),
            Ok(LBool::Undef)
        );
        assert!(!fixture.core.is_using_nra_model);
        assert_eq!(
            fixture.with_nla(|nla| NraSolver::check(nla, None, None)),
            Ok(LBool::False)
        );
    }

    #[test]
    fn explains_a_strict_bound_on_identical_monomials() {
        let mut fixture = NlaFixture::new();
        let x = fixture.lra.add_var(0, false);
        let first = fixture.lra.add_var(1, false);
        let second = fixture.lra.add_var(2, false);
        fixture.with_nla(|nla| {
            nla.add_monic(first, &[x, x]);
            nla.add_monic(second, &[x, x]);
        });
        let diff = fixture.lra.add_term(
            &[(first, Rational::one()), (second, Rational::minus_one())],
            3,
        );
        let bounds = activate_bounds(&mut fixture, &[(diff, KIND_GE, 1)]);
        assert_eq!(
            fixture.with_nla(NraSolver::check_assignment),
            Ok(LBool::False)
        );
        assert_eq!(fixture.core.lemmas.len(), 1);
        assert!(fixture.core.lemmas[0].ineqs.is_empty());
        assert_eq!(
            fixture.core.lemmas[0].expl.iter().collect::<Vec<_>>(),
            bounds
        );
    }

    #[test]
    fn distinguishes_integral_squares_from_real_roots() {
        for (bound, expected) in [(2, LBool::False), (4, LBool::True)] {
            let mut fixture = NlaFixture::new();
            let x = fixture.lra.add_var(0, true);
            let m = fixture.lra.add_var(1, true);
            fixture.with_nla(|nla| nla.add_monic(m, &[x, x]));
            activate_bounds(&mut fixture, &[(x, KIND_GE, 1), (m, KIND_EQ, bound)]);
            assert_eq!(
                fixture.with_nla(|nla| NraSolver::check(nla, None, None)),
                Ok(expected)
            );
        }
    }

    #[test]
    fn translates_factored_inequalities_with_multiplicities_and_scaled_columns() {
        let mut fixture = NlaFixture::new();
        let x = fixture.lra.add_var(0, false);
        let half_x = fixture
            .lra
            .add_term(&[(x, Rational::of(Int::one(), Int::from(2)))], 1);
        let m = fixture.lra.add_var(2, false);
        fixture.with_nla(|nla| nla.add_monic(m, &[half_x, half_x]));
        let nra = &mut fixture.core.nra;
        let definitions = nra
            .mk_definitions(&fixture.core.emons, &fixture.lra, |_| true)
            .unwrap();
        let pm = &mut nra.solver.pm;
        let x_minus_one = pm.mk_linear(&[Int::one()], &[0], &-Int::one());
        let x_plus_one = pm.mk_linear(&[Int::one()], &[0], &Int::one());
        for (factors, even, constant, linear) in [
            (vec![x_minus_one.clone()], vec![true], -1, Some(-2)),
            (vec![x_plus_one, x_minus_one], vec![false, false], 1, None),
        ] {
            let literal = nra.solver.mk_ineq_literal(IneqKind::Gt, &factors, &even);
            let atom = nra.solver.get_atom(literal).unwrap();
            let Atom::Ineq(atom) = &*atom else { panic!() };
            let (term, bound) =
                atom_term(&mut nra.solver.pm, atom, &definitions.monomial_columns())
                    .unwrap()
                    .unwrap();
            assert_eq!(bound, Rational::from(constant));
            assert_eq!(term.get(m), Some(&Rational::from(4)));
            assert_eq!(term.get(x), linear.map(Rational::from).as_ref());
        }
    }

    #[test]
    fn throws_a_named_error_once_the_search_takes_more_steps_than_its_budget() {
        let (mut fixture, _, _, _) = get_square(KIND_EQ, 2);
        assert_eq!(
            fixture.with_nla(|nla| NraSolver::check(nla, None, Some(1))),
            Err(SmtError::Canceled)
        );
    }
}
