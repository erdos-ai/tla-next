use std::sync::Arc;

use tla_values::store::{
    KIND_ANY, KIND_INFINITE_SET, KIND_LAZY_FUNCTION, KIND_SET, KIND_TUPLE, Outcome,
};
use tla_values::{Bail, Id};

use super::lazy::Lazy;
use super::nodes::{Binds, assign_converted};
use crate::machine::{Eval, Machine};

pub(crate) struct LambdaDefinition {
    pub(crate) levels: Vec<(Vec<u32>, Binds)>,
    pub(crate) body: Eval,
    pub(super) printed: Option<super::nodes::Construct>,
    pub(crate) captured: Vec<u32>,
    pub(crate) vars: Vec<u32>,
    pub(crate) primes: Vec<u32>,
    pub(crate) has_effect: bool,
}

/// `FcnLambdaValue.apply` of a key outside the domain words the whole function
/// (`Values.ppr(this.toString())`), which evaluates the body at every element of the domain, with
/// its effects, before it fails.
const OUTSIDE_WITH_EFFECTS: Bail = Bail(
    "unsupported: a function TLC keeps lazy whose body has effects, applied outside its domain",
);

pub(crate) struct Lambda {
    definition: Arc<LambdaDefinition>,
    domains: Arc<Vec<Lazy>>,
    captured: Arc<Vec<Id>>,
    state: Arc<Vec<Id>>,
    excepts: Vec<(Id, Id)>,
}

const OTHER_STATE: Bail = Bail("unsupported: a function TLC keeps lazy applied in another state");
pub(crate) const DOMAIN: Bail = Bail("unsupported: DOMAIN of a function TLC keeps lazy");

/// Whether a set TLC evaluated is one it can't enumerate (it isn't `Reducible`), which keeps a
/// function over it lazy.
pub(crate) fn is_lazy_domain(domain: &Lazy) -> bool {
    domain.is_infinite()
}

pub(crate) fn build(
    machine: &mut Machine<'_>,
    definition: &Arc<LambdaDefinition>,
    domains: Vec<Lazy>,
) -> Outcome<Id> {
    let captured = definition
        .captured
        .iter()
        .map(|&slot| machine.locals[slot as usize])
        .collect();
    let state = definition
        .vars
        .iter()
        .map(|&variable| machine.cur[variable as usize])
        .chain(
            definition
                .primes
                .iter()
                .map(|&variable| machine.next[variable as usize]),
        )
        .collect();
    let function = Lambda {
        definition: Arc::clone(definition),
        domains: Arc::new(domains),
        captured: Arc::new(captured),
        state: Arc::new(state),
        excepts: Vec::new(),
    };
    Ok(add(machine, function))
}

fn add(machine: &mut Machine<'_>, function: Lambda) -> Id {
    let index = machine.lazy_functions.len() as u32;
    // TLC fails to compare one over a value that isn't a set, as `[e \in <<2>> |-> e]`, as it
    // builds it to compare it (`FcnLambdaValue.toFcnRcd`): the store marks it so.
    let is_over_non_set = function.domains.iter().any(|domain| {
        matches!(domain, Lazy::Set(value)
            if !matches!(machine.store.kind_of(*value), KIND_SET | KIND_INFINITE_SET | KIND_ANY))
    });
    machine.lazy_functions.push(function);
    if is_over_non_set {
        machine.store.lazy_function_over_non_set(index)
    } else {
        machine.store.lazy_function(index)
    }
}

#[inline(always)]
pub(crate) fn apply(machine: &mut Machine<'_>, function: Id, key: Id) -> Outcome<Id> {
    if machine.store.kind_of(function) == KIND_LAZY_FUNCTION {
        return apply_lazy(machine, function, key);
    }
    machine.store.apply(function, key)
}

pub(crate) fn except(machine: &mut Machine<'_>, function: Id, key: Id, value: Id) -> Outcome<Id> {
    if machine.store.kind_of(function) != KIND_LAZY_FUNCTION {
        return machine.store.except(function, key, value);
    }
    let lazy = &machine.lazy_functions[machine.store.lazy_index_of(function) as usize];
    let mut excepts = lazy.excepts.clone();
    excepts.push((key, value));
    let function = Lambda {
        definition: Arc::clone(&lazy.definition),
        domains: Arc::clone(&lazy.domains),
        captured: Arc::clone(&lazy.captured),
        state: Arc::clone(&lazy.state),
        excepts,
    };
    Ok(add(machine, function))
}

/// The domain captured when TLC built the function, without evaluating its body.
pub(crate) fn domain_value(machine: &mut Machine<'_>, function: Id) -> Outcome<Id> {
    let index = machine.store.lazy_index_of(function) as usize;
    let domains = Arc::clone(&machine.lazy_functions[index].domains);
    match domains.as_slice() {
        [domain] => domain.value(machine),
        domains => Lazy::Product(domains.to_vec()).value(machine),
    }
}

/// Whether a value is in DOMAIN f of a function TLC keeps lazy: its bound's set, or the tuples
/// of its bounds' sets (`FcnLambdaValue.getDomain`).
pub(crate) fn is_in_domain(machine: &mut Machine<'_>, function: Id, element: Id) -> Outcome<bool> {
    let index = machine.store.lazy_index_of(function) as usize;
    in_built_context(machine, index, |machine, _, domains| {
        if let [domain] = domains {
            return domain.contains(machine, element);
        }
        // TLC fails asking a set of tuples for a value that isn't a tuple.
        if machine.store.kind_of(element) != KIND_TUPLE {
            return Err(DOMAIN);
        }
        if machine.store.size_of(element) as usize != domains.len() {
            return Ok(false);
        }
        for (position, domain) in domains.iter().enumerate() {
            let component = machine.store.get_range_value(element, position as u32);
            if !domain.contains(machine, component)? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

pub(crate) fn is_lazy(machine: &Machine<'_>, value: Id) -> bool {
    machine.store.kind_of(value) == KIND_LAZY_FUNCTION
}

// `FcnLambdaValue.apply`: an EXCEPT's value where one names the key, the latest first, and
// otherwise the body's, with the key bound, where the key is in the domain.
#[inline(never)]
fn apply_lazy(machine: &mut Machine<'_>, function: Id, key: Id) -> Outcome<Id> {
    let index = machine.store.lazy_index_of(function) as usize;
    for at in (0..machine.lazy_functions[index].excepts.len()).rev() {
        let (except_key, value) = machine.lazy_functions[index].excepts[at];
        if machine.store.equals(except_key, key)? {
            return Ok(value);
        }
    }
    let is_unmodified = machine.lazy_functions[index].excepts.is_empty();
    in_built_context(machine, index, |machine, definition, domains| {
        // One bound takes the key; several take a tuple of an element for each, and TLC ignores
        // the elements past them.
        let elements: Vec<Id> = match &definition.levels[..] {
            [_] => vec![key],
            levels => {
                let store = &machine.store;
                if store.kind_of(key) != KIND_TUPLE || (store.size_of(key) as usize) < levels.len()
                {
                    return Err(if definition.has_effect {
                        OUTSIDE_WITH_EFFECTS
                    } else {
                        Bail("applied a function outside its domain")
                    });
                }
                (0..levels.len() as u32)
                    .map(|position| store.get_range_value(key, position))
                    .collect()
            }
        };
        for (domain, &element) in domains.iter().zip(&elements) {
            if !domain.contains(machine, element)? {
                if definition.has_effect {
                    let (Some(construct), [Lazy::Set(keys)]) = (&definition.printed, domains)
                    else {
                        return Err(OUTSIDE_WITH_EFFECTS);
                    };
                    if !is_unmodified
                        || tla_values::written::is_terse()
                        || machine.store.kind_of(*keys) != KIND_SET
                    {
                        return Err(OUTSIDE_WITH_EFFECTS);
                    }
                    let (_, random, writes) = machine.effects();
                    construct(machine, &[*keys]).map_err(|_| OUTSIDE_WITH_EFFECTS)?;
                    let (_, after_random, after_writes) = machine.effects();
                    if random != after_random || writes != after_writes {
                        return Err(OUTSIDE_WITH_EFFECTS);
                    }
                }
                return Err(Bail("applied a function outside its domain"));
            }
        }
        for ((slots, binds), &element) in definition.levels.iter().zip(&elements) {
            assign_converted(machine, slots, *binds, element).map_err(|bail| {
                if definition.has_effect {
                    OUTSIDE_WITH_EFFECTS
                } else {
                    bail
                }
            })?;
        }
        (definition.body)(machine)
    })
}

fn in_built_context<T>(
    machine: &mut Machine<'_>,
    index: usize,
    run: impl FnOnce(&mut Machine<'_>, &LambdaDefinition, &[Lazy]) -> Outcome<T>,
) -> Outcome<T> {
    let lazy = &machine.lazy_functions[index];
    let (definition, domains, captured, state) = (
        Arc::clone(&lazy.definition),
        Arc::clone(&lazy.domains),
        Arc::clone(&lazy.captured),
        Arc::clone(&lazy.state),
    );
    let is_same_state = definition
        .vars
        .iter()
        .map(|&variable| machine.cur[variable as usize])
        .chain(
            definition
                .primes
                .iter()
                .map(|&variable| machine.next[variable as usize]),
        )
        .eq(state.iter().copied());
    if !is_same_state {
        return Err(OTHER_STATE);
    }
    let slots: Vec<u32> = definition
        .captured
        .iter()
        .copied()
        .chain(
            definition
                .levels
                .iter()
                .flat_map(|(slots, _)| slots.iter().copied()),
        )
        .collect();
    let saved: Vec<Id> = slots
        .iter()
        .map(|&slot| machine.locals[slot as usize])
        .collect();
    for (&slot, &value) in definition.captured.iter().zip(captured.iter()) {
        machine.locals[slot as usize] = value;
    }
    let result = run(machine, &definition, &domains);
    for (&slot, &value) in slots.iter().zip(&saved) {
        machine.locals[slot as usize] = value;
    }
    result
}
