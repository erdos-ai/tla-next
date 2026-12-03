//! Fingerprinting states from scratch and successors from their parent, in ns per state, as
//! `cargo bench -p tla-values --bench fingerprint` runs them: on the cache the CPU picks, and on
//! one that shifts by tables.

use std::hint::black_box;
use std::time::Instant;

use tla_values::fingerprint::{Fingerprints, Parent, Polynomial};
use tla_values::store::{Id, Store};

struct Random(u64);

impl Random {
    fn next(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }
}

const WIDTH: usize = 12;

/// Parents and their successors, each changing a few values, from `pool`.
fn get_states(random: &mut Random, pool: &[Id], parents: usize) -> (Vec<Id>, Vec<Vec<Id>>) {
    let pick = |random: &mut Random| pool[random.next(pool.len() as u64) as usize];
    let states: Vec<Id> = (0..parents * WIDTH).map(|_| pick(random)).collect();
    let children = states
        .as_chunks::<WIDTH>()
        .0
        .iter()
        .flat_map(|parent| {
            let parent = parent.to_vec();
            (0..8)
                .map(|_| {
                    let mut child = parent.clone();
                    for _ in 0..1 + random.next(3) {
                        child[random.next(WIDTH as u64) as usize] = pick(random);
                    }
                    child
                })
                .collect::<Vec<_>>()
        })
        .collect();
    (states, children)
}

fn run(
    name: &str,
    mut fingerprints: Fingerprints,
    store: &Store,
    states: &[Id],
    children: &[Vec<Id>],
) {
    let order: Vec<usize> = (0..WIDTH).rev().collect();
    let count = children.len() as f64;
    let mut parent = Parent::default();
    for round in 0..3 {
        let started = Instant::now();
        let mut sum = 0u64;
        for child in children {
            sum ^= fingerprints.get_state(store, child, &order).unwrap();
        }
        let scratch = started.elapsed().as_secs_f64() * 1e9 / count;
        let started = Instant::now();
        for (row, family) in states
            .as_chunks::<WIDTH>()
            .0
            .iter()
            .zip(children.as_chunks::<8>().0)
        {
            let fingerprint = fingerprints.get_state(store, row, &order).unwrap();
            fingerprints
                .set_parent(store, row, &order, fingerprint, &mut parent)
                .unwrap();
            for child in family {
                sum ^= fingerprints
                    .get_child(store, &mut parent, row, child, &order)
                    .unwrap();
            }
        }
        let from_parent = started.elapsed().as_secs_f64() * 1e9 / count;
        if round > 0 {
            println!(
                "{name}: {scratch:.1} ns per state from scratch, {from_parent:.1} ns per successor \
                 from its parent, mismatches {}",
                black_box(sum)
            );
        }
    }
}

fn main() {
    let mut store = Store::new();
    let mut random = Random(1);
    let ints: Vec<Id> = (0..64).map(|value| store.int(value).unwrap()).collect();
    let mut pool = ints.clone();
    for length in 1..40 {
        pool.push(store.str(&"s".repeat(length).encode_utf16().collect::<Vec<_>>()));
    }
    for _ in 0..400 {
        let parts: Vec<Id> = (0..random.next(24))
            .map(|_| ints[random.next(64) as usize])
            .collect();
        pool.push(store.tuple_of(&parts));
        pool.push(store.set_of(&parts).unwrap());
    }
    let (states, children) = get_states(&mut random, &pool, 100_000);
    let (same_states, same_children) = get_states(&mut random, &ints, 100_000);
    let polynomial = Polynomial::get(0);
    for (kind, states, children) in [
        ("lengths change", &states, &children),
        ("lengths kept", &same_states, &same_children),
    ] {
        run(
            &format!("{kind}, default"),
            Fingerprints::new(polynomial),
            &store,
            states,
            children,
        );
        run(
            &format!("{kind}, tables"),
            Fingerprints::with_tables(polynomial),
            &store,
            states,
            children,
        );
    }
}
