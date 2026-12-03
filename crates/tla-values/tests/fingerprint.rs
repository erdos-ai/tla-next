//! TLC's fingerprints of the store's values and states, against those the prototype checked with
//! src/tlc/fingerprint.ts (DESIGN.md 10.3), and the engine's ways of fingerprinting a state against
//! each other.

use tla_values::fingerprint::{
    Fingerprints, Overlaid, Parent, Polynomial, TABLE_FINGERPRINT, UNFINGERPRINTABLE,
};
use tla_values::store::{Id, NAT, Store, TRUE};

fn utf16(text: &str) -> Vec<u16> {
    text.encode_utf16().collect()
}

/// A cache that multiplies carry-less where the CPU does, and one that shifts by tables.
fn caches(index: usize) -> [Fingerprints; 2] {
    let polynomial = Polynomial::get(index);
    [
        Fingerprints::new(polynomial),
        Fingerprints::with_tables(polynomial),
    ]
}

#[test]
fn match_tlc_on_a_sample_of_each_kind() {
    let mut store = Store::new();
    // The spec's strings, which TLC interned as it started.
    let texts = ["a", "b", "hello", "p", "q", "x"].map(utf16);
    store.rank_strings(texts.iter().map(Vec::as_slice));
    let int = |store: &mut Store, value: i64| store.int(value).unwrap();
    let (one, two, three) = (int(&mut store, 1), int(&mut store, 2), int(&mut store, 3));
    let set = store.set_of(&[three, one, two]).unwrap();
    let (a, b) = (store.str(&utf16("a")), store.str(&utf16("b")));
    let x = store.str(&utf16("x"));
    let record = store.function_of(&[b, a], &[x, one]).unwrap();
    let (p, q) = (store.str(&utf16("p")), store.str(&utf16("q")));
    let tuple = store.tuple_of(&[p, q]);
    let state = [
        int(&mut store, 7),
        int(&mut store, -(1 << 31)),
        store.str(&utf16("hello")),
        TRUE,
        set,
        record,
        tuple,
    ];
    let order: Vec<usize> = (0..state.len()).collect();
    let expected = -2179341659381351120i64 as u64;
    for mut fingerprints in caches(0) {
        assert_eq!(
            fingerprints.get_state(&store, &state, &order).unwrap(),
            expected
        );
        assert_eq!(
            fingerprints
                .get_states(&store, &state, state.len(), &order, None)
                .unwrap(),
            [expected]
        );
        assert_eq!(
            fingerprints
                .get_states_reference(&store, &state, state.len(), &order)
                .unwrap(),
            [expected]
        );
    }
}

#[test]
fn match_tlc_on_model_values_by_their_rank() {
    // TLC's fingerprints, from native/oracle/ValueOracle.java, with "a", "m1" and "B_y" interned
    // first, so that m1 is UniqueString token 2.
    let mut store = Store::new();
    store.reset(["a", "m1", "B_y"].map(utf16).iter().map(Vec::as_slice));
    let model = store.model(&utf16("m1"));
    let seven = store.int(7).unwrap();
    let set = store.set_of(&[seven, model]).unwrap();
    for mut fingerprints in caches(0) {
        assert_eq!(
            fingerprints.get_state(&store, &[model], &[0]).unwrap(),
            5068397444161466873
        );
        assert_eq!(
            fingerprints.get_state(&store, &[set], &[0]).unwrap(),
            -1941079772221809000i64 as u64
        );
    }
}

// Its expected xor is of exactly a million states, which take Miri hours.
#[test]
#[cfg_attr(miri, ignore)]
fn match_tlc_on_a_million_states_of_five_integers() {
    let mut store = Store::new();
    let states: Vec<Id> = (0..1_000_000i64)
        .flat_map(|state| (1..=5).map(move |variable| (state * variable) & 1023))
        .map(|value| store.int(value).unwrap())
        .collect();
    let order: Vec<usize> = (0..5).collect();
    let polynomial = Polynomial::get(0);
    let xor = |fingerprints: Vec<u64>| {
        fingerprints
            .into_iter()
            .fold(0, |sum, fingerprint| sum ^ fingerprint)
    };
    for mut fingerprints in caches(0) {
        assert_eq!(
            xor(fingerprints
                .get_states(&store, &states, 5, &order, None)
                .unwrap()),
            8882444436892305134
        );
    }
    // The states from scratch, extending FP64 byte by byte as TLC does.
    let bytes = (0..1_000_000i32)
        .map(|state| {
            (1..=5).fold(polynomial.value(), |fingerprint, variable| {
                polynomial.extend_int(
                    polynomial.extend_byte(fingerprint, 1),
                    state.wrapping_mul(variable) & 1023,
                )
            })
        })
        .collect();
    assert_eq!(xor(bytes), 8882444436892305134);
}

// TLC's polynomials, its fingerprint of a sample state and the xor of its fingerprints of the
// million states of five integers above, with `FP64.Init(index)`, from the jar built at d8fb231.
#[test]
#[cfg_attr(miri, ignore)]
fn match_tlc_with_the_polynomial_fp_picks() {
    let mut store = Store::new();
    let int = |store: &mut Store, value: i64| store.int(value).unwrap();
    let (one, two, three) = (int(&mut store, 1), int(&mut store, 2), int(&mut store, 3));
    let (p, q) = (store.str(&utf16("p")), store.str(&utf16("q")));
    let sample = [
        int(&mut store, 7),
        int(&mut store, -(1 << 31)),
        store.str(&utf16("hello")),
        TRUE,
        store.set_of(&[three, one, two]).unwrap(),
        store.tuple_of(&[p, q]),
    ];
    let sample_order: Vec<usize> = (0..sample.len()).collect();
    let states: Vec<Id> = (0..1_000_000i64)
        .flat_map(|state| (1..=5).map(move |variable| (state * variable) & 1023))
        .map(|value| store.int(value).unwrap())
        .collect();
    let order: Vec<usize> = (0..5).collect();
    for (index, value, state, xor) in [
        (
            0,
            -7992595565342442794i64,
            7997129281042526233i64,
            8882444436892305134i64,
        ),
        (
            1,
            -2699332217222594175,
            447837717691624263,
            -2575118853582858345,
        ),
        (
            10,
            -4882326079550032221,
            2336550034007579969,
            4174933107436095217,
        ),
        (
            130,
            -7929249073132661339,
            6467790060251973786,
            -6048093437904763996,
        ),
    ] {
        assert_eq!(Polynomial::get(index).value() as i64, value);
        for mut fingerprints in caches(index) {
            assert_eq!(
                fingerprints
                    .get_state(&store, &sample, &sample_order)
                    .unwrap() as i64,
                state
            );
            let fingerprints = fingerprints
                .get_states(&store, &states, 5, &order, None)
                .unwrap();
            assert_eq!(
                fingerprints
                    .into_iter()
                    .fold(0, |sum, fingerprint| sum ^ fingerprint) as i64,
                xor
            );
        }
    }
}

// A deterministic generator, so that a failure names its seed.
struct Random(u64);

impl Random {
    fn next(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }
}

#[test]
fn are_the_same_from_a_parent_from_the_state_before_and_from_scratch() {
    let mut store = Store::new();
    store.reset([&utf16("m1")[..]]);
    let int = |store: &mut Store, value: i64| store.int(value).unwrap();
    // Values of a few lengths, several sharing one, so that most changes keep the lengths.
    let (one, two, big) = (
        int(&mut store, 1),
        int(&mut store, 2),
        int(&mut store, 1 << 20),
    );
    let long: Vec<Id> = (0..5000).map(|value| int(&mut store, value)).collect();
    let values = [
        one,
        two,
        big,
        TRUE,
        store.str(&utf16("a")),
        store.str(&utf16("bb")),
        store.str(&utf16("long string ".repeat(30).as_str())),
        store.model(&utf16("m1")),
        store.model(&utf16("m2")),
        store.set_of(&[one]).unwrap(),
        store.set_of(&[two]).unwrap(),
        store.set_of(&[one, two]).unwrap(),
        store.tuple_of(&[one, two]),
        // A tuple longer than the integers the store interns first, whose keys aren't interned.
        store.tuple_of(&long),
    ];
    let mut random = Random(42);
    let width = 6;
    let mut states: Vec<Id> = Vec::new();
    let mut parents = Vec::new();
    for state in 0..if cfg!(miri) { 100 } else { 3000 } {
        let parent = if state < 3 {
            -1
        } else {
            random.next(state as u64 + 1) as i32 - 1
        };
        let mut row: Vec<Id> = if parent >= 0 {
            states[parent as usize * width..][..width].to_vec()
        } else {
            (0..width)
                .map(|_| values[random.next(values.len() as u64) as usize])
                .collect()
        };
        for _ in 0..random.next(3) {
            row[random.next(width as u64) as usize] =
                values[random.next(values.len() as u64) as usize];
        }
        states.extend(row);
        parents.push(parent);
    }
    let order = [3, 0, 5, 4, 1, 2];
    let scratch = check_the_ways_alike(&store, &states, &parents, width, &order, Fingerprints::new);
    assert_eq!(
        check_the_ways_alike(
            &store,
            &states,
            &parents,
            width,
            &order,
            Fingerprints::with_tables
        ),
        scratch
    );
    // A tuple's keys are fingerprinted, not interned.
    let count = store.value_count();
    let mut fresh = Fingerprints::new(Polynomial::get(0));
    fresh.get_value(&store, values[13]).unwrap();
    assert_eq!(store.value_count(), count);
}

/// The fingerprints of the states from scratch, once they are the same from a parent, from the
/// state before, extended over every value, and as the search fingerprints a successor from the
/// parent being expanded, whether or not the values that changed keep their lengths, on caches
/// `cache` makes that start out knowing no value.
fn check_the_ways_alike(
    store: &Store,
    states: &[Id],
    parents: &[i32],
    width: usize,
    order: &[usize],
    cache: fn(&'static Polynomial) -> Fingerprints,
) -> Vec<u64> {
    let mut fingerprints = cache(Polynomial::get(0));
    let scratch: Vec<u64> = states
        .chunks_exact(width)
        .map(|row| fingerprints.get_state(store, row, order).unwrap())
        .collect();
    assert_eq!(
        fingerprints
            .get_states(store, states, width, order, Some(parents))
            .unwrap(),
        scratch
    );
    assert_eq!(
        fingerprints
            .get_states(store, states, width, order, None)
            .unwrap(),
        scratch
    );
    assert_eq!(
        cache(Polynomial::get(0))
            .get_states_reference(store, states, width, order)
            .unwrap(),
        scratch
    );
    let mut from_parents = cache(Polynomial::get(0));
    let mut parent = Parent::default();
    for (state, row) in states.chunks_exact(width).enumerate() {
        let Ok(index) = usize::try_from(parents[state]) else {
            continue;
        };
        let parent_row = &states[index * width..][..width];
        from_parents
            .set_parent(store, parent_row, order, scratch[index], &mut parent)
            .unwrap();
        assert_eq!(
            from_parents
                .get_child(store, &mut parent, parent_row, row, order)
                .unwrap(),
            scratch[state]
        );
    }
    scratch
}

#[test]
fn forget_the_values_of_a_store_that_was_reset() {
    let mut store = Store::new();
    let mut fingerprints = Fingerprints::new(Polynomial::get(0));
    let first = store.str(&utf16("first"));
    let before = fingerprints.get_value(&store, first).unwrap();
    store.reset(std::iter::empty::<&[u16]>());
    let second = store.str(&utf16("second"));
    assert_eq!(first, second);
    assert_ne!(fingerprints.get_value(&store, second).unwrap(), before);
    assert_eq!(
        fingerprints.get_value(&store, second).unwrap(),
        Fingerprints::new(Polynomial::get(0))
            .get_value(&store, second)
            .unwrap()
    );
}

// Parents whose tails take more lengths than the tables made for tails, so later successors are
// fingerprinted from the parent's prefix, still as from scratch.
#[test]
fn are_the_same_from_a_parent_past_the_tables_for_tails() {
    let mut store = Store::new();
    let (one, two) = (store.int(1).unwrap(), store.int(2).unwrap());
    let order = [0, 1];
    let mut fingerprints = Fingerprints::new(Polynomial::get(0));
    let mut parent = Parent::default();
    for length in 1..if cfg!(miri) { 20 } else { 700 } {
        let text = store.str(&utf16(&"x".repeat(length)));
        let (parent_row, row) = ([one, text], [two, text]);
        let expected = Fingerprints::new(Polynomial::get(0))
            .get_state(&store, &parent_row, &order)
            .unwrap();
        fingerprints
            .set_parent(&store, &parent_row, &order, expected, &mut parent)
            .unwrap();
        assert_eq!(
            fingerprints
                .get_child(&store, &mut parent, &parent_row, &row, &order)
                .unwrap(),
            Fingerprints::new(Polynomial::get(0))
                .get_state(&store, &row, &order)
                .unwrap()
        );
    }
}

#[test]
fn absorb_what_an_overlay_computed_by_the_ids_its_values_were_imported_as() {
    let mut store = Store::new();
    store.reset(std::iter::empty::<&[u16]>());
    let one = store.int(1).unwrap();
    let unseen = store.set_of(&[one]).unwrap();
    // The search fingerprints some of the store's values, and lends them to a thread's cache.
    let mut search = Fingerprints::new(Polynomial::get(0));
    search.get_value(&store, one).unwrap();
    let base = std::sync::Arc::new(store);
    let bound = base.value_count() as Id;
    let shared = search.share();
    let mut overlay = Store::overlay(base.clone());
    let mut worker: Fingerprints<Overlaid> = Fingerprints::with_entries(Polynomial::get(0));
    worker.attach(&shared, bound);
    // The thread makes values the store doesn't hold, and fingerprints them and a value of the
    // store the search hadn't.
    let made: Vec<Id> = (2..6)
        .map(|value| {
            let element = overlay.int(value).unwrap();
            overlay.set_of(&[one, element]).unwrap()
        })
        .collect();
    let computed: Vec<(u64, u64)> = made
        .iter()
        .map(|&id| worker.get_value(&overlay, id).unwrap())
        .collect();
    let unseen_value = worker.get_value(&overlay, unseen).unwrap();
    overlay.detach();
    worker.detach();
    search.take_back(shared);
    // The store imports two of them, in another order, and the search takes what the thread
    // computed, which is what fingerprinting the values afresh gives.
    let mut store = std::sync::Arc::into_inner(base).unwrap();
    let mut imported = Vec::new();
    let ids = [made[2], made[0]].map(|id| store.import(&overlay, id, &mut imported));
    search.absorb(&worker, &imported);
    let fresh = |id: Id| {
        Fingerprints::new(Polynomial::get(0))
            .get_value(&store, id)
            .unwrap()
    };
    assert_eq!(search.get_value(&store, ids[0]).unwrap(), computed[2]);
    assert_eq!(search.get_value(&store, ids[1]).unwrap(), computed[0]);
    assert_eq!(search.get_value(&store, unseen).unwrap(), unseen_value);
    for id in ids.into_iter().chain([one, unseen]) {
        assert_eq!(search.get_value(&store, id).unwrap(), fresh(id));
    }
}

#[test]
fn refuse_a_value_holding_one_tlc_cannot_fingerprint() {
    // TLC fails to fingerprint Nat, Int and STRING, and a function it keeps lazy, at any depth.
    let mut store = Store::new();
    let nat = store.infinite_set(NAT);
    let lazy = store.lazy_function(0);
    let one = store.int(1).unwrap();
    let set = store.set_of(&[nat]).unwrap();
    let tuple = store.tuple_of(&[one, lazy]);
    let outer = store.set_of(&[tuple]).unwrap();
    let mut fingerprints = Fingerprints::new(Polynomial::get(0));
    for value in [nat, lazy, set, tuple, outer] {
        assert_eq!(
            fingerprints.get_state(&store, &[one, value], &[0, 1]),
            Err(UNFINGERPRINTABLE)
        );
    }
    assert!(fingerprints.get_state(&store, &[one], &[0]).is_ok());
}

#[test]
#[cfg_attr(miri, ignore)]
fn shift_alike_carry_less_by_tables_and_byte_by_byte() {
    let polynomial = Polynomial::get(0);
    let [mut carryless, mut tables] = caches(0);
    let by_bytes = |fingerprint: u64, length: u64| {
        (0..length).fold(fingerprint, |fingerprint, _| {
            polynomial.extend_byte(fingerprint, 0)
        })
    };
    let mut random = Random(7);
    let edges = [0, 1, 7, 8, 9, 63, 64, 65, 1023, 1024, 100_000];
    for &length in &edges {
        for fingerprint in [0, 1, u64::MAX, polynomial.value(), random.next(u64::MAX)] {
            let expected = by_bytes(fingerprint, length);
            assert_eq!(carryless.shift(fingerprint, length), expected, "{length}");
            assert_eq!(tables.shift(fingerprint, length), expected, "{length}");
        }
    }
    for pair in 0..200_000 {
        let fingerprint = random.next(u64::MAX) ^ random.next(u64::MAX) << 32;
        let length = match pair % 4 {
            0 => random.next(300),
            1 => random.next(1 << 16),
            2 => random.next(1 << 40),
            _ => random.next(u64::MAX),
        };
        let expected = tables.shift(fingerprint, length);
        assert_eq!(carryless.shift(fingerprint, length), expected, "{length}");
        if length < 300 {
            assert_eq!(by_bytes(fingerprint, length), expected, "{length}");
        }
    }
}

/// Nested sets, records, sequences, functions, strings, integers and model values, with the
/// ids of every value in them.
fn get_nested_values(store: &mut Store, random: &mut Random, count: usize) -> Vec<Id> {
    store.reset(["m1", "m2", "m3"].map(utf16).iter().map(Vec::as_slice));
    let mut values: Vec<Id> = vec![TRUE, store.str(&utf16("")), store.model(&utf16("m2"))];
    values.extend([0, 1, -1, 1 << 20, i64::from(i32::MIN)].map(|value| store.int(value).unwrap()));
    for length in [1, 2, 7, 64, 300] {
        values.push(store.str(&utf16(&"s".repeat(length))));
    }
    let (a, b) = (store.str(&utf16("a")), store.str(&utf16("b")));
    while values.len() < count {
        let pick = |random: &mut Random| values[random.next(values.len() as u64) as usize];
        let parts: Vec<Id> = (0..random.next(6)).map(|_| pick(random)).collect();
        // A set TLC can't order its elements of is skipped.
        let value = match random.next(4) {
            0 => store.set_of(&parts),
            1 => Ok(store.tuple_of(&parts)),
            2 => store.function_of(&[a, b], &[pick(random), pick(random)]),
            _ => {
                let range: Vec<Id> = parts.iter().map(|_| pick(random)).collect();
                let keys: Vec<Id> = (1..=parts.len() as i64)
                    .map(|key| store.int(key * 3).unwrap())
                    .collect();
                store.function_of(&keys, &range)
            }
        };
        values.extend(value);
    }
    values
}

#[test]
fn fingerprint_nested_values_alike_both_ways() {
    let mut store = Store::new();
    let mut random = Random(11);
    let values = get_nested_values(&mut store, &mut random, if cfg!(miri) { 40 } else { 2000 });
    let [mut carryless, mut tables] = caches(0);
    for &value in &values {
        assert_eq!(
            carryless.get_value(&store, value).unwrap(),
            tables.get_value(&store, value).unwrap()
        );
        let pair = [value, values[random.next(values.len() as u64) as usize]];
        assert_eq!(
            carryless.get_state(&store, &pair, &[1, 0]).unwrap(),
            tables.get_state(&store, &pair, &[1, 0]).unwrap()
        );
        assert_eq!(
            carryless
                .get_states_reference(&store, &pair, 2, &[1, 0])
                .unwrap(),
            tables
                .get_states_reference(&store, &pair, 2, &[1, 0])
                .unwrap()
        );
    }
}

// Successors that change any number of values, of any lengths, nested ones among them, in an
// order that isn't the state's.
#[test]
fn are_the_same_from_a_parent_whatever_changes() {
    let mut store = Store::new();
    let mut random = Random(5);
    let values = get_nested_values(&mut store, &mut random, if cfg!(miri) { 30 } else { 300 });
    let width = 9;
    let mut states: Vec<Id> = Vec::new();
    let mut parents = Vec::new();
    for state in 0..if cfg!(miri) { 60 } else { 5000 } {
        let parent = random.next(state as u64 + 1) as i32 - 1;
        let mut row: Vec<Id> = match usize::try_from(parent) {
            Ok(parent) => states[parent * width..][..width].to_vec(),
            Err(_) => (0..width)
                .map(|_| values[random.next(values.len() as u64) as usize])
                .collect(),
        };
        for _ in 0..random.next(width as u64 + 1) {
            row[random.next(width as u64) as usize] =
                values[random.next(values.len() as u64) as usize];
        }
        states.extend(row);
        parents.push(parent);
    }
    let order = [4, 8, 0, 2, 7, 1, 6, 3, 5];
    assert_eq!(
        check_the_ways_alike(&store, &states, &parents, width, &order, Fingerprints::new),
        check_the_ways_alike(
            &store,
            &states,
            &parents,
            width,
            &order,
            Fingerprints::with_tables
        )
    );
}

// A successor whose changed values both fail is refused for the first in the state, whatever the
// order its values are read in.
#[test]
fn refuse_a_successor_for_its_first_value_that_fails() {
    let mut store = Store::new();
    let one = store.int(1).unwrap();
    let table = store.table(&utf16("t"));
    let lazy = store.lazy_function(0);
    let (parent_row, row) = ([one, one, one], [table, one, lazy]);
    for (order, mut fingerprints) in [[0, 1, 2], [2, 1, 0]]
        .into_iter()
        .flat_map(|order| caches(0).map(|fingerprints| (order, fingerprints)))
    {
        let fingerprint = fingerprints.get_state(&store, &parent_row, &order).unwrap();
        let mut parent = Parent::default();
        fingerprints
            .set_parent(&store, &parent_row, &order, fingerprint, &mut parent)
            .unwrap();
        assert_eq!(
            fingerprints.get_child(&store, &mut parent, &parent_row, &row, &order),
            Err(TABLE_FINGERPRINT)
        );
    }
}

#[test]
fn fingerprints_shared_values_longer_than_48_bits_and_returns_byte_length() {
    let mut store = Store::new();
    let one = store.int(1).unwrap();
    let mut deep = one;
    for _ in 0..44 {
        deep = store.tuple_of(&[deep, deep]);
    }
    let [mut carryless, mut tables] = caches(0);
    assert_eq!(carryless.get_value(&store, one).unwrap().1, 5);
    let (cl_fp, cl_len) = carryless.get_value(&store, deep).unwrap();
    let (tb_fp, tb_len) = tables.get_value(&store, deep).unwrap();
    assert!(cl_len >= 1u64 << 48);
    assert_eq!((cl_fp, cl_len), (tb_fp, tb_len));
    assert_eq!(
        carryless.get_state(&store, &[deep], &[0]).unwrap(),
        15_058_314_333_585_948_707
    );
    assert_eq!(
        tables.get_state(&store, &[deep], &[0]).unwrap(),
        15_058_314_333_585_948_707
    );

    let base = std::sync::Arc::new(store);
    let bound = base.value_count() as Id;
    let shared = carryless.share();
    let mut overlay = Store::overlay(base.clone());
    let mut worker = Fingerprints::<Overlaid>::with_entries(Polynomial::get(0));
    worker.attach(&shared, bound);
    let pair = overlay.tuple_of(&[deep, one]);
    let expected = worker.get_value(&overlay, pair).unwrap();
    overlay.detach();
    worker.detach();
    carryless.take_back(shared);
    let mut store = std::sync::Arc::into_inner(base).unwrap();
    let mut imported = Vec::new();
    let imported_pair = store.import(&overlay, pair, &mut imported);
    carryless.absorb(&worker, &imported);
    assert_eq!(
        carryless.get_value(&store, imported_pair).unwrap(),
        expected
    );
}

#[test]
fn get_child_handles_u64_suffix_overflow_without_wrapping() {
    let mut store = Store::new();
    let one = store.int(1).unwrap();
    let two = store.int(2).unwrap();
    let mut big = one;
    for _ in 0..43 {
        big = store.tuple_of(&[big, big]);
    }
    let big2 = store.tuple_of(&[big, big]);
    let width = 123_363usize;
    let parent_row = vec![big; width];
    let mut child_row = parent_row.clone();
    child_row[0] = two;
    child_row[1] = big2;
    let order: Vec<usize> = (0..width).collect();
    for mut fingerprints in caches(0) {
        let parent_fp = fingerprints.get_state(&store, &parent_row, &order).unwrap();
        let expected = fingerprints.get_state(&store, &child_row, &order).unwrap();
        let mut parent = Parent::default();
        fingerprints
            .set_parent(&store, &parent_row, &order, parent_fp, &mut parent)
            .unwrap();
        let got = fingerprints
            .get_child(&store, &mut parent, &parent_row, &child_row, &order)
            .unwrap();
        assert_eq!(got, expected);
    }
}

#[test]
fn reusing_parent_across_different_caches_does_not_panic() {
    let mut store = Store::new();
    let one = store.int(1).unwrap();
    let two = store.int(2).unwrap();
    let parent_row = [one, one];
    let child_row = [two, one];
    let order = [0, 1];
    let [mut carryless, mut tables] = caches(0);
    let parent_fp = carryless.get_state(&store, &parent_row, &order).unwrap();
    let expected = tables.get_state(&store, &child_row, &order).unwrap();
    let mut parent = Parent::default();
    carryless
        .set_parent(&store, &parent_row, &order, parent_fp, &mut parent)
        .unwrap();
    tables
        .set_parent(&store, &parent_row, &order, parent_fp, &mut parent)
        .unwrap();
    assert_eq!(
        tables
            .get_child(&store, &mut parent, &parent_row, &child_row, &order)
            .unwrap(),
        expected
    );

    let mut fresh_tables: Fingerprints = Fingerprints::with_tables(Polynomial::get(0));
    assert_eq!(
        fresh_tables
            .get_child(&store, &mut parent, &parent_row, &child_row, &order)
            .unwrap(),
        expected
    );
}

#[test]
fn overlay_forget_from_zero_keeps_long_base_misses_consistent() {
    let mut store = Store::new();
    let one = store.int(1).unwrap();
    let mut deep = one;
    for _ in 0..44 {
        deep = store.tuple_of(&[deep, deep]);
    }
    let mut search = Fingerprints::new(Polynomial::get(0));
    let base = std::sync::Arc::new(store);
    let bound = base.value_count() as Id;
    let shared = search.share();
    let overlay = Store::overlay(base);
    let mut worker = Fingerprints::<Overlaid>::with_entries(Polynomial::get(0));
    worker.attach(&shared, bound);
    let first = worker.get_value(&overlay, deep).unwrap();
    worker.forget_from(0);
    let second = worker.get_value(&overlay, deep).unwrap();
    assert_eq!(first, second);
    worker.detach();
    search.take_back(shared);
}
