use tla_values::store::{FALSE, KIND_STRING, Outcome, TRUE, is_tested_set_kind};
use tla_values::{Bail, Id};

use super::nodes::field_of;
use super::{Compiled, Shape, bool_id, eval};
use crate::machine::{Eval, Machine};

pub(crate) type Test = Box<dyn Fn(&mut Machine<'_>) -> Outcome<bool> + Send + Sync>;

fn test(run: impl Fn(&mut Machine<'_>) -> Outcome<bool> + Send + Sync + 'static) -> Test {
    Box::new(run)
}

#[derive(Clone)]
pub(crate) enum Leaf {
    Slot(u32),
    IntSlot(u32),
    Constant(Id),
    Current(u32),
    ApplyVar {
        variable: u32,
        slot: u32,
        is_int: bool,
    },
    ApplyVar2 {
        variable: u32,
        slot: u32,
        second: u32,
    },
    Field {
        slot: u32,
        key: Id,
        hint: u32,
    },
    Eval(Eval),
}

#[derive(Clone)]
pub(crate) enum Predicate {
    Equal {
        left: Leaf,
        right: Leaf,
        is_equal: bool,
    },
    Member {
        element: Leaf,
        set: Leaf,
        is_in: bool,
    },
    Not(Box<Predicate>),
    And(Vec<Predicate>),
    Or(Vec<Predicate>),
    Implies(Box<Predicate>, Box<Predicate>),
    Eval {
        eval: Eval,
        is_checked: bool,
    },
}

#[inline(always)]
pub(crate) fn apply_var2(
    machine: &mut Machine<'_>,
    variable: u32,
    slot: u32,
    second: u32,
) -> Outcome<Id> {
    let function = machine.read_current(variable)?;
    let inner = machine
        .store
        .apply(function, machine.locals[slot as usize])?;
    machine.store.apply(inner, machine.locals[second as usize])
}

impl Leaf {
    pub(crate) fn of(compiled: &Compiled) -> Leaf {
        match compiled.shape {
            Shape::Slot(slot) => Leaf::Slot(slot),
            Shape::IntSlot(slot) => Leaf::IntSlot(slot),
            Shape::Constant(id) => Leaf::Constant(id),
            Shape::Current(variable) => Leaf::Current(variable),
            Shape::ApplyVar {
                variable,
                slot,
                is_int,
            } => Leaf::ApplyVar {
                variable,
                slot,
                is_int,
            },
            Shape::ApplyVar2 {
                variable,
                slot,
                second,
            } => Leaf::ApplyVar2 {
                variable,
                slot,
                second,
            },
            Shape::Field { slot, key, hint } => Leaf::Field { slot, key, hint },
            Shape::Other | Shape::SimulationRun(_) => Leaf::Eval(compiled.eval.clone()),
        }
    }

    #[inline(always)]
    pub(crate) fn read(&self, machine: &mut Machine<'_>) -> Outcome<Id> {
        match self {
            Leaf::Slot(slot) | Leaf::IntSlot(slot) => Ok(machine.locals[*slot as usize]),
            Leaf::Constant(id) => Ok(*id),
            Leaf::Current(variable) => machine.read_current(*variable),
            Leaf::ApplyVar { variable, slot, .. } => {
                let function = machine.read_current(*variable)?;
                let key = machine.locals[*slot as usize];
                machine.store.apply(function, key)
            }
            Leaf::ApplyVar2 {
                variable,
                slot,
                second,
            } => apply_var2(machine, *variable, *slot, *second),
            Leaf::Field { slot, key, hint } => {
                let record = machine.locals[*slot as usize];
                field_of(machine, record, *key, *hint)
            }
            Leaf::Eval(eval) => eval(machine),
        }
    }
}

impl Predicate {
    pub(crate) fn of(compiled: &Compiled) -> Predicate {
        match &compiled.predicate {
            Some(predicate) => (**predicate).clone(),
            None => Predicate::Eval {
                eval: compiled.eval.clone(),
                is_checked: !compiled.is_boolean,
            },
        }
    }

    pub(crate) fn build(&self) -> Test {
        match self {
            Predicate::Equal {
                left,
                right,
                is_equal,
            } => build_equal(left, right, *is_equal),
            Predicate::Member {
                element,
                set,
                is_in,
            } => {
                let (element, set, is_in) = (element.clone(), set.clone(), *is_in);
                test(move |machine| {
                    let element = element.read(machine)?;
                    let set = set.read(machine)?;
                    if !is_tested_set_kind(machine.store.kind_of(set)) {
                        return Err(Bail("membership in a non-set"));
                    }
                    Ok(machine.store.is_member(element, set)? == is_in)
                })
            }
            Predicate::Not(operand) => match &**operand {
                Predicate::And(operands) => {
                    let operands = build_all(operands);
                    test(move |machine| {
                        for operand in operands.iter() {
                            if !operand(machine)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    })
                }
                operand => {
                    let operand = operand.build();
                    test(move |machine| Ok(!operand(machine)?))
                }
            },
            Predicate::And(operands) => {
                let operands = build_all(operands);
                test(move |machine| {
                    for operand in operands.iter() {
                        if !operand(machine)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                })
            }
            Predicate::Or(operands) => {
                let operands = build_all(operands);
                test(move |machine| {
                    for operand in operands.iter() {
                        if operand(machine)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                })
            }
            Predicate::Implies(left, right) => {
                let consequent = right.build();
                if let Predicate::Equal {
                    left: Leaf::IntSlot(first),
                    right: Leaf::IntSlot(second),
                    is_equal: false,
                } = &**left
                {
                    let (first, second) = (*first as usize, *second as usize);
                    return test(move |machine| {
                        if machine.locals[first] == machine.locals[second] {
                            return Ok(true);
                        }
                        consequent(machine)
                    });
                }
                let antecedent = left.build();
                test(move |machine| Ok(!antecedent(machine)? || consequent(machine)?))
            }
            Predicate::Eval { eval, is_checked } => {
                let eval = eval.clone();
                if *is_checked {
                    test(move |machine| match eval(machine)? {
                        TRUE => Ok(true),
                        FALSE => Ok(false),
                        _ => Err(Bail("expected a boolean")),
                    })
                } else {
                    test(move |machine| Ok(eval(machine)? == TRUE))
                }
            }
        }
    }
}

fn build_all(predicates: &[Predicate]) -> Box<[Test]> {
    predicates.iter().map(Predicate::build).collect()
}

fn build_equal(left: &Leaf, right: &Leaf, is_equal: bool) -> Test {
    match (left, right) {
        (Leaf::IntSlot(first), Leaf::IntSlot(second)) => {
            let (first, second) = (*first as usize, *second as usize);
            test(move |machine| Ok((machine.locals[first] == machine.locals[second]) == is_equal))
        }
        (
            Leaf::ApplyVar {
                variable,
                slot,
                is_int: true,
            },
            Leaf::Constant(constant),
        ) => {
            let (variable, slot, constant) = (*variable, *slot as usize, *constant);
            test(move |machine| {
                let function = machine.read_current(variable)?;
                let key = machine.locals[slot];
                let value = machine.store.apply(function, key)?;
                Ok(machine.store.equals(value, constant)? == is_equal)
            })
        }
        (
            Leaf::ApplyVar { variable, slot, .. },
            Leaf::Constant(_) | Leaf::Slot(_) | Leaf::IntSlot(_),
        ) => {
            let (variable, slot, right) = (*variable, *slot as usize, right.clone());
            test(move |machine| {
                let function = machine.read_current(variable)?;
                let key = machine.locals[slot];
                let value = machine.store.apply(function, key)?;
                let other = match right {
                    Leaf::Constant(constant) => constant,
                    Leaf::Slot(other) | Leaf::IntSlot(other) => machine.locals[other as usize],
                    _ => unreachable!("a constant or a bound name"),
                };
                Ok(machine.store.equals(value, other)? == is_equal)
            })
        }
        (Leaf::Field { slot, key, hint }, Leaf::Constant(constant)) => {
            let (slot, key, hint, constant) = (*slot as usize, *key, *hint, *constant);
            test(move |machine| {
                let record = machine.locals[slot];
                let value = field_of(machine, record, key, hint)?;
                if is_other_scalar(machine, value, constant) {
                    return Ok(!is_equal);
                }
                Ok(machine.store.equals_asked(value, constant)? == is_equal)
            })
        }
        (Leaf::Current(variable), Leaf::Constant(constant)) => {
            let (variable, constant) = (*variable, *constant);
            test(move |machine| {
                let value = machine.read_current(variable)?;
                Ok(machine.store.equals(value, constant)? == is_equal)
            })
        }
        (
            Leaf::ApplyVar2 {
                variable,
                slot,
                second,
            },
            Leaf::Constant(constant),
        ) => {
            let (variable, slot, second, constant) = (*variable, *slot, *second, *constant);
            test(move |machine| {
                let value = apply_var2(machine, variable, slot, second)?;
                Ok(machine.store.equals_asked(value, constant)? == is_equal)
            })
        }
        (Leaf::Slot(slot) | Leaf::IntSlot(slot), Leaf::Constant(constant)) => {
            let (slot, constant) = (*slot as usize, *constant);
            test(move |machine| {
                let value = machine.locals[slot];
                Ok(machine.store.equals_asked(value, constant)? == is_equal)
            })
        }
        (Leaf::Eval(left), Leaf::Constant(constant)) => {
            let (left, constant) = (left.clone(), *constant);
            test(move |machine| {
                let value = left(machine)?;
                Ok(machine.store.equals_asked(value, constant)? == is_equal)
            })
        }
        _ => {
            let (left, right) = (left.clone(), right.clone());
            test(move |machine| {
                let left = left.read(machine)?;
                let right = right.read(machine)?;
                Ok(machine.store.equals_asked(left, right)? == is_equal)
            })
        }
    }
}

#[inline(always)]
fn is_other_scalar(machine: &Machine<'_>, value: Id, constant: Id) -> bool {
    let kind = machine.store.kind_of(constant);
    value != constant && kind <= KIND_STRING && machine.store.kind_of(value) == kind
}

#[derive(Clone, Copy)]
enum Target {
    Constant(Id),
    Slot(u32),
}

#[derive(Clone)]
pub(crate) struct Reject {
    key: Id,
    target: Target,
    hint: u32,
    is_exact: bool,
}

impl Reject {
    fn from_equality(predicate: &Predicate, bound: u32, is_exact: bool) -> Option<Reject> {
        let Predicate::Equal {
            left,
            right,
            is_equal: true,
        } = predicate
        else {
            return None;
        };
        let (field, other) = match (left, right) {
            (Leaf::Field { slot, key, hint }, other) if *slot == bound => ((*key, *hint), other),
            (other, Leaf::Field { slot, key, hint }) if *slot == bound => ((*key, *hint), other),
            _ => return None,
        };
        let target = match other {
            Leaf::Constant(constant) => Target::Constant(*constant),
            Leaf::Slot(slot) | Leaf::IntSlot(slot) if *slot != bound => Target::Slot(*slot),
            _ => return None,
        };
        Some(Reject {
            key: field.0,
            target,
            hint: field.1,
            is_exact,
        })
    }

    pub(crate) fn of(predicate: &Predicate, bound: u32) -> Option<Reject> {
        let (first, is_alone) = Self::leading(predicate);
        Self::from_equality(first, bound, is_alone)
    }

    pub(crate) fn of_forall(predicate: &Predicate, bound: u32) -> Option<Reject> {
        match predicate {
            Predicate::Implies(left, _) => Self::from_equality(Self::leading(left).0, bound, false),
            _ => None,
        }
    }

    // The first test a predicate makes, before any other conjunct, and whether it is the only one.
    fn leading(mut predicate: &Predicate) -> (&Predicate, bool) {
        let mut is_alone = true;
        while let Predicate::And(operands) = predicate
            && let Some(first) = operands.first()
        {
            is_alone &= operands.len() == 1;
            predicate = first;
        }
        (predicate, is_alone)
    }

    #[inline(always)]
    fn target(&self, machine: &Machine<'_>) -> Id {
        match self.target {
            Target::Constant(constant) => constant,
            Target::Slot(slot) => machine.locals[slot as usize],
        }
    }

    #[inline(always)]
    pub(crate) fn is_exact(&self) -> bool {
        self.is_exact
    }

    #[inline(always)]
    pub(crate) fn rejects(&self, machine: &Machine<'_>, element: Id) -> bool {
        let hinted = machine.field_hint(self.hint);
        let mut position = hinted;
        let Some(value) = machine.store.field_by_id(element, self.key, &mut position) else {
            return false;
        };
        if position != hinted {
            machine.set_field_hint(self.hint, position);
        }
        is_other_scalar(machine, value, self.target(machine))
    }

    #[inline(always)]
    pub(crate) fn push_bucket(&self, machine: &mut Machine<'_>, set: Id) -> Option<usize> {
        let target = self.target(machine);
        machine.push_discriminant_bucket(set, self.key, target, self.hint)
    }

    #[inline(always)]
    pub(crate) fn bucket_len(&self, machine: &mut Machine<'_>, set: Id) -> Option<usize> {
        let target = self.target(machine);
        machine.discriminant_bucket_len(set, self.key, target, self.hint)
    }

    #[inline(always)]
    pub(crate) fn filtered_set(&self, machine: &mut Machine<'_>, set: Id) -> Option<Id> {
        let target = self.target(machine);
        machine.discriminant_filtered_set(set, self.key, target, self.hint)
    }
}

pub(crate) fn evaluate(predicate: &Predicate) -> Eval {
    let test = predicate.build();
    eval(move |machine| test(machine).map(bool_id))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Program;
    use tla_values::Store;

    fn units(text: &str) -> Vec<u16> {
        text.encode_utf16().collect()
    }

    fn type_test(store: &mut Store, constant: Id) -> Predicate {
        Predicate::And(vec![
            Predicate::Equal {
                left: Leaf::Field {
                    slot: 0,
                    key: store.str(&units("type")),
                    hint: 0,
                },
                right: Leaf::Constant(constant),
                is_equal: true,
            },
            Predicate::Eval {
                eval: eval(|_| Err(Bail("evaluated past the leading test"))),
                is_checked: true,
            },
        ])
    }

    #[test]
    fn rejects_only_records_whose_field_is_another_scalar_of_the_constants_kind() {
        let mut store = Store::new();
        store.reset(std::iter::empty::<&[u16]>());
        let (kind, other, number) = (units("type"), units("other"), units("number"));
        let phase1a = store.str(&units("phase1a"));
        let phase2a = store.str(&units("phase2a"));
        let one = store.int(1).expect("an integer");
        let model = store.model(&units("m1"));
        let typed = {
            let keys = [store.str(&kind), store.str(&number)];
            store.create_record_shape(&keys)
        };
        let untyped = {
            let keys = [store.str(&other)];
            store.create_record_shape(&keys)
        };
        let elements = [
            (store.record_of(&typed, &[phase2a, one]), true),
            (store.record_of(&typed, &[phase1a, one]), false),
            (store.record_of(&typed, &[one, one]), false),
            (store.record_of(&typed, &[model, one]), false),
            (store.record_of(&untyped, &[phase2a]), false),
            (store.tuple_of(&[phase2a]), false),
            (phase2a, false),
        ];
        let reject = Reject::of(&type_test(&mut store, phase1a), 0).expect("a leading field test");
        assert!(Reject::of(&type_test(&mut store, phase1a), 1).is_none());
        let program = Program {
            hint_count: 1,
            ..Program::default()
        };
        let machine = crate::machine::Machine::new(&program, store);
        for (element, is_rejected) in elements {
            assert_eq!(reject.rejects(&machine, element), is_rejected, "{element}");
        }
    }

    #[test]
    fn finds_the_leading_test_of_a_nested_conjunction() {
        let mut store = Store::new();
        store.reset(std::iter::empty::<&[u16]>());
        let constant = store.str(&units("phase1a"));
        let nested = |store: &mut Store| {
            Predicate::And(vec![
                type_test(store, constant),
                Predicate::Eval {
                    eval: eval(|_| Err(Bail("evaluated past the leading test"))),
                    is_checked: true,
                },
            ])
        };
        let reject = Reject::of(&nested(&mut store), 0).expect("a leading field test");
        assert!(!reject.is_exact());
        let implied = |left: Predicate| {
            Predicate::Implies(
                Box::new(left),
                Box::new(Predicate::Eval {
                    eval: eval(|_| Ok(tla_values::store::TRUE)),
                    is_checked: true,
                }),
            )
        };
        for left in [type_test(&mut store, constant), nested(&mut store)] {
            let predicate = implied(left);
            assert!(Reject::of(&predicate, 0).is_none());
            let reject = Reject::of_forall(&predicate, 0).expect("a leading field test");
            assert!(!reject.is_exact());
            assert!(Reject::of_forall(&predicate, 1).is_none());
        }
        assert!(Reject::of_forall(&type_test(&mut store, constant), 0).is_none());
    }

    #[test]
    fn discriminant_index_partitions_mixed_record_shapes() {
        let mut store = Store::new();
        let names = ["a", "b", "type", "t1", "t2", "t3"].map(units);
        store.reset(names.iter().map(Vec::as_slice));
        let [k_a, k_b, k_type] = ["a", "b", "type"].map(|name| store.str(&units(name)));
        let [t1, t2, t3] = ["t1", "t2", "t3"].map(|name| store.str(&units(name)));
        let shape1 = store.create_record_shape(&[k_type]);
        let shape2 = store.create_record_shape(&[k_a, k_b, k_type]);
        let mut msgs = Vec::new();
        for i in 0..4 {
            let v = store.int(i).unwrap();
            msgs.push(store.record_of(&shape2, &[v, v, t1]));
            msgs.push(store.record_of(&shape2, &[v, v, t2]));
        }
        msgs.push(store.record_of(&shape1, &[t1]));
        let set = store.set_of(&msgs).unwrap();

        let exact = Predicate::Equal {
            left: Leaf::Field {
                slot: 0,
                key: k_type,
                hint: 0,
            },
            right: Leaf::Constant(t1),
            is_equal: true,
        };
        let reject_t1 = Reject::of(&exact, 0).expect("exact reject");
        assert!(reject_t1.is_exact());
        let reject_t3 = Reject::of(
            &Predicate::Equal {
                left: Leaf::Constant(t3),
                right: Leaf::Field {
                    slot: 0,
                    key: k_type,
                    hint: 0,
                },
                is_equal: true,
            },
            0,
        )
        .expect("symmetric reject");

        let program = Program {
            hint_count: 1,
            slot_count: 2,
            ..Program::default()
        };
        let mut machine = crate::machine::Machine::new(&program, store);
        // Promotes on the 3rd scan of the same (set, key) pair.
        assert_eq!(reject_t1.bucket_len(&mut machine, set), None);
        assert_eq!(reject_t1.bucket_len(&mut machine, set), None);
        assert_eq!(reject_t1.bucket_len(&mut machine, set), Some(5));
        assert_eq!(reject_t3.bucket_len(&mut machine, set), Some(0));
        let filtered = reject_t1.filtered_set(&mut machine, set).expect("indexed");
        assert_eq!(machine.store.size_of(filtered), 5);
        assert_eq!(
            reject_t3.filtered_set(&mut machine, set),
            Some(tla_values::store::EMPTY_SET)
        );

        let mixed = {
            let one = machine.store.int(1).unwrap();
            machine.store.with_element(set, one)
        };
        assert!(mixed.is_err() || reject_t1.bucket_len(&mut machine, mixed.unwrap()).is_none());
    }
}
