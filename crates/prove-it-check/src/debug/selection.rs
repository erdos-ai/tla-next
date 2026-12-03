use tla_dap::Step;
use tla_engine::debug::GenerationStep;
use tla_ir::Ir;
use tla_values::{Id, Store};

use crate::trace::format_texts;

pub(super) fn select(
    ir: &Ir,
    store: &Store,
    current: &[Id],
    states: &[Vec<Id>],
    step: Step,
) -> GenerationStep {
    match step {
        Step::Out => GenerationStep::Out,
        Step::Continue => GenerationStep::Continue,
        Step::In | Step::Over => {
            let render = |state: &[Id]| {
                let values = state
                    .iter()
                    .map(|&value| tla_values::print::format_value(store, value))
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?;
                Some(format_texts(ir, &values).encode_utf16().collect::<Vec<_>>())
            };
            let Some(source) = render(current) else {
                return GenerationStep::Continue;
            };
            let distances = states.iter().enumerate().filter_map(|(index, state)| {
                let target = render(state)?;
                let distance = source.len().abs_diff(target.len())
                    + source.iter().zip(target).filter(|(a, b)| **a != *b).count();
                Some((index, distance))
            });
            let winner = match step {
                Step::In => distances.min_by_key(|&(_, distance)| distance),
                _ => distances.min_by_key(|&(_, distance)| std::cmp::Reverse(distance)),
            };
            winner.map_or(GenerationStep::Continue, |(i, _)| GenerationStep::Select(i))
        }
    }
}
