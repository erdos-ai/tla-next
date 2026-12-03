#![allow(clippy::type_complexity)]

mod decide;
pub mod error;
pub mod isar;
pub mod provers;
pub mod pure;
pub mod tla;
pub mod tools;

pub use decide::decide;
