// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The prover's part: the words of `B` and the raw lanes, the dense weights, the Frobenius form with its folds, and
//! the row rounds on the χ terms.

pub mod cubic;
pub mod fold;
pub mod weights;
pub mod witness;

use primitives::field::{F192, F192x8};

fn load(values: &[F192]) -> F192x8 {
    F192x8::from_array(values[..8].try_into().expect("eight values"))
}
