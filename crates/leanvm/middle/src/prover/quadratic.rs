// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A quadratic term of a sumcheck, `Σ weight · value`, on pairs of rows.

use leanvm_statement::field::{E, ZERO};
use packed_chi::prover::cubic::fold;

/// Number of pairs per task.
const CHUNK: usize = 1 << 12;

pub struct Quadratic {
    pub weights: Vec<E>,
    pub values: Vec<E>,
}

impl Quadratic {
    /// The weights and values have equal length, with implicit zeros beyond their rows.
    pub fn new(weights: Vec<E>, values: Vec<E>) -> Self {
        assert_eq!(weights.len(), values.len());
        Self { weights, values }
    }

    /// The round's `c_0, c_2`.
    pub fn message(&self) -> [E; 2] {
        parallel::map_reduce(
            self.values.len().div_ceil(2 * CHUNK),
            || [ZERO; 2],
            |chunk| {
                let range = 2 * CHUNK * chunk..self.values.len().min(2 * CHUNK * (chunk + 1));
                let pairs = self.weights[range.clone()]
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .zip(self.values[range].as_chunks::<2>().0);
                pairs.fold([ZERO; 2], |[c0, c2], (w, v)| {
                    [c0 + w[0] * v[0], c2 + (w[0] + w[1]) * (v[0] + v[1])]
                })
            },
            |a, b| [a[0] + b[0], a[1] + b[1]],
        )
    }

    pub fn bind(&mut self, r: E) {
        self.weights = fold(&self.weights, r);
        self.values = fold(&self.values, r);
    }
}
