// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! These dense transition weights use `u = 1`. Pack `p` scales them by `u^p`.

use crate::{LANES, PACK_ROWS, ROUNDS, dual, plane};
use leanvm_statement::field::{E, ZERO};
use leanvm_statement::scalar::powers;
use primitives::hash::{PI, RHO};
use std::array::from_fn;

/// A weight on each bit of each lane.
type State = [[E; 64]; LANES];

pub struct Weights {
    /// On row `q < 8192` of a pack, the weight `L_x` of `B(x)`.
    pub linear: Vec<[E; 5]>,
    /// On row `q`, the weight `H_x` of `Dec(B(x + 1) B(x + 2))`.
    pub product: Vec<[E; 5]>,
    /// On each raw lane `l`, its weight's Frobenius form `W_(l, k) = Σ_z μ_z φ^k(w_l[z])`.
    pub raw_forms: Vec<[E; 64]>,
}

impl Weights {
    /// The weights of the equations `wt_j(l, z) = v^(l + 25 z + 1600 j)`, collected on the words they read.
    pub fn new(v: E) -> Self {
        let power = powers(v, 1600 * (ROUNDS + 1));
        let equation = |j: usize| -> State { from_fn(|l| from_fn(|z| power[l + 25 * z + 1600 * j])) };
        let mut weights = Self {
            linear: vec![[ZERO; 5]; PACK_ROWS],
            product: vec![[ZERO; 5]; PACK_ROWS],
            raw_forms: Vec::new(),
        };
        for j in 0..ROUNDS {
            // Round `j`'s χ output enters equation `j + 1` through θ, the last one the output equation directly.
            let h = if j + 1 < ROUNDS {
                theta_transpose(&equation(j + 1))
            } else {
                equation(ROUNDS)
            };
            let direct = equation(j);
            for l in 0..LANES {
                let (x, y) = (l % 5, l / 5);
                let (to, rotation) = (PI[l], RHO[l] as usize);
                for z in 0..64 {
                    let q = z + 64 * plane(j, y);
                    weights.product[q][x] = h[l][z];
                    weights.linear[q][x] += h[l][z];
                    weights.linear[q][(x + 2) % 5] += h[l][z];
                    weights.linear[(z + rotation) % 64 + 64 * plane(j, to / 5)][to % 5] += direct[l][z];
                }
            }
        }
        let raw: Vec<_> = theta_transpose(&equation(0))
            .into_iter()
            .chain(equation(ROUNDS))
            .collect();
        weights.raw_forms = parallel::map_collect(2 * LANES, |l| frobenius_form(&raw[l]));
        weights
    }
}

/// `Σ_z μ_z φ^k(w[z])` for each `k`.
fn frobenius_form(w: &[E; 64]) -> [E; 64] {
    let mu = dual().mu;
    let mut form = [ZERO; 64];
    for (&w, &mu) in w.iter().zip(&mu) {
        let mut conjugate = w;
        for term in &mut form {
            *term += conjugate * mu;
            conjugate = conjugate.square();
        }
    }
    form
}

/// The transposed θ map gives `(θᵀ w)[x, y, z] = w[x, y, z] + Σ_y' w[x + 1, y', z] + Σ_y' w[x - 1, y', z + 1]`.
fn theta_transpose(w: &State) -> State {
    let column = |x: usize, z: usize| (0..5).fold(ZERO, |sum, y| sum + w[x % 5 + 5 * y][z % 64]);
    from_fn(|l| from_fn(|z| w[l][z] + column(l + 1, z) + column(l + 4, z + 1)))
}
