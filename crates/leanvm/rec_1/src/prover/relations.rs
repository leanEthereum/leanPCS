// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The gate `a b + c + d` and eight mask terms `μ_X X_1, μ_X X_2` contribute to `Q_W` over `w_G`. The lane terms
//! `Lane(l) + Raw(l)(y)` contribute over `w_h`. The prover writes the sum `Σ_k γ^k M_k / w_(r_k)` in basis `B`.

use crate::bus::{lane_power, mask_power};
use crate::domain::{coordinates, digits, tag};
use crate::prover::tables::{element, limbs};
use crate::setup::Setup;
use leanvm_statement::field::{E, K, ZERO};
use leanvm_statement::scalar::powers;
use primitives::field::F64;
use quotient::domain::point;
use quotient::ntt;
use std::array::from_fn;

/// Writes `Q_W` to its columns of `words`. `operands` are on `β_G + V_G`, where `w_G` is 1, and `lanes` are the raw
/// lanes on `V_h`. The lanes' quotient has degree `(h − 2) 2^(h−1)`, so it comes from `β_G + V_e`, a coset of `V_h`
/// at a time, where `w_h` is one constant.
pub fn write(setup: &Setup, operands: &[[Vec<F64>; 3]; 4], lanes: &[Vec<F64>], gamma: E, words: &mut [F64]) {
    let layout = &setup.layout;
    let (size, h) = (1 << layout.gate_vars, layout.packs.call_vars());
    let gammas = powers(gamma, lane_power(lanes.len()));
    let operand = |x: usize, i: usize| element(&operands[x].each_ref().map(Vec::as_slice), i);
    let limb = |x: usize, j: usize, i: usize| E::from(K(operands[x][j][i].0));
    let gate = parallel::map_collect(size, |i| {
        let masks = (0..4).fold(ZERO, |sum, x| {
            let pair = gammas[mask_power(x)] * limb(x, 1, i) + gammas[mask_power(x) + 1] * limb(x, 2, i);
            sum + pair * K(setup.masks[x][i].0)
        });
        operand(0, i) * operand(1, i) + operand(2, i) + operand(3, i) + masks
    });
    let mut quotient = limbs(&gate);
    quotient
        .iter_mut()
        .for_each(|limb| ntt::coefficients(limb, point(size)));

    let rows = 1 << h;
    let lane = |i: usize| {
        lanes
            .iter()
            .zip(&gammas[lane_power(0)..])
            .fold(ZERO, |sum, (lane, &k)| sum + k * K(lane[i].0))
    };
    let combined = limbs(&parallel::map_collect(rows, lane));
    let novel = combined.clone().map(|mut limb| {
        ntt::coefficients(&mut limb, F64::ZERO);
        limb
    });
    let e = layout.packs.lane_degree().ilog2() as usize + 1;
    let cosets: Vec<[Vec<F64>; 3]> = parallel::map_collect(1 << (e - h), |k| {
        let first = size + (k << h);
        let at = E::from(tag(first as u64));
        let delta: Vec<F64> = coordinates(at, h).iter().map(|y| F64(y.c0)).collect();
        let scale = F64(K(digits(at, h + 1)[h].c0).inv().0);
        from_fn(|j| {
            let mut values = vec![F64::ZERO; rows];
            ntt::on_coset_prefix_serial(&novel[j], first, &mut values);
            let raw = ntt::shifted_cube_serial(&combined[j], &delta, h);
            values.iter().zip(raw).map(|(&a, b)| (a + b) * scale).collect()
        })
    });
    let mut lanes_quotient: [Vec<F64>; 3] = from_fn(|j| cosets.iter().flat_map(|c| c[j].iter().copied()).collect());
    lanes_quotient
        .iter_mut()
        .for_each(|limb| ntt::coefficients(limb, point(size)));
    for ((novel, lanes), column) in quotient.iter_mut().zip(&lanes_quotient).zip(layout.quotient) {
        novel.iter_mut().zip(lanes).for_each(|(a, &b)| *a += b);
        ntt::subset_sums(novel);
        words[column.offset..][..size].copy_from_slice(novel);
    }
}
