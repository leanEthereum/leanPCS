// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Each copy block and the shuffle contribute `b = w / (α + σ)` and `q = (b (α + σ) + w) / w_r` to `C2` in basis
//! `B`. The prover computes `b` on `V_r` and computes `q` on `β_r + V_r`, where `w_r = 1`.

use crate::layout::CONSTANT_BLOCK;
use crate::prover::tables::{Tables, element, limbs};
use crate::setup::{Limbs, Setup, to_cosets};
use leanvm_statement::field::{E, K, ONE};
use primitives::field::F64;
use quotient::domain::point;
use quotient::ntt;

/// Each task batch-inverts one chunk.
fn invert(values: &mut [E]) {
    parallel::chunks_mut(values, 1 << 12, |_, chunk| {
        let mut prefixes = Vec::with_capacity(chunk.len());
        let total = chunk.iter().fold(ONE, |product, &x| {
            prefixes.push(product);
            product * x
        });
        let mut inverse = total.inv();
        for (x, prefix) in chunk.iter_mut().zip(prefixes).rev() {
            (*x, inverse) = (inverse * prefix, inverse * *x);
        }
    });
}

/// A copy or shuffle block carries values `w` of one or three limbs and tags `σ` on both `V_r` and `β_r + V_r`, with
/// columns for `b` and `q`.
struct Job<'a> {
    value: [Vec<&'a [F64]>; 2],
    tags: [&'a [F64]; 2],
    b: Limbs,
    q: Limbs,
}

/// `b` and `q` of a block, written to their columns of `words`.
fn quotients(job: &Job, alpha: E, words: &mut [F64]) {
    let n = job.tags[0].len();
    let pole = |tag: F64| alpha + E::from(K(tag.0));
    let mut inverses: Vec<E> = parallel::map_collect(n, |i| pole(job.tags[0][i]));
    invert(&mut inverses);
    let mut b_novel = limbs(&parallel::map_collect(n, |i| element(&job.value[0], i) * inverses[i]));
    ntt::coefficients_cols(&mut mutable(&mut b_novel), F64::ZERO);
    let mut b_coset = b_novel.clone();
    ntt::values_cols(&mut mutable(&mut b_coset), point(n));
    let b_coset = slices(&b_coset);
    let q = parallel::map_collect(n, |i| {
        element(&b_coset, i) * pole(job.tags[1][i]) + element(&job.value[1], i)
    });
    let mut q_novel = limbs(&q);
    ntt::coefficients_cols(&mut mutable(&mut q_novel), point(n));
    let novel: Vec<&[F64]> = b_novel.iter().chain(&q_novel).map(Vec::as_slice).collect();
    for (column, basis) in job.b.into_iter().chain(job.q).zip(ntt::subset_sums_of_cols(&novel)) {
        words[column.offset..][..n].copy_from_slice(&basis);
    }
}

/// The copy blocks' and the shuffle's `b` and `q`, from the tables and the lanes. `operands` holds the gate operands'
/// values on `β_G + V_G`.
pub fn write(
    setup: &Setup,
    values: &Tables,
    lanes: &[Vec<F64>],
    operands: &[[Vec<F64>; 3]; 4],
    alpha: E,
    zeta: E,
    words: &mut [F64],
) {
    let layout = &setup.layout;
    let constants: Vec<Vec<F64>> = layout.blocks[CONSTANT_BLOCK]
        .value
        .iter()
        .map(|column| constants(setup, column.offset, column.vars))
        .collect();
    // The values of the blocks after the operands, in their order, and on the cosets.
    let others: Vec<Vec<&[F64]>> = lanes
        .iter()
        .map(|lane| vec![lane.as_slice()])
        .chain(values.pack.iter().map(|limb| vec![limb.as_slice()]))
        .chain([
            slices(&values.pack),
            slices(&constants),
            slices(&values.fields[0]),
            slices(&values.fields[1]),
        ])
        .collect();
    let mut cosets = to_cosets(&others.concat()).into_iter();
    let others_cosets: Vec<Vec<Vec<F64>>> = others
        .iter()
        .map(|limbs| cosets.by_ref().take(limbs.len()).collect())
        .collect();

    // Each second-half record pushes `N = 1 + ζ lev + ζ^2 f_0 + ζ^3 f_1` to its ordinal.
    let records = &layout.records;
    let half = 1 << records.vars;
    let fields = values.fields.each_ref().map(|limbs| slices(limbs));
    let form = limbs(&parallel::map_collect(half, |i| {
        let field = |k: usize| element(&fields[k], half + i);
        ONE + zeta * (E::from(K(setup.levels[half + i])) + zeta * (field(0) + zeta * field(1)))
    }));
    let form_cosets = to_cosets(&slices(&form));
    let ord_coset = to_cosets(&[&values.ord]).remove(0);

    let mut jobs: Vec<Job> = layout
        .blocks
        .iter()
        .zip(&setup.sigma)
        .enumerate()
        .map(|(x, (block, sigma))| {
            let (value, coset) = if x < 4 {
                (slices(&values.operands[x]), slices(&operands[x]))
            } else {
                (others[x - 4].clone(), slices(&others_cosets[x - 4]))
            };
            Job {
                value: [value, coset],
                tags: [&sigma[0], &sigma[1]],
                b: block.b,
                q: block.q,
            }
        })
        .collect();
    jobs.push(Job {
        value: [slices(&form), slices(&form_cosets)],
        tags: [&values.ord, &ord_coset],
        b: records.b,
        q: records.q,
    });
    jobs.iter().for_each(|job| quotients(job, alpha, words));
}

/// The values on `V_κ` of the constants' limb column at `offset` of `F`.
fn constants(setup: &Setup, offset: usize, vars: usize) -> Vec<F64> {
    let mut values = setup.fixed.words()[offset..][..1 << vars].to_vec();
    ntt::subset_sums(&mut values);
    ntt::values(&mut values, F64::ZERO);
    values
}

fn slices(limbs: &[Vec<F64>]) -> Vec<&[F64]> {
    limbs.iter().map(Vec::as_slice).collect()
}

fn mutable(columns: &mut [Vec<F64>]) -> Vec<&mut [F64]> {
    columns.iter_mut().map(Vec::as_mut_slice).collect()
}
