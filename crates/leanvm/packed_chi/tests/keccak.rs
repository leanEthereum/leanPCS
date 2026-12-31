// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The packed χ tests check the Keccak-f witness against a known answer, compare the weighted sum and its Frobenius
//! form on valid and altered words, check the decode map on products of embeddings, and compare factored weights with
//! dense weights.

use leanvm_statement::field::{E, K, ZERO};
use leanvm_statement::multilinear::eq_kernel;
use leanvm_statement::scalar::powers;
use leanvm_verifier::keccak::RMFE_PROJECT;
use packed_chi::prover::fold::raw_weights;
use packed_chi::prover::fold::{BitSums, raw_terms};
use packed_chi::prover::weights::Weights;
use packed_chi::prover::witness;
use packed_chi::{LANES, PACK, Packs, ROUNDS, USED_ROWS, decode, dual, embed, psi, round_constants, terminal};
use primitives::field::F64;
use primitives::hash::RC;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::array::from_fn;

/// The slot of the raw lanes after the five columns of `B`.
const RAW_SLOT: usize = 5;

fn scalar(rng: &mut StdRng) -> E {
    E::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

/// `B` and the raw lanes of `states`.
fn trace(packs: Packs, states: &[[u64; LANES]]) -> Vec<F64> {
    let mut words = vec![F64::ZERO; (RAW_SLOT << packs.row_vars()) + ((2 * LANES) << packs.call_vars())];
    let (columns, raw) = words.split_at_mut(RAW_SLOT << packs.row_vars());
    witness::write(packs, states, columns, raw);
    words
}

/// Bit `i` of the sixteen that an embedding holds.
fn unembed(word: u64, i: usize) -> u64 {
    let product = (K(word) * K(embed(u16::MAX))).0;
    ((product & RMFE_PROJECT[i]).count_ones() & 1) as u64
}

#[test]
fn keccak_f_test_vector_passes_through_the_witness() {
    // Keccak-f[1600] of the zero state (the Keccak team's intermediate values).
    const ZERO_STATE: [u64; LANES] = [
        0xF1258F7940E1DDE7,
        0x84D5CCF933C0478A,
        0xD598261EA65AA9EE,
        0xBD1547306F80494D,
        0x8B284E056253D057,
        0xFF97A42D7F8E6FD4,
        0x90FEE5A0A44647C4,
        0x8C5BDA0CD6192E76,
        0xAD30A6F71B19059C,
        0x30935AB7D08FFC64,
        0xEB5AA93F2317D635,
        0xA9A6E6260D712103,
        0x81A57C16DBCF555F,
        0x43B831CD0347C826,
        0x01F22F1A11A5569F,
        0x05E5635A21D9AE61,
        0x64BEFEF28CC970F2,
        0x613670957BC46611,
        0xB87C5A554FD00ECB,
        0x8C3EE88A1CCF32C8,
        0x940C7922AE3A2614,
        0x1841F924A2C509E4,
        0x16F53526E70465C2,
        0x75F644E97F30A13B,
        0xEAF1FF7B5CECA249,
    ];
    let packs = Packs::for_calls(1);
    let words = trace(packs, &[[0; LANES]]);
    let raw = &words[RAW_SLOT << packs.row_vars()..];
    let column = |x: usize| &words[x << packs.row_vars()..];
    let mut chi = [0u64; LANES];
    for l in 0..LANES {
        assert_eq!(raw[(LANES + l) * packs.calls()].0, ZERO_STATE[l], "raw output lane {l}");
        // Round 23's χ and ι, from the packed state after θ, ρ and π.
        let bit = |x: usize, z: usize| unembed(column(x % 5)[packs.row(0, ROUNDS - 1, l / 5, z)].0, 0);
        let x = l % 5;
        chi[l] = (0..64).fold(0, |lane, z| {
            lane | (bit(x, z) ^ (bit(x + 1, z) ^ 1) & bit(x + 2, z)) << z
        });
    }
    chi[0] ^= RC[ROUNDS - 1];
    assert_eq!(chi, ZERO_STATE, "the packed last round");
}

/// The round-constant contribution and the weighted sum cancel on the valid witness.
fn weighted_sum(packs: Packs, words: &[F64], weights: &Weights, u: E, v: E) -> E {
    let rows = 1 << packs.row_vars();
    let up = powers(u, packs.count());
    let mut sum = round_constants(packs, u, v);
    for q in 0..USED_ROWS {
        for p in 0..packs.count() {
            let b = |x: usize| words[(x % 5) * rows + (q << packs.log) + p].0;
            for x in 0..5 {
                let product = decode((K(b(x + 1)) * K(b(x + 2))).0);
                sum += up[p] * (weights.linear[q][x] * K(b(x)) + weights.product[q][x] * K(product));
            }
        }
    }
    let raw = &words[RAW_SLOT * rows..];
    let power = powers(v, 1600 * (ROUNDS + 1));
    for l in 0..2 * LANES {
        let bit_weight = |z: usize| {
            if l >= LANES {
                return power[l - LANES + 25 * z + 1600 * ROUNDS];
            }
            // The transpose of theta adds the two neighboring column sums.
            let x = l % 5;
            (0..5).fold(power[l + 25 * z], |sum, y| {
                sum + power[(x + 1) % 5 + 5 * y + 25 * z] + power[(x + 4) % 5 + 5 * y + 25 * ((z + 1) % 64)]
            })
        };
        for p in 0..packs.count() {
            for z in 0..64 {
                let bits = (0..PACK).fold(0, |bits, i| {
                    bits | ((raw[l * packs.calls() + PACK * p + i].0 >> z & 1) as u16) << i
                });
                sum += up[p] * bit_weight(z) * K(embed(bits));
            }
        }
    }
    sum
}

#[test]
fn the_weighted_sum_and_its_frobenius_form_vanish_on_honest_words_only() {
    let mut rng = StdRng::seed_from_u64(1);
    let packs = Packs::for_calls(100);
    let states: Vec<_> = (0..100).map(|_| from_fn(|_| rng.next_u64())).collect();
    let words = trace(packs, &states);
    let (u, v) = (scalar(&mut rng), scalar(&mut rng));
    let weights = Weights::new(v);
    assert_eq!(weighted_sum(packs, &words, &weights, u, v), ZERO);
    // The Frobenius form satisfies `Σ_k ψ^k(t_k) = C_ι`, with the term of `B` in `t_0`.
    let mut t = raw_terms(packs, &words[RAW_SLOT << packs.row_vars()..], &weights, u);
    t.iter_mut()
        .zip(BitSums::new(packs, &words, &weights, u).terms(u))
        .for_each(|(t, term)| *t += term);
    let rows = 1 << packs.row_vars();
    let up = powers(u, packs.count());
    for q in 0..USED_ROWS {
        for x in 0..5 {
            for p in 0..packs.count() {
                t[0] += up[p] * weights.linear[q][x] * K(words[x * rows + (q << packs.log) + p].0);
            }
        }
    }
    let form = (0..64).fold(ZERO, |sum, k| sum + psi(t[k], k));
    assert_eq!(form, round_constants(packs, u, v));
    let raw_output = (RAW_SLOT << packs.row_vars()) + LANES * packs.calls() + 7;
    let packed = (3 << packs.row_vars()) + packs.row(5, 11, 2, 40);
    for at in [raw_output, packed] {
        let mut changed = words.clone();
        changed[at].0 ^= 1 << 3;
        assert_ne!(weighted_sum(packs, &changed, &weights, u, v), ZERO);
    }
}

#[test]
fn decode_takes_a_product_of_embeddings_to_the_embedding_of_the_and() {
    let mut rng = StdRng::seed_from_u64(3);
    for _ in 0..1000 {
        let (a, b) = (rng.next_u64() as u16, rng.next_u64() as u16);
        assert_eq!(decode((K(embed(a)) * K(embed(b))).0), embed(a & b));
    }
}

#[test]
fn the_terminal_is_the_dense_weights_at_the_point() {
    let mut rng = StdRng::seed_from_u64(2);
    let packs = Packs { log: 4 };
    let d = packs.row_vars();
    let (u, v) = (scalar(&mut rng), scalar(&mut rng));
    let factors: Vec<E> = (0..64).map(|_| scalar(&mut rng)).collect();
    let r: Vec<E> = (0..d).map(|_| scalar(&mut rng)).collect();
    let weights = Weights::new(v);
    let eq = eq_kernel(&r);
    let up = powers(u, packs.count());
    let (mut linear, mut product) = ([ZERO; 5], [ZERO; 5]);
    for q in 0..USED_ROWS {
        for p in 0..packs.count() {
            let e = eq[p + (q << packs.log)] * up[p];
            for x in 0..5 {
                linear[x] += e * weights.linear[q][x];
                let mut h = up[p] * weights.product[q][x];
                for k in 0..64 {
                    product[x] += eq[p + (q << packs.log)] * factors[k] * dual().decode[k] * h;
                    h = h.square();
                }
            }
        }
    }
    let raw = raw_weights(packs, &weights, u, &factors);
    let raw = raw.iter().zip(&eq).fold(ZERO, |sum, (&w, &e)| sum + w * e);
    let end = terminal(packs, u, v, &factors, &r);
    assert_eq!(end.linear, linear);
    assert_eq!(end.product, product);
    assert_eq!(end.raw, raw);
}
