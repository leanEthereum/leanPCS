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
use packed_chi::{
    LANES, PACK, Packs, ROUNDS, Table, USED_ROWS, decode, dual, embed, plane, psi, raw_terminal, round_constants,
    terminal,
};
use primitives::field::F64;
use primitives::hash::RC;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::array::from_fn;

/// One table, a main table of four pages with an overflow table of one page, and the same with nested packs in the
/// overflow table.
const LAYOUTS: [Packs; 3] = [
    Packs {
        log: 4,
        overflow: false,
        nested: false,
    },
    Packs {
        log: 7,
        overflow: true,
        nested: false,
    },
    Packs {
        log: 7,
        overflow: true,
        nested: true,
    },
];

fn scalar(rng: &mut StdRng) -> E {
    E::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

/// `B` and the raw lanes of `states`.
fn trace(packs: Packs, states: &[[u64; LANES]]) -> Vec<F64> {
    let mut words = vec![F64::ZERO; packs.b_words() + ((2 * LANES) << packs.call_vars())];
    let (columns, raw) = words.split_at_mut(packs.b_words());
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
    let raw = &words[packs.b_words()..];
    let table = packs.tables()[0];
    let column = |x: usize| &words[table.column(x)..];
    let mut chi = [0u64; LANES];
    for l in 0..LANES {
        assert_eq!(raw[(LANES + l) * packs.calls()].0, ZERO_STATE[l], "raw output lane {l}");
        // Round 23's χ and ι, from the packed state after θ, ρ and π.
        let bit = |x: usize, z: usize| unembed(column(x % 5)[table.row(0, ROUNDS - 1, l / 5, z)].0, 0);
        let x = l % 5;
        chi[l] = (0..64).fold(0, |lane, z| {
            lane | (bit(x, z) ^ (bit(x + 1, z) ^ 1) & bit(x + 2, z)) << z
        });
    }
    chi[0] ^= RC[ROUNDS - 1];
    assert_eq!(chi, ZERO_STATE, "the packed last round");
}

/// The pack of the table's pack `p`, the nested packs after the others.
fn global(table: Table, p: usize) -> usize {
    match p.checked_sub(table.count()) {
        Some(e) => table.nested.expect("nested packs") + e,
        None => table.first + p,
    }
}

/// The word in a column of the table's pack `p` on pack row `q`, the nested packs after the others.
fn address(table: Table, p: usize, q: usize) -> usize {
    match p.checked_sub(table.count()) {
        Some(e) => table.nested_word(e, q),
        None => table.word(p, q),
    }
}

/// The word of `B(x)` of the table's pack `p` on pack row `q`.
fn word(words: &[F64], table: Table, x: usize, p: usize, q: usize) -> u64 {
    words[table.column(x % 5) + address(table, p, q)].0
}

/// The round-constant contribution and the weighted sum cancel on the valid witness.
fn weighted_sum(packs: Packs, words: &[F64], weights: &Weights, u: E, v: E) -> E {
    let up = powers(u, packs.count());
    let mut sum = round_constants(packs, u, v);
    for table in packs.tables() {
        for q in 0..USED_ROWS {
            for p in 0..table.count() + table.nested_packs() {
                let b = |x: usize| word(words, table, x, p, q);
                for x in 0..5 {
                    let product = decode((K(b(x + 1)) * K(b(x + 2))).0);
                    sum += up[global(table, p)] * (weights.linear[q][x] * K(b(x)) + weights.product[q][x] * K(product));
                }
            }
        }
    }
    let raw = &words[packs.b_words()..];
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
    for packs in LAYOUTS {
        // The zero states of the padding fill the last six packs and a part of the pack before them.
        let calls = packs.table_calls() - 100;
        let states: Vec<_> = (0..calls).map(|_| from_fn(|_| rng.next_u64())).collect();
        let words = trace(packs, &states);
        let (u, v) = (scalar(&mut rng), scalar(&mut rng));
        let weights = Weights::new(v);
        assert_eq!(weighted_sum(packs, &words, &weights, u, v), ZERO);
        // The Frobenius form satisfies `Σ_k ψ^k(t_k) = C_ι`, with the terms of `B` in `t_0`.
        let mut t = raw_terms(packs, &words[packs.b_words()..], &weights, u);
        let up = powers(u, packs.count());
        for table in packs.tables() {
            t.iter_mut()
                .zip(BitSums::new(table, &words, &weights, u).terms(u))
                .for_each(|(t, term)| *t += term);
            for q in 0..USED_ROWS {
                for x in 0..5 {
                    for p in 0..table.count() + table.nested_packs() {
                        t[0] += up[global(table, p)] * weights.linear[q][x] * K(word(&words, table, x, p, q));
                    }
                }
            }
        }
        let form = (0..64).fold(ZERO, |sum, k| sum + psi(t[k], k));
        assert_eq!(form, round_constants(packs, u, v));
        let raw_output = packs.b_words() + LANES * packs.calls() + 7;
        let raw_past_the_tables =
            (packs.table_calls() < packs.calls()).then_some(packs.b_words() + packs.table_calls() + 3);
        let packed = packs.tables().into_iter().flat_map(|t| {
            let nested = (t.nested_packs() > 0).then(|| t.nested_word(t.nested_packs() - 1, 40 + 64 * plane(11, 2)));
            [t.row(t.count() - 5, 11, 2, 40)]
                .into_iter()
                .chain(nested)
                .map(move |w| t.column(3) + w)
        });
        for at in [raw_output].into_iter().chain(raw_past_the_tables).chain(packed) {
            let mut changed = words.clone();
            changed[at].0 ^= 1 << 3;
            assert_ne!(weighted_sum(packs, &changed, &weights, u, v), ZERO, "word {at}");
        }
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
    for packs in LAYOUTS {
        let (u, v) = (scalar(&mut rng), scalar(&mut rng));
        let factors: Vec<E> = (0..64).map(|_| scalar(&mut rng)).collect();
        let r: Vec<E> = (0..packs.row_vars()).map(|_| scalar(&mut rng)).collect();
        let weights = Weights::new(v);
        let up = powers(u, packs.count());
        for table in packs.tables() {
            let eq = eq_kernel(&r[..table.row_vars()]);
            let (mut linear, mut product) = ([ZERO; 5], [ZERO; 5]);
            for q in 0..USED_ROWS {
                for p in 0..table.count() + table.nested_packs() {
                    let (e, power) = (eq[address(table, p, q)], up[global(table, p)]);
                    for x in 0..5 {
                        linear[x] += e * power * weights.linear[q][x];
                        let mut h = power * weights.product[q][x];
                        for k in 0..64 {
                            product[x] += e * factors[k] * dual().decode[k] * h;
                            h = h.square();
                        }
                    }
                }
            }
            let end = terminal(table, u, v, &factors, &r[..table.row_vars()]);
            assert_eq!(end.linear, linear);
            assert_eq!(end.product, product);
        }
        let raw = raw_weights(packs, &weights, u, &factors);
        let raw = raw.iter().zip(&eq_kernel(&r)).fold(ZERO, |sum, (&w, &e)| sum + w * e);
        assert_eq!(raw_terminal(packs, u, v, &factors, &r), raw);
    }
}

/// Both sides of each cutoff of the greedy layout, as `(packs, log, overflow, nested)`.
#[test]
fn the_layout_takes_the_largest_main_table_then_a_second_table_then_its_nested_packs() {
    for (packs, log, overflow, nested) in [
        (16, 4, false, false),
        (17, 5, false, false),
        (32, 5, false, false),
        (33, 6, false, false),
        (63, 6, false, false),
        (64, 6, false, false),
        (65, 7, true, false),
        (80, 7, true, false),
        (81, 7, true, true),
        (82, 7, false, false),
        (128, 7, false, false),
        (160, 8, true, false),
        (161, 8, true, true),
        (162, 8, true, true),
        (163, 8, false, false),
        (512, 9, false, false),
        (513, 10, true, false),
        (640, 10, true, false),
        (641, 10, true, true),
        (648, 10, true, true),
        (649, 10, false, false),
    ] {
        let layout = Packs::for_calls(PACK * packs);
        assert_eq!(layout, Packs { log, overflow, nested }, "{packs} packs");
        assert!(layout.table_calls() >= PACK * packs && layout.table_calls() <= layout.calls());
    }
    // 10,301 calls: a main table of 512 packs and a second of 128 with its 8 nested packs from pack 640.
    let [main, second] = Packs::for_calls(10_301).tables()[..] else {
        panic!("two tables")
    };
    assert_eq!(
        (main.count(), main.nested, second.count(), second.nested),
        (512, None, 128, Some(640))
    );
    assert_eq!(second.nested_packs(), 8);
}

/// The nested words of every nested pack of a table of one page, up to 8, are distinct and lie in the last group, apart
/// from the words of the packs.
#[test]
fn the_nested_words_are_distinct_and_apart_from_the_packs() {
    for log in 4..=7 {
        let table = Table {
            first: 0,
            log,
            page_log: log,
            start: 0,
            nested: Some(1 << log),
        };
        let words: Vec<usize> = (0..table.nested_packs())
            .flat_map(|e| (0..USED_ROWS).map(move |q| table.nested_word(e, q)))
            .collect();
        let distinct: std::collections::HashSet<_> = words.iter().collect();
        assert_eq!(distinct.len(), words.len(), "log {log}");
        let used: std::collections::HashSet<_> = (0..table.count())
            .flat_map(|p| (0..USED_ROWS).map(move |q| table.word(p, q)))
            .collect();
        assert!(words.iter().all(|w| *w < 1 << table.row_vars() && !used.contains(w)));
    }
}
