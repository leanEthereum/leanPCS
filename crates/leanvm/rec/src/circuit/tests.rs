// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The templates on random inputs: every pull equals its push, and the results are the reference's, in rows of 8 (D8t,
//! the compiler's [`LOG_WIDTH`]).

use evm_link::chain::CHAIN_DOMAIN;
use evm_link::sponge::SHAKE_PAD;
use leanvm_statement::field::K;

use super::compile::LOG_WIDTH;
use super::keccak::{Bit, Sponge};
use super::layout::{Builder, Finished, Value};
use super::spec::PublicInputs;
use super::units::{Bools, Packer};

fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn no_public() -> PublicInputs {
    PublicInputs {
        statement: [0; 32],
        roots: vec![],
        elements: vec![],
        claim_hashes: vec![],
        side: vec![],
    }
}

/// The bits of `m`: a copy in the first block (it ends at the permutation's input slot); after it, a fused bit, or
/// (with `mixed`) also a plain bit through an XOR unit or a constant.
fn message_bits(
    b: &mut Builder,
    sponge: &mut Sponge,
    bools: &mut Bools,
    m: &[u8],
    mixed: Option<&mut u64>,
) -> Vec<Bit> {
    let mut mixed = mixed;
    m.iter()
        .flat_map(|byte| (0..8).map(move |j| byte >> j & 1 == 1))
        .enumerate()
        .map(|(i, bit)| {
            if i < super::keccak::RATE_BITS {
                return Bit::V(bools.bit_and_copy(&mut *b, bit).1);
            }
            match mixed.as_deref_mut().map(|seed| xorshift(seed) % 4) {
                Some(0) => Bit::V(bools.bit(&mut *b, bit)),
                Some(1) => {
                    if bit {
                        Bit::One
                    } else {
                        Bit::Zero
                    }
                }
                _ => {
                    let (v, slot) = bools.bit_fused(&mut *b, bit);
                    sponge.fused.insert(v, slot);
                    Bit::V(v)
                }
            }
        })
        .collect()
}

/// A sponge in the circuit of each message, its first `lanes` lanes, in rows of `2^log_width`: SHAKE256
/// (`Sponge::shake256_lanes`) with `domain` [`SHAKE_PAD`], the chain's hash (`Sponge::chain_lanes`) with
/// [`CHAIN_DOMAIN`]; the bits as [`message_bits`] makes them: one permutation a block, the last block's planes past the
/// lanes read not made, every later block's bit XORed at its slot, and the circuit holds. Returns the finished layout
/// and each output's bytes.
fn sponge_bytes(
    log_width: u8,
    domain: u8,
    cases: &[(Vec<u8>, usize)],
    mut mixed: Option<&mut u64>,
) -> (Finished, Vec<Vec<u8>>) {
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut outs = Vec::new();
    for (m, lanes) in cases {
        let bits = message_bits(&mut b, &mut sponge, &mut bools, m, mixed.as_deref_mut());
        outs.push(match domain {
            SHAKE_PAD => sponge.shake256_lanes(&mut b, &bits, *lanes),
            CHAIN_DOMAIN => sponge.chain_lanes(&mut b, &bits, *lanes),
            _ => unreachable!("SHAKE256's or the chain's"),
        });
    }
    let blocks: usize = cases.iter().map(|(m, _)| primitives::hash::permutations(m.len())).sum();
    assert_eq!(sponge.permutations, blocks, "one permutation a block");
    let unmade: usize = cases.iter().map(|(_, lanes)| 5 - lanes.div_ceil(5)).sum();
    assert_eq!(
        sponge.planes_unmade, unmade,
        "the last round's planes past the lanes read"
    );
    assert_eq!(
        sponge.close_fused(&mut b),
        0,
        "every later block's bit XORed at its slot"
    );
    let f = b.finish();
    assert_eq!(
        f.circuit.check(&f.witness, &no_public()),
        Ok(()),
        "every pull equals its push"
    );
    let bytes = outs
        .iter()
        .map(|out| {
            let mut bytes = vec![0u8; out.len() / 8];
            for (i, &v) in out.iter().enumerate() {
                let w = f.words[v as usize];
                assert!(w == K(0) || w == K(1), "an output bit is a bit");
                bytes[i / 8] |= (w.0 as u8) << (i % 8);
            }
            bytes
        })
        .collect();
    (f, bytes)
}

/// Random messages of the given lengths, `lanes` lanes each.
fn random_cases(seed: &mut u64, cases: &[(usize, usize)]) -> Vec<(Vec<u8>, usize)> {
    cases
        .iter()
        .map(|&(len, lanes)| ((0..len).map(|_| xorshift(seed) as u8).collect(), lanes))
        .collect()
}

/// Both sponges on random messages of every block case (shorter than a block, a block's last byte holding both padding
/// bytes at 135 and 271 bytes, the padding alone in a new block at 136 and 272, several blocks, a tagged claim's 770),
/// at 5 lanes (SHAKE256-320, the claims' `h40`; the chain's 40-byte state) and at 14 and 17 (the rate's lanes,
/// π1-rec4's wide draws: a last round of 3 and 4 planes): the outputs are the native sponges' (the chain's
/// `evm_link::chain::chain_rate`, SHAKE256's `primitives::hash::shake256`), and changed words at wired positions are
/// caught.
fn sponges_random(log_width: u8) {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let cases = random_cases(
        &mut seed,
        &[
            (0, 5),
            (1, 5),
            (32, 5),
            (80, 14),
            (90, 5),
            (100, 17),
            (134, 5),
            (135, 5),
            (136, 5),
            (137, 5),
            (200, 14),
            (271, 5),
            (272, 5),
            (300, 17),
            (674, 5),
            (746, 5),
            (770, 5),
            (794, 5),
        ],
    );
    let (_, outs) = sponge_bytes(log_width, SHAKE_PAD, &cases, None);
    for ((m, lanes), out) in cases.iter().zip(&outs) {
        let mut shake = vec![0u8; 8 * lanes];
        primitives::hash::shake256(&[&m[..]], &mut shake);
        assert_eq!(*out, shake, "SHAKE256 of {} bytes, {lanes} lanes", m.len());
    }
    let (f, outs) = sponge_bytes(log_width, CHAIN_DOMAIN, &cases, None);
    for ((m, lanes), out) in cases.iter().zip(&outs) {
        let rate = evm_link::chain::chain_rate(&[&m[..]]);
        assert_eq!(
            out[..],
            rate[..8 * lanes],
            "the chain's hash of {} bytes, {lanes} lanes",
            m.len()
        );
    }
    // A changed word at any wired position (not a self-loop no formula reads) is caught.
    let wired: Vec<usize> = (0..f.stats.positions_used)
        .filter(|&i| f.circuit.sigma[i] as usize != i)
        .collect();
    for k in 0..20 {
        let mut w = f.witness.clone();
        let i = wired[(xorshift(&mut seed) as usize) % wired.len()];
        w[i] = w[i] + K(1 + k);
        assert!(f.circuit.check(&w, &no_public()).is_err(), "a change at {i} is caught");
    }
    println!("{:?}", f.stats);
}

#[test]
fn packings_are_the_words() {
    let mut seed = 7u64;
    let mut b = Builder::new(LOG_WIDTH);
    let mut consts = super::keccak::Constants::new();
    let mut bools = Bools::new(&mut b);
    let mut packer = Packer::new(&mut b);
    let mut expected = Vec::new();
    let mut packed = Vec::new();
    for width in [1usize, 4, 15, 16, 31, 64, 64, 64] {
        let word = xorshift(&mut seed) & if width == 64 { u64::MAX } else { (1 << width) - 1 };
        // Every other bit, for the sparse case, when narrow.
        let bits: Vec<(usize, Value)> = (0..width)
            .filter(|e| width == 64 || width < 16 || e % 2 == 0)
            .map(|e| (e, bools.bit(&mut b, word >> e & 1 == 1)))
            .collect();
        let w: u64 = bits.iter().map(|&(e, _)| word & 1 << e).fold(0, |a, x| a | x);
        expected.push(w);
        packed.push(packer.pack(&mut b, &mut consts, &bits));
    }
    let f = b.finish();
    assert_eq!(f.circuit.check(&f.witness, &no_public()), Ok(()));
    for (&v, &e) in packed.iter().zip(&expected) {
        assert_eq!(f.words[v as usize], K(e));
    }
}

/// The compiler's constants are zeros and ones (`docs/recursion.md`: no setup constant `κ`): `fresh` refuses
/// any other word, which the compiler packs from ones.
#[test]
#[should_panic(expected = "a fresh constant is 0 or 1")]
fn fresh_makes_no_setup_constant() {
    let mut b = Builder::new(LOG_WIDTH);
    let mut consts = super::keccak::Constants::new();
    consts.fresh(&mut b, K(0));
    consts.fresh(&mut b, K(1));
    consts.fresh(&mut b, K(5));
}

/// A region with a constant formula is not padded (its padding rows would push constants no pull takes): three rows
/// of the `one` region, which `Constants::close` would have filled to four, are refused.
#[test]
#[should_panic(expected = "has a constant formula")]
fn a_constant_region_is_not_padded() {
    let mut b = Builder::new(LOG_WIDTH);
    let w = b.width();
    let region = b.region("one", (0..w).map(|_| super::keccak::one()).collect());
    for _ in 0..3 {
        let row = b.row(region);
        for role in 0..w {
            b.produce(row, role);
        }
    }
    b.finish();
}

#[test]
fn sponges_on_random_inputs() {
    sponges_random(LOG_WIDTH);
}

/// S32's template (`keccak32`, rows of 32, one row a slice: `docs/recursion.md`) on [`sponges_random`]'s cases.
#[test]
fn s32_sponges_on_random_inputs() {
    sponges_random(5);
}

/// S32's rows a permutation: 64 θ rows and `23 · 64` slice rows; a digest's last round 13 `chi` rows (plane 0's 64
/// plane-rows, five a row), a whole state's 64. So 49,152 + 416 positions a digest's permutation.
#[test]
fn s32_rows_a_permutation() {
    let perms = 4;
    let messages: Vec<(Vec<u8>, usize)> = (0..perms).map(|k| (vec![k as u8; 100], 5)).collect();
    let (f, _) = sponge_bytes(5, CHAIN_DOMAIN, &messages, None);
    let rows = |name: &str| f.stats.rows.get(name).copied().unwrap_or(0);
    assert_eq!(rows("keccak32/theta"), 64 * perms);
    assert_eq!(rows("keccak32/slice"), 23 * 64 * perms);
    assert_eq!(rows("keccak32/chi"), 13 * perms);
    assert_eq!(32 * (24 * 64 + 13), 49_568);
    println!("{:?} const rows {}", f.stats.positions_used, rows("const"));
}

/// D8t's rows a permutation (`keccak8`, `docs/recursion.md`): 320 Θ rows and 320 Χ rows a round, 7,680 each; a
/// digest's last round makes plane 0's 64 Χ rows alone, its 256 other D values in 64 `d` rows. So 15,360 rows, 122,880
/// positions a whole permutation; a digest's 121,344.
#[test]
fn d8_rows_a_permutation() {
    let perms = 4;
    let messages: Vec<(Vec<u8>, usize)> = (0..perms).map(|k| (vec![k as u8; 100], 5)).collect();
    let (f, _) = sponge_bytes(3, CHAIN_DOMAIN, &messages, None);
    let rows = |name: &str| f.stats.rows.get(name).copied().unwrap_or(0);
    assert_eq!(rows("keccak8/theta"), 7680 * perms);
    assert_eq!(rows("keccak8/chi"), (7680 - 256) * perms);
    assert_eq!(rows("keccak8/d"), 64 * perms);
    assert_eq!(8 * (7680 + 7680), 122_880);
    assert_eq!(8 * (7680 + 7680 - 256 + 64), 121_344);
    // The constants (padding, the first block's capacity) are in the Θ rows' spare role: no rows of their own.
    assert_eq!(rows("const"), 0);
    println!("{:?}", f.stats);
}

/// SHAKE256-320 in the circuit against an independent SHAKE256 (Python's `hashlib.shake_256(m).digest(40)`) of
/// `m = (i mod 251)_i`, at the padding's cases: `0x1F … 0x80` in one block, `0x9F` (135, 271 bytes), the padding alone
/// in a new block (136, 272 bytes), and a tagged claim's length at 27 variables (770 bytes).
#[test]
fn shake320_known_answers() {
    #[rustfmt::skip]
    let known: [(usize, &str); 11] = [
        (0, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200"),
        (1, "b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821"),
        (32, "69f07c8840ce80024db30939882c3d5bbc9c98b3e31e4513ebd2ca9b4503cdd3c9c90742452c7173"),
        (134, "391d31c757ba04f9ba9eb6b9293e297f09d07e52b6b66eb6d6c62837ed76e55e1978aa9a26c9dedd"),
        (135, "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098"),
        (136, "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48"),
        (137, "01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcbe42130c36f354025"),
        (271, "946985982420b82481721a498ef0c8668d553177fd0da17bc67db9d2034d12ea378e76e66dfe75ec"),
        (272, "e3299fa992163e7ffc875aff708dac93d2157e9b4ccaa2a13ba1ca4ef0b40f29a8922462cee97394"),
        (273, "3bf949e3523de3b5a8cb9e105ae817050987d0f31655722fa601e460d60c5dda489a05902b8fc332"),
        (770, "e7666764fe125d1bfc210ea1a4ab5ba1545176cafcf840341c9598168ecf25426f5742d838c03c36"),
    ];
    let cases: Vec<(Vec<u8>, usize)> = known
        .iter()
        .map(|&(len, _)| ((0..len).map(|i| (i % 251) as u8).collect(), 5))
        .collect();
    for log_width in [LOG_WIDTH, 5] {
        let (_, outs) = sponge_bytes(log_width, SHAKE_PAD, &cases, None);
        for (&(len, hex), out) in known.iter().zip(&outs) {
            let want: Vec<u8> = (0..40)
                .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
                .collect();
            assert_eq!(out[..], want[..], "SHAKE256-320 of {len} bytes, rows of 2^{log_width}");
        }
    }
}

/// SHAKE256-320 (`Sponge::shake256_lanes` at 5 lanes) on every message length `0 ..= 420` bytes, around the 4-, 5- and
/// 6-block boundaries and at π1's tagged claims' lengths (`122 + 24n` bytes), the bits of several kinds (a copy in the
/// first block; after it, a fused bit, a plain bit through an XOR unit, or a constant): the outputs are
/// `pcs_claim::lean_pcs::shake256_320`'s.
#[test]
fn shake320_at_all_lengths() {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut lens: Vec<usize> = (0..=420).collect();
    lens.extend(540..=548);
    lens.extend(676..=684);
    lens.extend([674, 746, 770, 794, 810, 815, 816, 817, 858]);
    for batch in lens.chunks(40) {
        let cases = random_cases(&mut seed, &batch.iter().map(|&len| (len, 5)).collect::<Vec<_>>());
        let (_, outs) = sponge_bytes(LOG_WIDTH, SHAKE_PAD, &cases, Some(&mut seed));
        for ((m, _), out) in cases.iter().zip(&outs) {
            assert_eq!(
                out[..],
                pcs_claim::lean_pcs::shake256_320(m),
                "SHAKE256-320 of {} bytes",
                m.len()
            );
        }
    }
}
