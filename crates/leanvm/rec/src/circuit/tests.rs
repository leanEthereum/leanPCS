// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The templates on random inputs: every pull equals its push, and the results are the reference's, in rows of 8 (D8t,
//! the compiler's [`LOG_WIDTH`]).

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
    }
}

/// Hash `messages` by the chain's SHAKE256 with free bits in rows of `2^log_width`; returns the finished layout and
/// each 40-byte state's values.
fn hash_all(messages: &[Vec<u8>], log_width: u8) -> (Finished, Vec<Vec<Value>>) {
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut digests = Vec::new();
    for m in messages {
        let bits: Vec<Bit> = m
            .iter()
            .flat_map(|byte| (0..8).map(move |j| byte >> j & 1 == 1))
            .map(|bit| Bit::V(bools.bit_and_copy(&mut b, bit).1))
            .collect();
        digests.push(sponge.chain_lanes(&mut b, &bits, 5));
    }
    // The `one` region's rows to a power of two (`Constants::close`).
    sponge.constants.close(&mut b);
    (b.finish(), digests)
}

fn digest_bytes(f: &Finished, digest: &[Value]) -> [u8; 40] {
    let mut out = [0u8; 40];
    for (i, &v) in digest.iter().enumerate() {
        let w = f.words[v as usize];
        assert!(w == K(0) || w == K(1), "a digest bit is a bit");
        out[i / 8] |= (w.0 as u8) << (i % 8);
    }
    out
}

fn check_chain(log_width: u8) {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let messages: Vec<Vec<u8>> = [0usize, 1, 32, 80, 135, 136, 137, 271, 300]
        .iter()
        .map(|&len| (0..len).map(|_| xorshift(&mut seed) as u8).collect())
        .collect();
    let (f, digests) = hash_all(&messages, log_width);
    assert_eq!(
        f.circuit.check(&f.witness, &no_public()),
        Ok(()),
        "every pull equals its push"
    );
    for (m, d) in messages.iter().zip(&digests) {
        let rate = leanvm_statement::transcript::chain_rate(&[&m[..]]);
        assert_eq!(digest_bytes(&f, d)[..], rate[..40], "the state of {} bytes", m.len());
    }
    println!("{:?}", f.stats);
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
fn chain_on_random_inputs() {
    check_chain(LOG_WIDTH);
}

/// S32's template (`keccak32`, rows of 32, one row a slice: `docs/recursion.md`): the chain's state,
/// the rate lanes and SHAKE256-320 on random inputs, the circuit holding and every wired change caught.
#[test]
fn s32_keccak_on_random_inputs() {
    check_chain(5);
    rate_lanes(5);
    shake320_random(5);
}

/// S32's rows a permutation: 64 θ rows and `23 · 64` slice rows; a digest's last round 13 `chi` rows (plane 0's 64
/// plane-rows, five a row), a whole state's 64. So 49,152 + 416 positions a digest's permutation.
#[test]
fn s32_rows_a_permutation() {
    let perms = 4;
    let messages: Vec<Vec<u8>> = (0..perms).map(|k| vec![k as u8; 100]).collect();
    let (f, _) = hash_all(&messages, 5);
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
    let messages: Vec<Vec<u8>> = (0..perms).map(|k| vec![k as u8; 100]).collect();
    let (f, _) = hash_all(&messages, 3);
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

/// The chain's rate lanes (π1-rec4's wide draws, `transcript::chain_rate`, the deployed `Sponge::chain_lanes`): a
/// last round of 1, 3 or 4 planes (5, 14 or 17 lanes read), on one- and several-block messages, against the native
/// sponge; the circuit holds, and every wired change is caught.
#[test]
fn rate_lanes_on_random_inputs() {
    rate_lanes(LOG_WIDTH);
}

fn rate_lanes(log_width: u8) {
    let mut seed = 0x51ed_270b_27d1_a5a5u64;
    let cases: Vec<(Vec<u8>, usize)> = [(80usize, 14usize), (100, 17), (200, 14), (300, 17), (32, 5)]
        .iter()
        .map(|&(len, lanes)| ((0..len).map(|_| xorshift(&mut seed) as u8).collect(), lanes))
        .collect();
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut outs = Vec::new();
    for (m, lanes) in &cases {
        let bits: Vec<Bit> = m
            .iter()
            .flat_map(|byte| (0..8).map(move |j| byte >> j & 1 == 1))
            .map(|bit| Bit::V(bools.bit_and_copy(&mut b, bit).1))
            .collect();
        outs.push(sponge.chain_lanes(&mut b, &bits, *lanes));
    }
    let unmade = sponge.planes_unmade;
    sponge.constants.close(&mut b);
    let f = b.finish();
    assert_eq!(
        f.circuit.check(&f.witness, &no_public()),
        Ok(()),
        "every pull equals its push"
    );
    for ((m, lanes), out) in cases.iter().zip(&outs) {
        let rate = leanvm_statement::transcript::chain_rate(&[&m[..]]);
        let mut bytes = vec![0u8; 8 * lanes];
        for (i, &v) in out.iter().enumerate() {
            let w = f.words[v as usize];
            assert!(w == K(0) || w == K(1), "a rate bit is a bit");
            bytes[i / 8] |= (w.0 as u8) << (i % 8);
        }
        assert_eq!(bytes[..], rate[..8 * lanes], "{} bytes, {lanes} lanes", m.len());
    }
    // Planes unmade in the last blocks: 14 lanes 2 (twice), 17 lanes 1 (twice), 5 lanes 4; a later block's none.
    assert_eq!(unmade, 2 + 1 + 2 + 1 + 4);
    let wired: Vec<usize> = (0..f.stats.positions_used)
        .filter(|&i| f.circuit.sigma[i] as usize != i)
        .collect();
    for k in 0..20 {
        let mut w = f.witness.clone();
        let i = wired[(xorshift(&mut seed) as usize) % wired.len()];
        w[i] = w[i] + K(1 + k);
        assert!(f.circuit.check(&w, &no_public()).is_err(), "a change at {i} is caught");
    }
}

/// SHAKE256-320 (`Sponge::shake256_320`, the claims' `h40` of their tagged encodings) on messages of every block case
/// (shorter than a block, a block's last byte holding `0x9F`, the padding alone in a new block, several blocks), the
/// later blocks' bits XORed at their own slots as the compiler makes them: the circuit holds, the outputs are
/// `pcs_claim::lean_pcs::shake256_320`'s, and changed words at wired positions are caught.
#[test]
fn shake320_on_random_inputs() {
    shake320_random(LOG_WIDTH);
}

/// The bits of `m`: a copy in the first block (it ends at the permutation's input slot); after it, a fused bit, or (with
/// `mixed`) also a plain bit through an XOR unit or a constant.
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

fn output_bytes(f: &Finished, out: &[Value]) -> [u8; 40] {
    let mut got = [0u8; 40];
    for (i, &v) in out.iter().enumerate() {
        let w = f.words[v as usize];
        assert!(w == K(0) || w == K(1), "an output bit is a bit");
        got[i / 8] |= (w.0 as u8) << (i % 8);
    }
    got
}

fn shake320_random(log_width: u8) {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let lens = [0usize, 90, 134, 135, 136, 271, 272, 674, 746, 770, 794];
    let messages: Vec<Vec<u8>> = lens
        .iter()
        .map(|&len| (0..len).map(|_| xorshift(&mut seed) as u8).collect())
        .collect();
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut outs = Vec::new();
    let perms = sponge.permutations;
    for m in &messages {
        let bits = message_bits(&mut b, &mut sponge, &mut bools, m, None);
        outs.push(sponge.shake256_320(&mut b, &bits));
    }
    let blocks: usize = lens.iter().map(|len| len / 136 + 1).sum();
    assert_eq!(sponge.permutations - perms, blocks, "one permutation a block");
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
    for (m, out) in messages.iter().zip(&outs) {
        assert_eq!(
            output_bytes(&f, out),
            pcs_claim::lean_pcs::shake256_320(m),
            "SHAKE256-320 of {} bytes",
            m.len()
        );
    }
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
    for log_width in [LOG_WIDTH, 5] {
        let mut b = Builder::new(log_width);
        let mut sponge = Sponge::new(&mut b);
        let mut bools = Bools::new(&mut b);
        let mut outs = Vec::new();
        for &(len, _) in &known {
            let m: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
            let bits = message_bits(&mut b, &mut sponge, &mut bools, &m, None);
            outs.push(sponge.shake256_320(&mut b, &bits));
        }
        assert_eq!(sponge.close_fused(&mut b), 0);
        let f = b.finish();
        assert_eq!(f.circuit.check(&f.witness, &no_public()), Ok(()));
        for (&(len, hex), out) in known.iter().zip(&outs) {
            let want: Vec<u8> = (0..40)
                .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
                .collect();
            assert_eq!(
                output_bytes(&f, out)[..],
                want[..],
                "SHAKE256-320 of {len} bytes, rows of 2^{log_width}"
            );
        }
    }
}

/// `Sponge::shake256_320` on every message length `0 ..= 420` bytes, around the 4-, 5- and 6-block boundaries and at
/// π1's tagged claims' lengths (`122 + 24n` bytes), the bits of several kinds (a copy in the first block; after it, a
/// fused bit, a plain bit through an XOR unit, or a constant): the circuit holds and the outputs are
/// `pcs_claim::lean_pcs::shake256_320`'s.
#[test]
fn shake320_at_all_lengths() {
    shake320_lengths(LOG_WIDTH);
}

fn shake320_lengths(log_width: u8) {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut lens: Vec<usize> = (0..=420).collect();
    lens.extend(540..=548);
    lens.extend(676..=684);
    lens.extend([674, 746, 770, 794, 810, 815, 816, 817, 858]);
    let mut checked = 0;
    for batch in lens.chunks(40) {
        let messages: Vec<Vec<u8>> = batch
            .iter()
            .map(|&len| (0..len).map(|_| xorshift(&mut seed) as u8).collect())
            .collect();
        let mut b = Builder::new(log_width);
        let mut sponge = Sponge::new(&mut b);
        let mut bools = Bools::new(&mut b);
        let mut outs = Vec::new();
        for m in &messages {
            let bits = message_bits(&mut b, &mut sponge, &mut bools, m, Some(&mut seed));
            outs.push(sponge.shake256_320(&mut b, &bits));
        }
        assert_eq!(sponge.close_fused(&mut b), 0);
        let f = b.finish();
        assert_eq!(
            f.circuit.check(&f.witness, &no_public()),
            Ok(()),
            "every pull equals its push"
        );
        for (m, out) in messages.iter().zip(&outs) {
            assert_eq!(
                output_bytes(&f, out),
                pcs_claim::lean_pcs::shake256_320(m),
                "SHAKE256-320 of {} bytes",
                m.len()
            );
            checked += 1;
        }
    }
    println!("SHAKE256-320 agrees on {checked} lengths, rows of 2^{log_width}");
}
