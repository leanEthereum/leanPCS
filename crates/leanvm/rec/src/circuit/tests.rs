// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The templates on random inputs: every pull equals its push, and the results are the reference's, in rows of 8 (D8t,
//! the compiler's [`LOG_WIDTH`]).

use leanvm_statement::field::K;
use leanvm_statement::transcript::keccak256;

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

/// Hash `messages` with free bits in rows of `2^log_width`; returns the finished layout and each digest's values.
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
        digests.push(sponge.keccak256(&mut b, &bits));
    }
    // The `one` region's rows to a power of two (`Constants::close`).
    sponge.constants.close(&mut b);
    (b.finish(), digests)
}

fn digest_bytes(f: &Finished, digest: &[Value]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &v) in digest.iter().enumerate() {
        let w = f.words[v as usize];
        assert!(w == K(0) || w == K(1), "a digest bit is a bit");
        out[i / 8] |= (w.0 as u8) << (i % 8);
    }
    out
}

fn check_keccak(log_width: u8) {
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
        assert_eq!(digest_bytes(&f, d), keccak256(m), "the digest of {} bytes", m.len());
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

/// The compiler's constants are zeros and ones (`docs/night/rgas2.md`: no setup constant `κ`): `fresh` refuses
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
fn keccak256_on_random_inputs() {
    check_keccak(LOG_WIDTH);
}

/// S32's template (`keccak32`, rows of 32, one row a slice: `docs/night/s32gas.md`): Keccak-256,
/// the rate lanes and `K320` on random inputs, the circuit holding and every wired change caught.
#[test]
fn s32_keccak_on_random_inputs() {
    check_keccak(5);
    rate_lanes(5);
    k320_random(5);
}

/// S16's template (`keccak16`, rows of 16, four rows a slice: `docs/night/s16.md`): Keccak-256, the rate lanes and
/// `K320` on random inputs, the circuit holding and every wired change caught.
#[test]
fn s16_keccak_on_random_inputs() {
    check_keccak(4);
    rate_lanes(4);
    k320_random(4);
}

/// S16's rows a permutation: `4 · 64` θ rows (two `theta_a`, one `theta_b`, one `c` a slice), `23 · 64` slices of two
/// `a`, one `b` and one `c` rows; a digest's last round 32 `chi` rows (plane 0's 64 plane-rows, two a row). So 98,304 +
/// 512 positions a digest's permutation; no constant has a row of its own.
#[test]
fn s16_rows_a_permutation() {
    let perms = 4;
    let messages: Vec<Vec<u8>> = (0..perms).map(|k| vec![k as u8; 100]).collect();
    let (f, _) = hash_all(&messages, 4);
    let rows = |name: &str| f.stats.rows.get(name).copied().unwrap_or(0);
    assert_eq!(rows("keccak16/theta_a"), 2 * 64 * perms);
    assert_eq!(rows("keccak16/theta_b"), 64 * perms);
    assert_eq!(rows("keccak16/a"), 2 * 23 * 64 * perms);
    assert_eq!(rows("keccak16/b"), 23 * 64 * perms);
    assert_eq!(rows("keccak16/c"), 24 * 64 * perms);
    assert_eq!(rows("keccak16/chi"), 32 * perms);
    assert_eq!(rows("const"), 0);
    assert_eq!(16 * (24 * 64 * 4 + 32), 98_816);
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

/// D8t's rows a permutation (`keccak8`, `docs/night/rd8t.md`): 320 Θ rows and 320 Χ rows a round, 7,680 each; a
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

/// The sponge's rate lanes (π1-rec4's wide draws, `transcript::keccak256_rate`): a last round of 3 or 4 planes (13 or
/// 16 lanes read) and a whole one (17: all planes), on one- and several-block messages, against the native sponge;
/// the circuit holds, and every wired change is caught.
#[test]
fn rate_lanes_on_random_inputs() {
    rate_lanes(LOG_WIDTH);
}

fn rate_lanes(log_width: u8) {
    let mut seed = 0x51ed_270b_27d1_a5a5u64;
    let cases: Vec<(Vec<u8>, usize)> = [(80usize, 13usize), (100, 16), (200, 16), (300, 17), (32, 4)]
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
        outs.push(sponge.keccak256_lanes(&mut b, &bits, *lanes));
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
        let rate = leanvm_statement::transcript::keccak256_rate(m);
        let mut bytes = vec![0u8; 8 * lanes];
        for (i, &v) in out.iter().enumerate() {
            let w = f.words[v as usize];
            assert!(w == K(0) || w == K(1), "a rate bit is a bit");
            bytes[i / 8] |= (w.0 as u8) << (i % 8);
        }
        assert_eq!(bytes[..], rate[..8 * lanes], "{} bytes, {lanes} lanes", m.len());
    }
    // Planes unmade in the last blocks: 13 lanes 2, 16 lanes 1 (twice), 17 lanes 1, 4 lanes 4; a later block's none.
    assert_eq!(unmade, 2 + 1 + 1 + 1 + 4);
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

/// `K320` (`Sponge::k320`, the frame payload of a leanPCS claim) on messages of every block case (shorter than a block,
/// a block's last bytes holding the suffix and padding, the suffix alone in a new block, several blocks), the later
/// blocks' bits XORed at their own slots as the compiler makes them: the circuit holds, the payloads are
/// `pcs_claim::lean_pcs::k320`'s, and changed words at wired positions are caught.
#[test]
fn k320_on_random_inputs() {
    k320_random(LOG_WIDTH);
}

fn k320_random(log_width: u8) {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let lens = [0usize, 90, 134, 135, 136, 271, 642, 714, 738, 762];
    let messages: Vec<Vec<u8>> = lens
        .iter()
        .map(|&len| (0..len).map(|_| xorshift(&mut seed) as u8).collect())
        .collect();
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut bools = Bools::new(&mut b);
    let mut copies = super::units::Copies::new(&mut b);
    let mut payloads = Vec::new();
    for m in &messages {
        let bits: Vec<Bit> = m
            .iter()
            .flat_map(|byte| (0..8).map(move |j| byte >> j & 1 == 1))
            .enumerate()
            .map(|(i, bit)| {
                Bit::V(if i < super::keccak::RATE_BITS {
                    bools.bit_and_copy(&mut b, bit).1
                } else {
                    let (v, slot) = bools.bit_fused(&mut b, bit);
                    sponge.fused.insert(v, slot);
                    v
                })
            })
            .collect();
        payloads.push(sponge.k320(&mut b, &mut copies, &bits));
    }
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
    for (m, p) in messages.iter().zip(&payloads) {
        let mut got = [0u8; 40];
        for (i, &v) in p.iter().enumerate() {
            let w = f.words[v as usize];
            assert!(w == K(0) || w == K(1), "a payload bit is a bit");
            got[i / 8] |= (w.0 as u8) << (i % 8);
        }
        assert_eq!(got, pcs_claim::lean_pcs::k320(m), "K320 of {} bytes", m.len());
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

/// `Sponge::k320` (from the adversarial review of the leanPCS switch) on every message length `0 ..= 420` bytes, around
/// the 5- and 6-block boundaries and at π1's claims' lengths (`90 + 24n` bytes), the bits of several kinds (a copy in
/// the first block; after it, a fused bit, a plain bit through an XOR unit, or a constant): the circuit holds and the
/// payloads are `pcs_claim::lean_pcs::k320`'s.
#[test]
fn k320_at_all_lengths() {
    k320_lengths(LOG_WIDTH);
}

fn k320_lengths(log_width: u8) {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut lens: Vec<usize> = (0..=420).collect();
    lens.extend(540..=548);
    lens.extend(676..=684);
    lens.extend([738, 714, 642, 762, 810, 815, 816, 817, 858]);
    let mut checked = 0;
    for batch in lens.chunks(40) {
        let messages: Vec<Vec<u8>> = batch
            .iter()
            .map(|&len| (0..len).map(|_| xorshift(&mut seed) as u8).collect())
            .collect();
        let mut b = Builder::new(log_width);
        let mut sponge = Sponge::new(&mut b);
        let mut bools = Bools::new(&mut b);
        let mut copies = super::units::Copies::new(&mut b);
        let mut payloads = Vec::new();
        for m in &messages {
            let bits: Vec<Bit> = m
                .iter()
                .flat_map(|byte| (0..8).map(move |j| byte >> j & 1 == 1))
                .enumerate()
                .map(|(i, bit)| {
                    if i < super::keccak::RATE_BITS {
                        Bit::V(bools.bit_and_copy(&mut b, bit).1)
                    } else {
                        match xorshift(&mut seed) % 4 {
                            0 => Bit::V(bools.bit(&mut b, bit)),
                            1 => {
                                if bit {
                                    Bit::One
                                } else {
                                    Bit::Zero
                                }
                            }
                            _ => {
                                let (v, slot) = bools.bit_fused(&mut b, bit);
                                sponge.fused.insert(v, slot);
                                Bit::V(v)
                            }
                        }
                    }
                })
                .collect();
            payloads.push(sponge.k320(&mut b, &mut copies, &bits));
        }
        assert_eq!(sponge.close_fused(&mut b), 0);
        let f = b.finish();
        assert_eq!(
            f.circuit.check(&f.witness, &no_public()),
            Ok(()),
            "every pull equals its push"
        );
        for (m, p) in messages.iter().zip(&payloads) {
            let mut got = [0u8; 40];
            for (i, &v) in p.iter().enumerate() {
                let w = f.words[v as usize];
                assert!(w == K(0) || w == K(1));
                got[i / 8] |= (w.0 as u8) << (i % 8);
            }
            assert_eq!(got, pcs_claim::lean_pcs::k320(m), "K320 of {} bytes", m.len());
            checked += 1;
        }
    }
    println!("K320 agrees on {checked} lengths, rows of 2^{log_width}");
}
