// New in this repository: adversarial and differential tests of the zerocheck's skipping of copied blocks
// (`flock::zerocheck::multilinear::Dedup`, `flock::keccak::block_dedup`; docs/night/pi1speed.md §1), written for its
// review. MIT OR Apache-2.0; see AGENTS.md.
//! The zerocheck with copied blocks skipped against the zerocheck without, message by message:
//!
//! - `canonical_merges_only_equal_tasks`: `Dedup::canonical` and `Dedup::weights` against a byte comparison, at every
//!   ratio of task to block and at lengths that do not fit;
//! - `keccak_patterns`: valid Keccak-f witnesses (all blocks equal, none, one block, interleaved copies, near-copies
//!   of the padding block in one input bit at the first and last blocks and across task boundaries, the same blocks
//!   in other orders): the same transcript at skips 3 to 6 and both eq points, by the production entry too, with `a`
//!   and `b` stored or derived, and the claims are the witnesses' evaluations (what the lincheck then checks);
//! - `keccak_large`: 512 blocks, where a round-1 task covers four blocks;
//! - `random_witnesses`: random `a`, `b`, `c` (no R1CS) whose equal blocks are found by comparing bytes, at block
//!   sizes below, at and above every pass's task;
//! - `invalid_witness_diverges_and_is_not_accepted`: a block that has an earlier block's input lanes but other bits
//!   (not a valid witness): the transcript is a mix of two witnesses' passes (or the honest witness's), and its
//!   claims are not the committed witness's evaluations.
//!
//! Each test prints a digest of its transcripts (`--nocapture`), to compare builds (AVX-512, AVX2 with GFNI, neither).
//!
//! `cargo test --release -p flock --test dedup_adversarial -- --nocapture`

use flock::keccak::{
    K_LOG, KeccakSetup, LANES, USEFUL_BITS, WORDS, block_dedup, derive_ab, generate_witness_with_ab_packed,
    generate_witness_z, t_word,
};
use flock::lagrange::lagrange_weights_naive;
use flock::transcript::Transcript;
use flock::zerocheck::multilinear::{Dedup, PackedWitness};
use flock::zerocheck::skip::{EqPoint, prove_skip_bits};
use flock::zerocheck::{PaddingSpec, ZerocheckClaim};
use primitives::field::F192;

/// A transcript that records what is sent; its challenges depend on everything sent before.
struct Rec {
    s: [u64; 4],
    log: Vec<F192>,
}

impl Rec {
    fn new() -> Self {
        Self {
            s: [0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344, 0xA409_3822_299F_31D0, 0x082E_FA98_EC4E_6C89],
            log: Vec::new(),
        }
    }

    /// xoshiro256**'s step.
    fn next(&mut self) -> u64 {
        let s = &mut self.s;
        let out = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(45);
        out
    }
}

impl Transcript for Rec {
    fn add_scalar(&mut self, x: F192) {
        self.log.push(x);
        for (i, limb) in [x.c0, x.c1, x.c2].into_iter().enumerate() {
            self.s[i] ^= limb.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            self.s[3] = self.s[3].wrapping_add(limb.rotate_left(17) ^ 0xD1B5_4A32_D192_ED03);
            self.next();
        }
    }

    fn sample(&mut self) -> F192 {
        F192::new(self.next(), self.next(), self.next())
    }
}

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        let x = self.0;
        (x ^ x >> 29).wrapping_mul(0xBF58_476D_1CE4_E5B9) ^ x >> 32
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn bytes_of(words: &[u64]) -> &[u8] {
    // SAFETY: `u64` has no padding and `u8`'s alignment divides its own.
    unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), 8 * words.len()) }
}

type Run = (ZerocheckClaim, Vec<F192>);

fn run(bits: PackedWitness<'_>, m: usize, k: usize, eq: EqPoint, padding: &PaddingSpec) -> Run {
    let mut t = Rec::new();
    let claim = prove_skip_bits(bits, m, k, eq, padding, &mut t);
    (claim, t.log)
}

fn digest(d: &mut u64, run: &Run) {
    for x in &run.1 {
        for limb in [x.c0, x.c1, x.c2] {
            *d = (*d ^ limb).wrapping_mul(0x0000_0100_0000_01B3).rotate_left(29);
        }
    }
}

const KECCAK_PADDING: PaddingSpec = PaddingSpec {
    k_log: K_LOG,
    useful_bits_per_block: USEFUL_BITS,
};

/// The multilinear of the packed bits `bytes` at `(z, χ)`: `Σ_row eq(χ, row) Σ_s L_s(z) bit(2^k row + s)`.
fn evaluate(bytes: &[u8], k: usize, lagrange: &[F192], eq: &[F192]) -> F192 {
    let row_bytes = (1usize << k) / 8;
    assert_eq!(bytes.len(), row_bytes * eq.len());
    let mut acc = F192::ZERO;
    for (row, e) in bytes.chunks_exact(row_bytes).zip(eq) {
        let mut v = F192::ZERO;
        for (j, &byte) in row.iter().enumerate() {
            let mut b = byte;
            while b != 0 {
                v += lagrange[8 * j + b.trailing_zeros() as usize];
                b &= b - 1;
            }
        }
        if v != F192::ZERO {
            acc += *e * v;
        }
    }
    acc
}

/// `(â, b̂, ĉ)` of the witnesses at the claim's point.
fn evaluations(a: &[u8], b: &[u8], c: &[u8], k: usize, claim: &ZerocheckClaim) -> [F192; 3] {
    let lagrange = lagrange_weights_naive(k, claim.z);
    let eq = primitives::multilinear::eq_table(&claim.mlv_challenges);
    [a, b, c].map(|w| evaluate(w, k, &lagrange, &eq))
}

fn input(seed: u64) -> [u64; LANES] {
    let mut rng = Lcg(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x1234_5678);
    std::array::from_fn(|_| rng.next())
}

/// The padding block's input (`generate_witness_z`'s) with one bit set.
fn near_padding(lane: usize, bit: u32) -> [u64; LANES] {
    let mut x = [0u64; LANES];
    x[lane] = 1 << bit;
    x
}

/// `Dedup::canonical` merges a task only into an earlier task of the same bytes, at every ratio of task to block; its
/// weights are `eq_hi`'s, moved; lengths that do not fit merge nothing.
#[test]
fn canonical_merges_only_equal_tasks() {
    let mut rng = Lcg(7);
    for block_log in 0..=6usize {
        for blocks_log in 0..=7usize {
            for pool in [1usize, 2, 3, 1 << blocks_log] {
                let (block_bytes, n) = (1usize << block_log, 1usize << blocks_log);
                // Block `i`'s bytes are its pool member's: distinct members differ in every byte.
                let member: Vec<usize> = (0..n).map(|_| rng.below(pool)).collect();
                let mut first = std::collections::HashMap::new();
                let rep: Vec<u32> = member.iter().enumerate().map(|(i, m)| *first.entry(*m).or_insert(i as u32)).collect();
                let bytes: Vec<u8> = member
                    .iter()
                    .flat_map(|&m| (0..block_bytes).map(move |j| (m * 131 + j * 7 + 1) as u8))
                    .collect();
                // With a pool of at most 3 and offsets below 64, `(m, j) -> byte` is injective in `m` at each `j`.
                let dedup = Dedup::new(block_bytes, rep.clone());
                assert_eq!(dedup.copies(), n - first.len());
                let total = block_bytes * n;
                for task_log in 0..=(block_log + blocks_log) {
                    let task_bytes = 1usize << task_log;
                    let tasks = total / task_bytes;
                    let canonical = dedup.canonical(tasks, task_bytes);
                    assert_eq!(canonical.len(), tasks);
                    let task = |hi: usize| &bytes[hi * task_bytes..(hi + 1) * task_bytes];
                    for hi in 0..tasks {
                        let c = canonical[hi] as usize;
                        assert!(c <= hi && canonical[c] as usize == c, "a first copy");
                        if pool <= 3 {
                            assert_eq!(task(c), task(hi), "merged tasks have the same bytes");
                            // And it is the first such task: nothing equal is left unmerged.
                            let first_equal = (0..=hi).find(|&x| task(x) == task(hi)).expect("itself");
                            assert_eq!(c, first_equal, "block {block_bytes} × {n}, task {task_bytes}, task {hi}");
                        } else {
                            // Blocks all distinct (by `rep`), whatever their bytes: nothing merges.
                            let distinct = (0..n).all(|i| rep[i] as usize == i);
                            assert!(!distinct || c == hi);
                        }
                    }
                    let eq_hi: Vec<F192> = (0..tasks).map(|_| F192::new(rng.next(), rng.next(), rng.next())).collect();
                    let w = dedup.weights(&eq_hi, task_bytes);
                    for hi in 0..tasks {
                        let sum = (0..tasks)
                            .filter(|&x| canonical[x] as usize == hi)
                            .fold(F192::ZERO, |acc, x| acc + eq_hi[x]);
                        assert_eq!(w[hi], sum);
                    }
                    // Lengths that do not fit, and task sizes that are not powers of two: the identity.
                    for (t, tb) in [(tasks + 1, task_bytes), (tasks, 2 * task_bytes), (tasks * 2, task_bytes), (total / 3, 3)] {
                        if t == 0 || t * tb == total && tb.is_power_of_two() {
                            continue;
                        }
                        assert!(dedup.canonical(t, tb).iter().enumerate().all(|(i, &c)| c as usize == i));
                    }
                }
            }
        }
    }
}

/// One witness's runs: without the skipping, with it (`a`, `b` derived, and stored), and by the production entry (derived and
/// stored): one transcript and one claim; the claim is the witnesses' evaluations at its point.
fn check_keccak(name: &str, inputs: &[[u64; LANES]], n_blocks_log: usize, skips: &[usize], d: &mut u64) {
    let m = K_LOG + n_blocks_log;
    let (z, a, b) = generate_witness_with_ab_packed(inputs, n_blocks_log);
    assert_eq!(z, generate_witness_z(inputs, n_blocks_log));
    let dedup = block_dedup(&z);
    // `block_dedup` is the comparison of whole blocks.
    let blocks: Vec<&[u64]> = z.chunks_exact(WORDS).collect();
    let mut first: std::collections::HashMap<&[u64], usize> = std::collections::HashMap::new();
    let copies = blocks.iter().enumerate().filter(|&(i, b)| *first.entry(*b).or_insert(i) != i).count();
    assert_eq!(dedup.copies(), copies, "{name}: the copies are the blocks of equal bytes");
    let identity = Dedup::new(8 * WORDS, (0..blocks.len() as u32).collect());
    let (zb, ab, bb) = (bytes_of(&z), bytes_of(&a), bytes_of(&b));
    for &k in skips {
        for eq in [EqPoint::Sampled, EqPoint::Squares] {
            let derived = PackedWitness::derived(zb, derive_ab);
            let stored = PackedWitness::stored(ab, bb, zb);
            let plain = run(derived, m, k, eq, &KECCAK_PADDING);
            let what = format!("{name}, skip {k}, {eq:?}");
            assert_eq!(plain, run(stored, m, k, eq, &KECCAK_PADDING), "{what}: stored, plain");
            assert_eq!(plain, run(derived.with_dedup(&dedup), m, k, eq, &KECCAK_PADDING), "{what}: derived, skipped");
            assert_eq!(plain, run(stored.with_dedup(&dedup), m, k, eq, &KECCAK_PADDING), "{what}: stored, skipped");
            assert_eq!(plain, run(derived.with_dedup(&identity), m, k, eq, &KECCAK_PADDING), "{what}: no copies");
            if inputs.len().next_power_of_two() == 1 << n_blocks_log {
                let setup = KeccakSetup::new(inputs.len().max(1));
                assert_eq!(setup.m(), m);
                for (a, b) in [(&[][..], &[][..]), (&a[..], &b[..])] {
                    let mut t = Rec::new();
                    let claim = setup.prove_zerocheck_skip(k, eq, &z, a, b, &mut t);
                    assert_eq!(plain, (claim, t.log), "{what}: the production entry");
                }
            }
            // The verifier's last check, with the lincheck's: the claims are the committed witness's evaluations.
            let [ea, eb, ec] = evaluations(ab, bb, zb, k, &plain.0);
            assert_eq!((plain.0.a_eval, plain.0.b_eval, plain.0.c_eval), (ea, eb, ec), "{what}: the claims");
            digest(d, &plain);
        }
    }
}

#[test]
fn keccak_patterns() {
    let mut d = 0u64;
    let all = [3usize, 4, 5, 6];
    let x = |i: usize| input(i as u64 + 1);
    let zero = [0u64; LANES];
    // One block, two blocks, four.
    check_keccak("one block", &[x(0)], 0, &all, &mut d);
    check_keccak("one padding block", &[], 0, &all, &mut d);
    check_keccak("two equal", &[x(0), x(0)], 1, &all, &mut d);
    check_keccak("two distinct", &[x(0), x(1)], 1, &all, &mut d);
    check_keccak("one and its padding", &[x(0)], 1, &all, &mut d);
    check_keccak("A P P A", &[x(0), zero, zero, x(0)], 2, &all, &mut d);
    check_keccak("A B B A B A A B", &[0, 1, 1, 0, 1, 0, 0, 1].map(x), 3, &all, &mut d);
    // 64 blocks.
    let n = 64;
    check_keccak("all padding", &[], 6, &all, &mut d);
    check_keccak("all one input", &vec![x(5); n], 6, &all, &mut d);
    check_keccak("none equal", &(0..n).map(x).collect::<Vec<_>>(), 6, &all, &mut d);
    check_keccak(
        "interleaved",
        &(0..n).map(|i| if i % 2 == 0 { zero } else { x(i) }).collect::<Vec<_>>(),
        6,
        &all,
        &mut d,
    );
    check_keccak(
        "interleaved, one input",
        &(0..n).map(|i| if i % 2 == 0 { zero } else { x(9) }).collect::<Vec<_>>(),
        6,
        &all,
        &mut d,
    );
    // Near-copies of the padding block: one input bit, at the first block, the last, and on both sides of the
    // boundaries of the tasks of 4 and 8 blocks; the other blocks are the padding block.
    for (lane, bit) in [(0, 0), (24, 63), (12, 31), (16, 7)] {
        for at in [vec![0], vec![63], vec![31], vec![32], vec![3, 4], vec![7, 8], vec![0, 63], vec![15, 16, 47, 48]] {
            let mut inputs = vec![zero; n];
            for &i in &at {
                inputs[i] = near_padding(lane, bit);
            }
            check_keccak(&format!("near-copy, lane {lane} bit {bit}, blocks {at:?}"), &inputs, 6, &[3], &mut d);
        }
    }
    // Near-copies of each other, each in one bit of another lane, all distinct.
    let near: Vec<[u64; LANES]> = (0..n).map(|i| near_padding(i % LANES, (i * 7 % 64) as u32)).collect();
    check_keccak("near-copies, all distinct", &near, 6, &all, &mut d);
    // The same blocks in other orders: tasks of several blocks with the same blocks, not in the same order.
    let orders: Vec<[u64; LANES]> = [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0]
        .into_iter()
        .map(x)
        .collect();
    check_keccak("orders", &orders, 6, &all, &mut d);
    // A random pool, a few sizes of it; the generator's padding after.
    let mut rng = Lcg(99);
    for pool in [2usize, 3, 7] {
        for len in [64usize, 50, 33] {
            let inputs: Vec<[u64; LANES]> = (0..len).map(|_| x(rng.below(pool))).collect();
            check_keccak(&format!("pool of {pool}, {len} inputs"), &inputs, 6, &all, &mut d);
        }
    }
    // The first copy late: distinct blocks, the padding, then an early block again in the last task.
    let mut late: Vec<[u64; LANES]> = (0..10).map(x).collect();
    late.resize(60, zero);
    late.extend([x(3), zero, x(3), x(0)]);
    check_keccak("late copies", &late, 6, &all, &mut d);
    println!("DIGEST keccak_patterns {d:016x}");
}

/// 512 blocks: a round-1 task covers four blocks (at 128 signatures, 256), a level-4 task four, a stored task eight.
#[test]
fn keccak_large() {
    let mut d = 0u64;
    let n = 512;
    let mut rng = Lcg(5);
    let x = |i: usize| input(i as u64 + 1);
    let zero = [0u64; LANES];
    // Runs of the padding block of random lengths between runs from a pool of 3, then the generator's padding.
    let mut inputs = Vec::new();
    while inputs.len() < 400 {
        for _ in 0..rng.below(24) {
            inputs.push(zero);
        }
        for _ in 0..rng.below(6) {
            inputs.push(x(rng.below(3)));
        }
    }
    inputs.truncate(400);
    check_keccak("runs", &inputs, 9, &[3, 6], &mut d);
    // Near-copies at the tasks' boundaries.
    let mut inputs = vec![zero; n];
    for i in [0, 3, 4, 255, 256, 259, 260, 511] {
        inputs[i] = near_padding(i % LANES, (i % 64) as u32);
    }
    check_keccak("near-copies", &inputs, 9, &[3], &mut d);
    println!("DIGEST keccak_large {d:016x}");
}

/// Random `a`, `b`, `c` (no R1CS: the passes' sums do not need one) made of a few blocks repeated, the copies found by
/// comparing bytes, at block sizes below, at and above every pass's task; with and without a zero suffix in each
/// block that the passes skip as padding.
#[test]
fn random_witnesses() {
    let mut d = 0u64;
    let mut rng = Lcg(2026);
    let m = 21; // 2^18 bytes
    let len = 1usize << (m - 3);
    for block_log in [3usize, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18] {
        let block_bytes = 1usize << block_log;
        let n = len / block_bytes;
        for (pool, padded) in [(1usize, false), (2, false), (3, true), (5, false), (n.min(64), true)] {
            // A zero suffix a block (a quarter of it), declared as padding, where a block holds at least a row of 64 bits
            // a pair.
            let padded = padded && block_log >= 8;
            let padding = if padded {
                PaddingSpec {
                    k_log: block_log + 3,
                    useful_bits_per_block: 6 * block_bytes,
                }
            } else {
                PaddingSpec {
                    k_log: m,
                    useful_bits_per_block: 1 << m,
                }
            };
            let members: Vec<[Vec<u8>; 3]> = (0..pool)
                .map(|_| {
                    std::array::from_fn(|_| {
                        let mut v: Vec<u8> = (0..block_bytes).map(|_| rng.next() as u8).collect();
                        if padded {
                            v[6 * block_bytes / 8..].fill(0);
                        }
                        v
                    })
                })
                .collect();
            let member: Vec<usize> = (0..n).map(|_| rng.below(pool)).collect();
            let table = |w: usize| -> Vec<u64> {
                let bytes: Vec<u8> = member.iter().flat_map(|&p| members[p][w].iter().copied()).collect();
                bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8"))).collect()
            };
            let (a, b, c) = (table(0), table(1), table(2));
            let (ab, bb, cb) = (bytes_of(&a), bytes_of(&b), bytes_of(&c));
            // The copies, by the blocks' bytes in all three witnesses.
            let block = |i: usize| {
                let r = i * block_bytes..(i + 1) * block_bytes;
                (&ab[r.clone()], &bb[r.clone()], &cb[r])
            };
            let mut first = std::collections::HashMap::new();
            let rep: Vec<u32> = (0..n).map(|i| *first.entry(block(i)).or_insert(i as u32)).collect();
            let dedup = Dedup::new(block_bytes, rep);
            for k in [3usize, 4, 5, 6] {
                for eq in [EqPoint::Sampled, EqPoint::Squares] {
                    let bits = PackedWitness::stored(ab, bb, cb);
                    let plain = run(bits, m, k, eq, &padding);
                    let skipped = run(bits.with_dedup(&dedup), m, k, eq, &padding);
                    assert_eq!(
                        plain,
                        skipped,
                        "blocks of {block_bytes} bytes, pool {pool}, padded {padded}, skip {k}, {eq:?}: {} copies",
                        dedup.copies()
                    );
                    // The fold of the stored tables is the witnesses': `â`, `b̂` are their evaluations.
                    let [ea, eb, _] = evaluations(ab, bb, cb, k, &plain.0);
                    assert_eq!((plain.0.a_eval, plain.0.b_eval), (ea, eb));
                    digest(&mut d, &plain);
                }
            }
        }
    }
    println!("DIGEST random_witnesses {d:016x}");
}

/// What `block_dedup` assumes, and what happens without it: a block with an earlier block's input lanes and other
/// bits elsewhere (an invalid witness) is taken for a copy. The transcript is then NOT that of one other witness (as
/// `block_dedup`'s comment has it) but a mix: a pass whose task around the block is a copy reads the first copy's
/// bytes, a pass whose task is not (a task of several blocks that is the first with its blocks) reads the block's own.
/// Where every pass's task is a copy, the transcript is the honest witness's, bit for bit, for a witness that is
/// not it. In every case the claims are not the given witness's evaluations (the lincheck and the opening are of the
/// given one: the proof is rejected), as the plain zerocheck's are not either (`ĉ` is derived from the sumcheck, and
/// the rows do not hold).
#[test]
// Release builds only: debug builds' `block_dedup` asserts that every copy equals its first copy, which this test's
// invalid witnesses break on purpose.
#[cfg_attr(debug_assertions, ignore)]
fn invalid_witness_diverges_and_is_not_accepted() {
    #[derive(Debug, PartialEq)]
    enum Skipped {
        /// The honest witness's transcript.
        Honest,
        /// Neither the honest witness's nor the plain zerocheck's.
        Other,
    }
    let n_blocks_log = 6;
    let m = K_LOG + n_blocks_log;
    // Blocks 0..5 distinct, 5..20 their copies, 20 the first padding block, 21..64 its copies.
    let inputs: Vec<[u64; LANES]> = (0..20).map(|i| input(i % 5 + 1)).collect();
    let honest = generate_witness_z(&inputs, n_blocks_log);
    let honest_dedup = block_dedup(&honest);
    let k = 3;
    let honest_run = run(PackedWitness::derived(bytes_of(&honest), derive_ab), m, k, EqPoint::Squares, &KECCAK_PADDING);
    let cases = [
        // A copy's product bit; the stored pass's task of blocks 0..8 is no copy: a mix.
        (7usize, t_word(5, 3), 11u32, Skipped::Other),
        // A copy's state bit; the task of blocks 8..16 is no copy: a mix.
        (13, flock::keccak::a_word(2, 9), 0, Skipped::Other),
        // The padding's first block, a first copy: it stands for its copies.
        (20, t_word(0, 0), 63, Skipped::Other),
        // The last block: every task around it is a copy (the first task of padding blocks alone is blocks 24..32).
        (63, t_word(23, 24), 5, Skipped::Honest),
        (40, flock::keccak::a_word(11, 0), 33, Skipped::Honest),
    ];
    for (block, word, bit, expected) in cases {
        let mut z = honest.clone();
        z[block * WORDS + word] ^= 1 << bit;
        let dedup = block_dedup(&z);
        assert_eq!(dedup.copies(), honest_dedup.copies(), "the input lanes are untouched: the same grouping");
        let zb = bytes_of(&z);
        let derived = PackedWitness::derived(zb, derive_ab);
        let plain = run(derived, m, k, EqPoint::Squares, &KECCAK_PADDING);
        let skipped = run(derived.with_dedup(&dedup), m, k, EqPoint::Squares, &KECCAK_PADDING);
        let (mut a, mut b) = (vec![0u64; z.len()], vec![0u64; z.len()]);
        derive_ab(&z, 0, &mut a, &mut b);
        let rejected = |r: &Run| {
            let [ea, eb, ec] = evaluations(bytes_of(&a), bytes_of(&b), zb, k, &r.0);
            (r.0.a_eval, r.0.b_eval, r.0.c_eval) != (ea, eb, ec)
        };
        assert!(rejected(&plain), "block {block}: the plain zerocheck of an invalid witness");
        assert!(rejected(&skipped), "block {block}: the skipping zerocheck of an invalid witness");
        assert_ne!(plain, skipped, "block {block}: the two zerochecks differ on an invalid witness");
        assert_ne!(plain, honest_run, "block {block}");
        let got = if skipped == honest_run { Skipped::Honest } else { Skipped::Other };
        // Round 1 and level 0 skip copies only in the builds with GFNI kernels (AVX2 or AVX-512, with VPCLMULQDQ):
        // in the others they read the block's own bytes, so on an invalid witness the mix, and the transcript, depend
        // on the build.
        let every_pass_skips =
            cfg!(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "gfni", target_feature = "vpclmulqdq"));
        let expected = if every_pass_skips { expected } else { Skipped::Other };
        assert_eq!(got, expected, "block {block}");
    }
    // A flipped input bit makes another block (invalid too), which is no copy: nothing is skipped for it.
    let mut z = honest.clone();
    z[7 * WORDS + flock::keccak::port_word(3, flock::keccak::ROLE_C)] ^= 1 << 40;
    let dedup = block_dedup(&z);
    assert_eq!(dedup.copies(), honest_dedup.copies() - 1);
    let derived = PackedWitness::derived(bytes_of(&z), derive_ab);
    assert_eq!(
        run(derived, m, k, EqPoint::Sampled, &KECCAK_PADDING),
        run(derived.with_dedup(&dedup), m, k, EqPoint::Sampled, &KECCAK_PADDING)
    );
}

/// The storing pass alone (`bit_round_materialize`), small: its message and its three stored tables with the copied
/// tasks' chunks copied are the plain pass's, with tasks of four blocks, of one, and of half a block. (Small enough
/// for Miri: `cargo +nightly miri test -p flock --test dedup_adversarial store_pass_copies_chunks`.)
#[test]
fn store_pass_copies_chunks() {
    use flock::zerocheck::bit_fold::BitFold;
    use flock::zerocheck::multilinear::bit_round_materialize;
    let mut rng = Lcg(31);
    let f = |rng: &mut Lcg| F192::new(rng.next(), rng.next(), rng.next());
    // Rows of one byte, 2^13 positions: four tasks of 2^10 pairs.
    let n_pos = 1usize << 13;
    let weights: Vec<F192> = (0..8).map(|_| f(&mut rng)).collect();
    let fold = BitFold::new(&weights);
    let r_eq: Vec<F192> = (0..12).map(|_| f(&mut rng)).collect();
    let padding = PaddingSpec {
        k_log: 16,
        useful_bits_per_block: 1 << 16,
    };
    for block_bytes in [512usize, 2048, 4096] {
        for pool in [1usize, 2] {
            let n = n_pos / block_bytes;
            let members: Vec<[Vec<u8>; 3]> = (0..pool)
                .map(|_| std::array::from_fn(|_| (0..block_bytes).map(|_| rng.next() as u8).collect()))
                .collect();
            let member: Vec<usize> = (0..n).map(|i| if pool == 1 { 0 } else { usize::from(i % 3 == 1) }).collect();
            let table = |w: usize| -> Vec<u8> { member.iter().flat_map(|&p| members[p][w].iter().copied()).collect() };
            let (a, b, c) = (table(0), table(1), table(2));
            let mut first = std::collections::HashMap::new();
            let rep: Vec<u32> = member.iter().enumerate().map(|(i, p)| *first.entry(*p).or_insert(i as u32)).collect();
            let dedup = Dedup::new(block_bytes, rep);
            let bits = PackedWitness::stored(&a, &b, &c);
            let plain = bit_round_materialize(bits, &fold, &r_eq, &padding);
            let skipped = bit_round_materialize(bits.with_dedup(&dedup), &fold, &r_eq, &padding);
            assert_eq!(plain, skipped, "blocks of {block_bytes} bytes, pool {pool}");
        }
    }
}
