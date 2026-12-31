// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The ML-DSA-87 verification circuit (`docs/mldsa.md`), built for one public key: its expanded `Â` and
//! `t̂ = NTT(t1·2^d)` are constants of the wiring. The public value is `msg = h40("mldsa87-msg", μ)` (five `K`-words,
//! membership's pins); the signature `(c̃, z, h)` is the witness. The circuit is satisfiable only if some signature
//! passes FIPS 204's Verify_internal on `μ` (the external-μ form): `‖z‖∞ < γ1 − β`, at most `ω` hints, and
//! `c̃ = H(μ ‖ w1Encode(UseHint(h, NTT⁻¹(Â∘NTT(z) − NTT(c)∘t̂))), 64)` with `c = SampleInBall(c̃)`; and by every such
//! signature whose SampleInBall reads within `SHAKE256(c̃)`'s first block ([`Witness::new`]).
//!
//! **How.** `c̃` is not an input: it is `H`'s output, from which SampleInBall makes `c`. The witness gives `w'_approx`
//! as its decomposition `(r1, r0)` (bits, the unique one: `r1 ∈ [0, 16)`, `r0 ∈ (−γ2, γ2]`, or `[−γ2, γ2]` when
//! `r1 = 0`), from which UseHint makes `w'1`, hashed. The arithmetic checks `NTT(w) ≡ Â∘NTT(z) − NTT(c)∘t̂ (mod q)`
//! slot by slot: three NTTs of exponent integers with lazy reduction (each product `ζ·b` reduced to `t ∈ [0, 2^23)`
//! by a congruence of small coefficients, [`Gb::scale_reduce`], the sums left to grow), then a congruence a slot.

use std::sync::LazyLock;

use primitives::field::F64;
use quotient::circuit::{Circuit, Gates, PUBLIC_WORDS, Src, input_bits, public_words};
use quotient::opening::Commitment;
use quotient::statement::{KEY_BYTES, Statement, h40};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;

use crate::gadgets::{Gb, Int, gexp};
use crate::mldsa::{
    BETA, CTILDE_BYTES, ExpandedKey, GAMMA1, GAMMA2, K, L, N, OMEGA, Q, Signature, TAU, Trace, decompose,
    sample_in_ball_bytes, verify_mu, zetas,
};

/// The circuit's rows: `2^22`.
pub const LOG_ROWS: usize = 22;
/// The tag of the frame's message `h40("mldsa87-msg", μ)`.
pub const MSG_TAG: &[u8] = b"mldsa87-msg";

const Q128: i128 = Q as i128;
/// `γ1 − β − 1`: `|z| ≤ ZMAX`.
const ZMAX: i64 = GAMMA1 - BETA - 1;
/// SampleInBall's stream as the circuit reads it: `SHAKE256(c̃)`'s first block.
const STREAM_BYTES: usize = 136;

/// What the prover knows: `μ` and a signature that passes on it, with verification's trace.
#[derive(Clone, Debug)]
pub struct Witness {
    pub mu: [u8; 64],
    pub sig: Signature,
    pub trace: Trace,
}

impl Witness {
    /// The witness of `sig` on `μ` under `key`, if it verifies, its `z` is centred (as decoded: `|z| ≤ ZMAX`, which
    /// verification checks only mod `q`), and its SampleInBall reads within the first block of `SHAKE256(c̃)` (all but
    /// about `2^-88` of signatures; the signer re-signs the others).
    pub fn new(key: &ExpandedKey, mu: &[u8; 64], sig: &Signature) -> Option<Self> {
        let trace = verify_mu(key, mu, sig)?;
        let centred = sig.z.iter().flatten().all(|x| x.abs() <= ZMAX);
        (centred && sample_in_ball_bytes(&sig.ctilde) <= STREAM_BYTES).then(|| Self {
            mu: *mu,
            sig: sig.clone(),
            trace,
        })
    }
}

/// The frame's statement: `msg = h40("mldsa87-msg", μ)` for the PIOP contract `piop`.
pub fn statement(mu: &[u8; 64], piop: [u8; KEY_BYTES]) -> Statement {
    Statement {
        msg: h40(MSG_TAG, mu),
        piop,
    }
}

/// Each twiddle `ζ_m ≡ a / b (mod q)` for [`Gb::scale_reduce`]: of `1 ≤ b ≤ ⌊√q⌋`, `a` centred, the least
/// `(max(|a|, b), b, a)` (by Dirichlet's approximation theorem some such `b` has `|a| < √q`).
pub(crate) fn fractions() -> &'static [(i64, i64); N] {
    static FRACTIONS: LazyLock<[(i64, i64); N]> = LazyLock::new(|| {
        std::array::from_fn(|m| {
            (1..=Q.isqrt())
                .map(|b| {
                    let a = (b * zetas()[m]).rem_euclid(Q);
                    let a = if a > Q / 2 { a - Q } else { a };
                    (a.abs().max(b), b, a)
                })
                .min()
                .map(|(_, b, a)| (a, b))
                .expect("a fraction")
        })
    });
    &FRACTIONS
}

/// The forward NTT (FIPS 204, Algorithm 41) on exponent integers, lazily reduced: `t = ζ·b` reduced, `b ← a + 2q − t`,
/// `a ← a + t`.
fn ntt(g: &mut Gb, mut a: Vec<Int>, zetas: &[i64; N]) -> Vec<Int> {
    let (mut m, mut len) = (0, 128);
    while len >= 1 {
        for start in (0..N).step_by(2 * len) {
            m += 1;
            for j in start..start + len {
                let t = g.scale_reduce(&a[j + len], zetas[m], fractions()[m], Q128, 23);
                a[j + len] = g.sub_lazy(&a[j], &t, 2 * Q128);
                a[j] = g.add(&a[j], &t);
            }
        }
        len /= 2;
    }
    a
}

/// Asserts `lhs ≡ x (mod q)`, both `≥ 0`: `lhs + qM = x + qk`, `k`'s bits free.
fn assert_congruent(g: &mut Gb, lhs: &Int, x: &Int) {
    let lhs = g.add_const(lhs, Q128 * (x.hi / Q128 + 1));
    g.assert_multiple(&lhs, x, Q128, (lhs.hi - x.lo) / Q128);
}

/// SampleInBall (FIPS 204, Algorithm 29) on the 1088 bits of `SHAKE256(c̃)`'s first block: `c` as `K` values, `0` for
/// `0`, `2` for `+1`, `1` for `−1`. The stream's bytes `8..136` are read in order; the `t`-th accepted byte
/// (`byte ≤ i`, `i = 196 + t`) is selected by a one-hot count and packed into a `K` word, unpacked into bits for the
/// step. All 60 steps must happen within the block ([`Witness::new`]).
fn sample_in_ball(g: &mut Gb, stream: &[Src]) -> Vec<Src> {
    let signs = &stream[..64];
    let first = N - TAU;
    let mut i_reg: Vec<Src> = (0..9).map(|k| Src::bit((first >> k) & 1 == 1)).collect();
    let mut count: Vec<Src> = (0..=TAU).map(|t| Src::bit(t == 0)).collect();
    let mut selected = vec![Src::Zero; TAU];
    for p in 8..STREAM_BYTES {
        let byte = &stream[8 * p..8 * p + 8];
        let gt = g.gt(byte, &i_reg[..8]);
        let stop = g.or(gt, i_reg[8]);
        let accept = g.not(stop);
        let mut carry = accept;
        for bit in i_reg.iter_mut() {
            let s = g.xor(*bit, carry);
            carry = g.mul(*bit, carry);
            *bit = s;
        }
        let packed = g.pack(byte);
        for t in 0..TAU.min(p - 7) {
            let sel = g.mul(accept, count[t]);
            let term = g.mul(sel, packed);
            selected[t] = g.xor(selected[t], term);
        }
        for t in (0..=TAU).rev() {
            let prev = if t == 0 { Src::Zero } else { count[t - 1] };
            count[t] = g.mux(accept, count[t], prev);
        }
    }
    g.assert_eq(i_reg[8], Src::One);

    // The steps: `c[i] ← c[j]`, `c[j] ← ±1`, with `c` as K values.
    let mut c = vec![Src::Zero; N];
    for (t, &packed) in selected.iter().enumerate() {
        let i = first + t;
        let jb = g.bits_of(g.val(packed).0, 8);
        let repacked = g.pack(&jb);
        g.assert_eq(repacked, packed);
        // One-hot of j, most significant bit first.
        let mut onehot = vec![Src::One];
        for &b in jb.iter().rev() {
            onehot = onehot
                .iter()
                .flat_map(|&e| [g.andn(b, e), g.mul(e, b)])
                .collect::<Vec<_>>();
        }
        let mut old = Src::Zero;
        for k in 0..i {
            let term = g.mul(onehot[k], c[k]);
            old = g.xor(old, term);
        }
        c[i] = old;
        let s = g.row(signs[t], Src::One, Src::Three);
        for k in 0..=i {
            c[k] = g.mux(onehot[k], c[k], s);
        }
    }
    c
}

/// The circuit's rows with the witness's values; the public words' bits. `record` keeps the rows.
fn run(key: &ExpandedKey, w: &Witness, record: bool) -> (Gb, [Vec<Src>; PUBLIC_WORDS]) {
    let mut g = Gb::new(record, 1 << LOG_ROWS);
    let zetas = zetas();

    g.section("inputs: mu");
    let mu: Vec<Src> = input_bits(&w.mu).into_iter().map(|b| g.bit(b)).collect();

    // ‖z‖∞ ≤ γ1 − β − 1: `z + ZMAX` in 20 bits, at most `2 ZMAX`.
    g.section("z: range, exponent");
    let mut z_int = Vec::with_capacity(L);
    for p in &w.sig.z {
        let mut poly = Vec::with_capacity(N);
        for &x in p {
            let bits = g.bits_of((x + ZMAX) as u64, 20);
            let over = g.gt_const(&bits, 2 * ZMAX as u64);
            g.assert_eq(over, Src::Zero);
            poly.push(g.int_from_bits(&bits, (0..20).map(|i| 1 << i), Q128 - ZMAX as i128));
        }
        z_int.push(poly);
    }

    // At most ω hints: their count plus 7 free bits is ω.
    g.section("h: weight");
    let h_bits: Vec<Vec<Src>> = w
        .sig
        .h
        .iter()
        .map(|row| row.iter().map(|&b| g.bit(b)).collect())
        .collect();
    let weight = g.int_from_bits(&h_bits.concat(), std::iter::repeat_n(1, K * N), 0);
    let room = g.int_bits(OMEGA as i128 - weight.val, 7, 1);
    let total = g.add(&weight, &room);
    let omega = g.konst(gexp(OMEGA as i128));
    g.assert_eq(total.cell, omega);

    // w'_approx by its decomposition, UseHint, w'1's bits.
    g.section("w: decompose, UseHint");
    let w_weights: Vec<i128> = (0..4)
        .map(|k| (2 * GAMMA2 as i128) << k)
        .chain((0..19).map(|k| 1 << k))
        .collect();
    let mut w_int = Vec::with_capacity(K);
    let mut w1_bits = Vec::with_capacity(K * N * 4);
    for i in 0..K {
        let mut poly = Vec::with_capacity(N);
        for n in 0..N {
            let (r1, r0) = decompose(w.trace.w[i][n]);
            let r1b = g.bits_of(r1 as u64, 4);
            let eb = g.bits_of((r0 + GAMMA2) as u64, 19);
            let over = g.gt_const(&eb, 2 * GAMMA2 as u64);
            g.assert_eq(over, Src::Zero);
            let e_nonzero = g.any(&eb);
            let r1_nonzero = g.any(&r1b);
            let bad = g.andn(e_nonzero, r1_nonzero);
            g.assert_eq(bad, Src::Zero);
            poly.push(g.int_from_bits(
                &[&r1b[..], &eb[..]].concat(),
                w_weights.iter().copied(),
                Q128 - GAMMA2 as i128,
            ));
            // UseHint: r1 ± 1 mod 16 by the sign of r0 when the hint is set.
            let positive = g.gt_const(&eb, GAMMA2 as u64);
            let (mut carry, mut borrow) = (Src::One, Src::One);
            let (mut inc, mut dec) = ([Src::Zero; 4], [Src::Zero; 4]);
            for k in 0..4 {
                inc[k] = g.xor(r1b[k], carry);
                carry = g.mul(r1b[k], carry);
                dec[k] = g.xor(r1b[k], borrow);
                borrow = g.andn(r1b[k], borrow);
            }
            for k in 0..4 {
                let moved = g.mux(positive, dec[k], inc[k]);
                w1_bits.push(g.mux(h_bits[i][n], r1b[k], moved));
            }
        }
        w_int.push(poly);
    }

    // c̃ = H(μ ‖ w1Encode(w'1), 64), then SampleInBall on SHAKE256(c̃)'s first block.
    g.section("keccak: H(mu, w1)");
    let ctilde = g.shake(&[&mu[..], &w1_bits[..]].concat(), CTILDE_BYTES);
    g.section("keccak: SHAKE256(ctilde)");
    let stream = g.shake(&ctilde, STREAM_BYTES);
    g.section("SampleInBall");
    let c_code = sample_in_ball(&mut g, &stream);
    let mut c_int = Vec::with_capacity(N);
    for (k, &code) in c_code.iter().enumerate() {
        let (mb, pb) = (g.bit(w.trace.c[k] == -1), g.bit(w.trace.c[k] == 1));
        let packed = g.row(Src::Three, mb, pb);
        g.assert_eq(packed, code);
        c_int.push(g.int_from_bits(&[pb, mb], [1, Q128 - 1], 0));
    }

    g.section("NTT: z");
    let z_hat: Vec<Vec<Int>> = z_int.into_iter().map(|p| ntt(&mut g, p, zetas)).collect();
    g.section("NTT: c");
    let c_hat = ntt(&mut g, c_int, zetas);
    g.section("NTT: w");
    let w_hat: Vec<Vec<Int>> = w_int.into_iter().map(|p| ntt(&mut g, p, zetas)).collect();

    // Â∘ẑ − ĉ∘t̂ ≡ NTT(w), slot by slot.
    g.section("pointwise");
    for i in 0..K {
        for s in 0..N {
            let mut lhs = g.scale(&c_hat[s], ((Q - key.t_hat[i][s]) % Q) as u64);
            for j in 0..L {
                let term = g.scale(&z_hat[j][s], key.a_hat[i][j][s] as u64);
                lhs = g.add(&lhs, &term);
            }
            assert_congruent(&mut g, &lhs, &w_hat[i][s]);
        }
    }

    g.section("keccak: msg");
    let msg = g.h40(MSG_TAG, &mu);
    (g, public_words(&msg))
}

/// The circuit for a key, the cells of the witness it was built with, and its rows by what they are for.
pub struct Built {
    pub circuit: Circuit,
    pub cells: Vec<F64>,
    /// Each section's rows ([`Gb::section`]).
    pub sections: Vec<(String, usize)>,
}

/// The circuit for `key` (built with any witness under it: its rows do not depend on the witness).
pub fn build(key: &ExpandedKey, w: &Witness) -> Built {
    let (mut g, public) = run(key, w, true);
    let circuit = g.finish(LOG_ROWS, &public);
    let cells = crate::gadgets::cells(&circuit, g.vals, g.wires);
    Built {
        circuit,
        cells,
        sections: g.sections,
    }
}

/// Every cell's value for a witness, on the circuit [`build`] made for its key.
pub fn witness_cells(circuit: &Circuit, key: &ExpandedKey, w: &Witness) -> Vec<F64> {
    let (g, _) = run(key, w, false);
    crate::gadgets::cells(circuit, g.vals, g.wires)
}

/// What the prover and the contract are built from, once a key: the circuit's half-domain form, its index (the wiring,
/// committed) and the index's commitment. The circuit's own wiring, which the index then holds, is freed.
pub fn setup(circuit: &mut Circuit) -> (HalfCircuit, Index, Commitment) {
    let half = HalfCircuit::of(circuit);
    circuit.sigma = Vec::new();
    let index = Index::new(&half);
    let commitment = index.commitment();
    (half, index, commitment)
}
