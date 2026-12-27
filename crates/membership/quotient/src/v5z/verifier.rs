// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's verifier: the proof's stream replayed down to three PCS claims (`docs/membership.md`), and their
//! openings.
//!
//! **Transcript** (the PIOPs' one chain, [`crate::transcript`], seeded by [`seed`]): `W` (root, answer) → `α` →
//! `T` (root, answer) → `s` → `X, C, S, next_u, next_v` → `t, r` (one step's two challenges): three steps of 64, 64
//! and 120 bytes after the 40-byte state, one, one and two `KECCAKF1600`s.
//!
//! **Revealed** (v5c, `docs/membership.md`): `X = ũ(s)`, `C = ṽ(s + 1)` (the gate's product and the copy slot at
//! `s`), `S = ũ(s + 1) + ṽ(s)` (`V + Y`, which the gate reads only as a sum).
//!
//! **Claims**, `p_k = w_k(s) / (1 + w_k(s))` the coordinates of `s` in the novel basis (`k < m − 1`):
//! - **witness**, on `W` at [`pcs_claim::mask::embed_point`]`(c_0, p_1 .. p_{m−2}, t)`, `c_0 = (t + s)/(1 + t + s)`:
//!   the point of the conic of rank-one points that read `W` through `X, C, S` alone, which reads
//!   `N' [(1 + t^2) X + t^2 C + (t + t^2) S] / (1 + t + s)`, `N' = Π_{1 ≤ k < m−1} 1/(1 + w_k(s))`; its three
//!   coefficients are independent quadratics in `t`, so a wrong revealed triple passes for two `t` at most;
//! - **wiring**, on the index at `(p_0 .. p_{m−2}, r)`: `N ((1 + r) next_u + r next_v)`, `N = Π_{k < m−1}
//!   1/(1 + w_k(s))`;
//! - **copy**, on `T` at `(p_0 .. p_{x''−1}, ε_0, ε_1, 0, p_{x''} .. p_{m−2}, ζ/(1 + ζ), κ)`, `ε_0 = Y^2/(1 + Y^2)`,
//!   `ε_1 = Y/(1 + Y)` (the limbs' weights), `ζ = Z'(s) s`, `κ = D_u D_v(s) / (ζ + D_u D_v(s))`: it reads
//!   `ε N/(1 + ζ) · s Z' (q + (D_u D_v / (s Z')) P)(s) / (ζ + D_u D_v)`, and the verifier sets it to
//!   `ε N/(1 + ζ) · s · rest(s) / (ζ + D_u D_v(s))` (`ε = 1/((1 + Y)(1 + Y^2))`), `rest = X S_u D_v + C S_v D_u +
//!   Y^3 [(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G]`, `G = S + C + X C`, `S_v = s + 1 + γ + next_v`,
//!   `D_v = (α + s + 1 + γ)(α + next_v)`.
//!
//! The verifier checks one nonzero product (`VerifyError::Degenerate` otherwise): of the inverted `1 + w_k(s)`,
//! `1 + ζ`, `ζ + D_u D_v`, `s + p_k` (the pins), `1 + t + s`, and of `s` and `Z'(s)`. It does not reject `s ∈ K`: soundness does
//! not need it, and zero knowledge counts `Pr[s ∈ K] = 2^-128` in its `ε_rev` (`docs/membership.md`).

use primitives::field::{F64, F192};

use super::circuit::{gamma1, pins, rows_vanishing};
use super::index::Index;
use super::{IV_TAG, Variant};
use crate::circuit::{PUBLIC_ROWS, PUBLIC_WORDS, anchor_values};
use crate::opening::{self, Claim, Commitment, PcsClaim, Root, VerifierError as OpeningError};
use crate::scalar::{Channel, Scalar, Stream, VerifyError, inverse};
use crate::statement::Statement;
use crate::transcript::{Proof, STATE_BYTES, VerifierChain, halves_root};
use evm_link::chain::chain_seed;

/// The circuit's IV, a constant of its contract: the chain's seed ([`evm_link::chain::chain_seed`]) of [`IV_TAG`] and
/// the index commitment, its 40-byte root and 24-byte out-of-domain answer.
pub fn iv(index: &Commitment) -> [u8; STATE_BYTES] {
    chain_seed(&[IV_TAG, &index.root, &pcs_claim::element_bytes(index.ood)])
}

/// The transcript's label: the variant's name ([`super::NAME`], [`super::NAME_PLAIN`]), the circuit's [`iv`], then
/// the proof frame's whole resolved claim, `32 || 40 || piop || msg` ([`Statement::resolved_claim`]: the EIP draft's
/// PIOP absorbs it before any challenge).
pub fn label_with(variant: Variant, index: &Commitment, statement: &Statement) -> Vec<u8> {
    [variant.name(), &iv(index), &statement.resolved_claim()].concat()
}

/// The transcript's seed: the chain's seed of the [`label_with`].
pub fn seed_with(variant: Variant, index: &Commitment, statement: &Statement) -> [u8; STATE_BYTES] {
    chain_seed(&[&label_with(variant, index, statement)])
}

/// v5z's label ([`label_with`]).
pub fn label(index: &Commitment, statement: &Statement) -> Vec<u8> {
    label_with(Variant::Zk, index, statement)
}

/// v5z's seed ([`seed_with`]).
pub fn seed(index: &Commitment, statement: &Statement) -> [u8; STATE_BYTES] {
    seed_with(Variant::Zk, index, statement)
}

/// Where the scalars sit in a proof's stream.
pub mod stream {
    pub const WITNESS_ROOT: usize = 0;
    pub const WITNESS_OOD: usize = 2;
    pub const TABLE_ROOT: usize = 3;
    pub const TABLE_OOD: usize = 5;
    /// `X, C, S` from here.
    pub const ROW_VALUES: usize = 6;
    /// `next_u, next_v` from here.
    pub const NEXT: usize = 9;
    pub const LEN: usize = 11;
}

/// `T`'s limb coordinates `(ε_0, ε_1) = (Y^2/(1 + Y^2), Y/(1 + Y))` (limb bit 0 read with weight `Y^2`, limb bit 1
/// with `Y`) and the scale `1/((1 + Y)(1 + Y^2))` of their weights: [`crate::scalar::extension`]'s, in the other
/// order.
pub fn limb_coordinates() -> ([F192; 2], F192) {
    let ([e1, e0], scale) = crate::scalar::extension();
    ([e0, e1], scale)
}

/// `Y^3 = Y + 1`.
pub fn y3() -> F192 {
    F192::Y + F192::ONE
}

/// What [`reduce`] leaves: the two commitments (root's two scalars, answer) and the three claims.
pub struct Reduced<S> {
    pub roots: [[S; 2]; 2],
    pub oods: [S; 2],
    pub witness: (Vec<S>, S),
    pub wiring: (Vec<S>, S),
    pub copy: (Vec<S>, S),
}

/// The verifier on any [`Scalar`]: the proof read from `channel`, down to the commitments it names and three claims.
pub fn reduce<S: Scalar>(channel: &mut impl Channel<S>, log_rows: usize) -> Result<Reduced<S>, VerifyError> {
    reduce_with(Variant::Zk, channel, log_rows)
}

/// [`reduce`] for either variant: the same stream and arithmetic; the plain variant's witness claim is on `W` itself
/// (its point not embedded in the masked layout) and its copy claim on the plain `T` (the kernel point without its
/// `a = 0` coordinate, [`super::layout::t_index`]). Each reads the same data as its v5z counterpart.
pub fn reduce_with<S: Scalar>(
    variant: Variant,
    channel: &mut impl Channel<S>,
    log_rows: usize,
) -> Result<Reduced<S>, VerifyError> {
    let plain = variant == Variant::Plain;
    if !variant.supported(log_rows) {
        return Err(VerifyError::Shape);
    }
    let transcript = VerifyError::Transcript;
    let m = log_rows + 2;
    let h = m - 1; // T'’s dimension: the coefficient bits.
    let xb = super::layout::kernel_bits(m);
    let base = |x: F64| S::constant(F192::from(x));
    let one = S::constant(F192::ONE);
    let zero = S::constant(F192::ZERO);

    let public = channel.statement();
    let witness_root = channel.next_root().map_err(transcript)?;
    let witness_ood = channel.next().map_err(transcript)?;
    let alpha = channel.sample();
    let table_root = channel.next_root().map_err(transcript)?;
    let table_ood = channel.next().map_err(transcript)?;
    let s = channel.sample();
    let mut revealed = [s; 5];
    for value in &mut revealed {
        *value = channel.next().map_err(transcript)?;
    }
    let [x, c, sum, next_u, next_v] = revealed;
    let (t, r) = match channel.sample_wide(2)[..] {
        [t, r] => (t, r),
        _ => unreachable!("two challenges"),
    };
    channel.finish().map_err(transcript)?;

    // w_k(s), k ≤ h: w_h = Z'(s).
    let mut w = vec![s];
    for k in 0..h {
        w.push(w[k] * w[k] + w[k]);
    }
    let z = w[h];
    let zeta = z * s;
    let gamma = base(gamma1(1 << h));
    let (du, dv) = ((alpha + s) * (alpha + next_u), (alpha + s + gamma) * (alpha + next_v));
    let dd = du * dv;
    let (pin_points, lambda) = pins();

    // One inversion: 1 + w_k (k < h), 1 + ζ, ζ + D_u D_v, s + p_k, 1 + t + s; s and Z'(s) only checked nonzero.
    let mut denominators: Vec<S> = w[..h].iter().map(|&w| one + w).collect();
    denominators.extend([one + zeta, zeta + dd]);
    denominators.extend(pin_points.iter().map(|&p| s + base(p)));
    denominators.push(one + t + s);
    let mut prefix = vec![one];
    for &value in &denominators {
        prefix.push(*prefix.last().unwrap() * value);
    }
    let all = prefix[denominators.len()];
    if !(all * s * z).is_nonzero() {
        return Err(VerifyError::Degenerate);
    }
    let mut running = inverse(all);
    let mut inverses = denominators.clone();
    for i in (0..denominators.len()).rev() {
        inverses[i] = running * prefix[i];
        running = running * denominators[i];
    }
    let p: Vec<S> = (0..h).map(|k| w[k] * inverses[k]).collect();
    let (zeta_inverse, copy_inverse) = (inverses[h], inverses[h + 1]);
    let pin_inverses = &inverses[h + 2..h + 2 + PUBLIC_ROWS];
    let n_rest = (2..h).fold(inverses[1], |acc, k| acc * inverses[k]); // N'
    let n_all = n_rest * inverses[0]; // N

    // The witness claim: coordinate 0 at `c_0 = (t + s)/(1 + t + s)`, the top one at `t`.
    let conic_inverse = inverses[h + 2 + PUBLIC_ROWS];
    let c0 = (t + s) * conic_inverse;
    let t2 = t * t;
    let witness_value = n_rest * conic_inverse * ((one + t2) * x + t2 * c + (t + t2) * sum);
    let witness_point = [&[c0][..], &p[1..h], &[t]].concat();

    // The wiring claim.
    let wiring_value = n_all * ((one + r) * next_u + r * next_v);
    let wiring_point = [&p[..h], &[r][..]].concat();

    // The copy claim: rest(s).
    let gate = sum + c + x * c;
    let tau = rows_vanishing(h);
    let z_rows_next = (0..h).fold(base(tau[0]), |acc, k| acc + base(tau[k]) * w[k]);
    let values = anchor_values(&[F64::ZERO; PUBLIC_WORDS]);
    // (X + v)/Z_{P'} = X Π_k 1/(s + p_k) + Σ_k v_k λ_k/(s + p_k): the words, then the constants 0 (no term), 1, 3.
    let mut pinned = x * pin_inverses.iter().fold(one, |acc, &inv| acc * inv);
    for k in 0..PUBLIC_ROWS {
        let weight = if k < PUBLIC_WORDS {
            public[k] * base(lambda[k])
        } else if values[k].is_zero() {
            continue;
        } else {
            base(lambda[k] * values[k])
        };
        pinned = pinned + weight * pin_inverses[k];
    }
    let rest = x * (s + next_u) * dv
        + c * (s + gamma + next_v) * du
        + S::constant(y3()) * (z * pinned * dv + z_rows_next * gate);
    let ([e0, e1], scale) = limb_coordinates();
    let copy_value = S::constant(scale) * n_all * zeta_inverse * s * rest * copy_inverse;
    let kappa = dd * copy_inverse;
    let limbs = [S::constant(e0), S::constant(e1), zero];
    let copy_point = [
        &p[..xb],
        &limbs[..if plain { 2 } else { 3 }],
        &p[xb..h],
        &[zeta * zeta_inverse, kappa],
    ]
    .concat();
    let witness_point = if plain {
        witness_point
    } else {
        embed_point(&witness_point)
    };

    Ok(Reduced {
        roots: [witness_root, table_root],
        oods: [witness_ood, table_ood],
        witness: (witness_point, witness_value),
        wiring: (wiring_point, wiring_value),
        copy: (copy_point, copy_value),
    })
}

/// [`pcs_claim::mask::embed_point`] on any scalar: `1` at coordinate `d − 1` (`h`), `0` at `d` (`a`).
fn embed_point<S: Scalar>(p: &[S]) -> Vec<S> {
    let n = p.len() + 2;
    let d = n - pcs_claim::LANE_FOLD;
    [
        &p[..d - 1],
        &[S::constant(F192::ONE), S::constant(F192::ZERO)],
        &p[d - 1..],
    ]
    .concat()
}

/// The commitments a proof names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitments {
    pub witness: Commitment,
    pub table: Commitment,
}

/// A proof's three claims: on `W`, on the index, on `T`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claims {
    pub witness: Claim,
    pub wiring: Claim,
    pub copy: Claim,
}

impl Claims {
    /// The claims in the order of [`Openings`], each with its commitment.
    pub fn on<'a>(&'a self, index: &Commitment, commitments: &Commitments) -> [(Commitment, &'a Claim); 3] {
        [
            (commitments.witness, &self.witness),
            (*index, &self.wiring),
            (commitments.table, &self.copy),
        ]
    }

    /// The PCS claims, in that order.
    pub fn pcs_claims(&self, index: &Commitment, commitments: &Commitments) -> [PcsClaim; 3] {
        self.on(index, commitments).map(|(on, claim)| on.pcs_claim(claim))
    }
}

/// Verify a proof of `statement` against the index commitment, down to the two commitments it names and its three
/// claims: it holds if every claim holds ([`verify_openings`]).
pub fn verify(
    index: &Commitment,
    statement: &Statement,
    proof: &Proof,
    log_rows: usize,
) -> Result<(Commitments, Claims), VerifyError> {
    verify_with(Variant::Zk, index, statement, proof, log_rows)
}

/// [`verify`] for either variant ([`super::Variant`]).
pub fn verify_with(
    variant: Variant,
    index: &Commitment,
    statement: &Statement,
    proof: &Proof,
    log_rows: usize,
) -> Result<(Commitments, Claims), VerifyError> {
    if !variant.supported(log_rows) {
        return Err(VerifyError::Shape);
    }
    if !crate::statement::key_is_empty(&statement.piop) {
        return Err(VerifyError::Key);
    }
    let mut stream = Stream {
        chain: VerifierChain::new(seed_with(variant, index, statement), proof),
        statement: *statement,
    };
    let reduced = reduce_with(variant, &mut stream, log_rows)?;
    let commitment = |root: &[F192; 2], ood: F192| -> Result<Commitment, VerifyError> {
        let root: Root = halves_root(root).map_err(VerifyError::Transcript)?;
        Ok(Commitment { root, ood })
    };
    let claim = |(point, value)| Claim { point, value };
    Ok((
        Commitments {
            witness: commitment(&reduced.roots[0], reduced.oods[0])?,
            table: commitment(&reduced.roots[1], reduced.oods[1])?,
        },
        Claims {
            witness: claim(reduced.witness),
            wiring: claim(reduced.wiring),
            copy: claim(reduced.copy),
        },
    ))
}

/// The openings of the three claims, one each (plain WHIR: v5z's layouts make them zero knowledge, v5p's are not).
pub struct Openings(pub [opening::Proof; 3]);

/// Open the claims on the tables the proof committed and the index. The tables are taken by value: `W` and `T` are
/// opened **exactly once each** (`docs/membership.md`: the zero-knowledge theorems cover one opening a commitment, a second
/// opening of either at another point would show more than the masks hide). [`super::prover::Tables`] is opaque and
/// not `Clone`, and nothing else in the crate's API opens a table, so `W` and `T` cannot be opened twice through it.
/// Each table is freed as its opening is done with it (its words and tree once its level-0 queries are answered),
/// `T` first, then the index, then `W`, whose words are made again for it.
pub fn open(tables: super::prover::Tables, claims: &Claims, index: &Index) -> Openings {
    let super::prover::Tables {
        witness,
        w_data,
        key,
        table,
    } = tables;
    let t = tracing::info_span!("open T").in_scope(|| opening::open_once(table, &claims.copy));
    // `T`'s freed words, tree and buffers returned to the system before `W`'s words are made again: the allocator
    // would keep them resident (`prover_alloc::release`).
    prover_alloc::release();
    let i = tracing::info_span!("open index").in_scope(|| index.open(&claims.wiring));
    let words = tracing::info_span!("W layout").in_scope(|| super::layout::committed_witness(&w_data, &key));
    drop(w_data);
    let w = tracing::info_span!("open W").in_scope(|| opening::open_once(witness.with_words(words), &claims.witness));
    Openings([w, i, t])
}

/// Open the plain variant's claims (no zero knowledge, so nothing limits the openings; one each here), each table
/// freed as its opening is done with it: `W` first (its words would otherwise sit on top of `T`'s opening, the peak),
/// then the index, then `T`.
pub fn open_plain(tables: super::prover::TablesPlain, claims: &Claims, index: &Index) -> Openings {
    let super::prover::TablesPlain { witness, table } = tables;
    let w = tracing::info_span!("open W").in_scope(|| opening::open_once(witness, &claims.witness));
    prover_alloc::release();
    let i = tracing::info_span!("open index").in_scope(|| index.open(&claims.wiring));
    let t = tracing::info_span!("open T").in_scope(|| opening::open_once(table, &claims.copy));
    Openings([w, i, t])
}

/// A fingerprint of a proof and its openings: the Keccak-256 of every scalar of the proof and every byte of the
/// openings, each list after its length. Two provers that agree on it made the same proof.
pub fn digest(proof: &Proof, openings: &Openings) -> [u8; 32] {
    let mut bytes = vec![];
    let scalars = |bytes: &mut Vec<u8>, xs: &[F192]| {
        bytes.extend_from_slice(&(xs.len() as u64).to_le_bytes());
        for x in xs {
            for limb in [x.c0, x.c1, x.c2] {
                bytes.extend_from_slice(&limb.to_le_bytes());
            }
        }
    };
    scalars(&mut bytes, &proof.stream);
    for opening in &openings.0 {
        bytes.extend_from_slice(&(opening.len() as u64).to_le_bytes());
        bytes.extend_from_slice(opening);
    }
    primitives::hash::hash(&bytes)
}

/// Check v5z's three openings against the commitments they name ([`verify_openings_with`]).
pub fn verify_openings(
    log_rows: usize,
    index: &Commitment,
    commitments: &Commitments,
    claims: &Claims,
    openings: &Openings,
) -> Result<(), OpeningError> {
    verify_openings_with(Variant::Zk, log_rows, index, commitments, claims, openings)
}

/// Check either variant's three openings against the commitments they name.
pub fn verify_openings_with(
    variant: Variant,
    log_rows: usize,
    index: &Commitment,
    commitments: &Commitments,
    claims: &Claims,
    openings: &Openings,
) -> Result<(), OpeningError> {
    if !variant.supported(log_rows) {
        return Err(OpeningError::WhirShape);
    }
    for ((on, claim), proof) in claims.on(index, commitments).into_iter().zip(&openings.0) {
        opening::verify(&on, claim, proof)?;
    }
    Ok(())
}
