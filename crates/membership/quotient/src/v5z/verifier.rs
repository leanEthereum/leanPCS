// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's verifier: the proof's stream replayed down to three PCS claims (`docs/membership/V5Z.md` §2), and their
//! openings.
//!
//! **Transcript** (the Keccak-256 chain of [`crate::transcript`], label [`label`]):
//! `W` (root, answer) → `α` → `T` (root, answer) → `s` → `X, C, Y, V, next_u, next_v` → `c_0, c_23, r`.
//!
//! **Claims**, `p_k = w_k(s) / (1 + w_k(s))` the coordinates of `s` in the novel basis (`k < m − 1`):
//! - **witness**, on `W` at [`pcs_claim::mask::embed_point`]`(c_0, p_1 .. p_{m−2}, c_23)`: the value
//!   `N' [(1 + c_23)((1 + c_0) A_u + c_0 B_u) + c_23 ((1 + c_0) A_v + c_0 B_v)]`, `ũ(y) = A_u(w_1) + y B_u(w_1)`, so
//!   `B_u = X + C`, `A_u = (1 + s) X + s C` (`ṽ`: `Y`, `V`), `N' = Π_{1 ≤ k < m−1} 1/(1 + w_k(s))`;
//! - **wiring**, on the index at `(p_0 .. p_{m−2}, r)`: `N ((1 + r) next_u + r next_v)`, `N = Π_{k < m−1}
//!   1/(1 + w_k(s))`;
//! - **copy**, on `T` at `(p_0 .. p_{x''−1}, ε_0, ε_1, 0, p_{x''} .. p_{m−2}, ζ/(1 + ζ), κ)`, `ε_0 = Y^2/(1 + Y^2)`,
//!   `ε_1 = Y/(1 + Y)` (the limbs' weights), `ζ = Z'(s) s`, `κ = D_u D_v(s) / (ζ + D_u D_v(s))`: it reads
//!   `ε N/(1 + ζ) · s Z' (q + (D_u D_v / (s Z')) P)(s) / (ζ + D_u D_v)`, and the verifier sets it to
//!   `ε N/(1 + ζ) · s · rest(s) / (ζ + D_u D_v(s))` (`ε = 1/((1 + Y)(1 + Y^2))`), `rest = X S_u D_v + Y S_v D_u +
//!   Y^3 [(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G]`, `G = Y + V + C + X C`.
//!
//! The verifier checks one nonzero product (`VerifyError::Degenerate` otherwise): of the inverted `1 + w_k(s)`,
//! `1 + ζ`, `ζ + D_u D_v`, `s + p_k` (the pins), and of `s` and `Z'(s)`. It does not reject `s ∈ K`: soundness does
//! not need it, and zero knowledge counts `Pr[s ∈ K] = 2^-128` in its `ε_rev` (`V5Z_HIDING.md`).

use fiat_shamir::merkle::Hash;
use primitives::field::{F64, F192};

use super::circuit::{pins, rows_vanishing};
use super::index::Index;
use super::{NAME, supported};
use crate::circuit::{PUBLIC_ROWS, PUBLIC_WORDS, anchor_values};
use crate::domain::point;
use crate::opening::{self, Claim, Codeword, Commitment, Committed, PcsClaim};
use crate::scalar::{Channel, Scalar, Stream, VerifyError, inverse};
use crate::statement::Statement;
use crate::transcript::{Proof, VerifierChain, halves_root};

/// The transcript's seed: [`NAME`], the index commitment (root and answer), the statement.
pub fn label(index: &Commitment, statement: &Statement) -> Vec<u8> {
    [
        NAME,
        &index.root,
        &pcs_claim::element_bytes(index.ood),
        &statement.y,
        &statement.root,
    ]
    .concat()
}

/// Where the scalars sit in a proof's stream.
pub mod stream {
    pub const WITNESS_ROOT: usize = 0;
    pub const WITNESS_OOD: usize = 2;
    pub const TABLE_ROOT: usize = 3;
    pub const TABLE_OOD: usize = 5;
    /// `X, C, Y, V` from here.
    pub const ROW_VALUES: usize = 6;
    /// `next_u, next_v` from here.
    pub const NEXT: usize = 10;
    pub const LEN: usize = 12;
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
    if !supported(log_rows) {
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
    let mut revealed = [s; 6];
    for value in &mut revealed {
        *value = channel.next().map_err(transcript)?;
    }
    let [x, c, y, v, next_u, next_v] = revealed;
    let c0 = channel.sample();
    let c23 = channel.sample();
    let r = channel.sample();
    channel.finish().map_err(transcript)?;

    // w_k(s), k ≤ h: w_h = Z'(s).
    let mut w = vec![s];
    for k in 0..h {
        w.push(w[k] * w[k] + w[k]);
    }
    let z = w[h];
    let zeta = z * s;
    let gamma = base(point(1 << h));
    let (du, dv) = ((alpha + s) * (alpha + next_u), (alpha + s + gamma) * (alpha + next_v));
    let dd = du * dv;
    let (pin_points, lambda) = pins();

    // One inversion: 1 + w_k (k < h), 1 + ζ, ζ + D_u D_v, s + p_k; s and Z'(s) only checked nonzero.
    let mut denominators: Vec<S> = w[..h].iter().map(|&w| one + w).collect();
    denominators.extend([one + zeta, zeta + dd]);
    denominators.extend(pin_points.iter().map(|&p| s + base(p)));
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

    // The witness claim.
    let (bu, bv) = (x + c, y + v);
    let (au, av) = (x + s * bu, y + s * bv);
    let c01 = one + c0;
    let witness_value = n_rest * ((one + c23) * (c01 * au + c0 * bu) + c23 * (c01 * av + c0 * bv));
    let witness_point = [&[c0][..], &p[1..h], &[c23]].concat();

    // The wiring claim.
    let wiring_value = n_all * ((one + r) * next_u + r * next_v);
    let wiring_point = [&p[..h], &[r][..]].concat();

    // The copy claim: rest(s).
    let gate = y + v + c + x * c;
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
        + y * (s + gamma + next_v) * du
        + S::constant(y3()) * (z * pinned * dv + z_rows_next * gate);
    let ([e0, e1], scale) = limb_coordinates();
    let copy_value = S::constant(scale) * n_all * zeta_inverse * s * rest * copy_inverse;
    let kappa = dd * copy_inverse;
    let copy_point = [
        &p[..xb],
        &[S::constant(e0), S::constant(e1), zero],
        &p[xb..h],
        &[zeta * zeta_inverse, kappa],
    ]
    .concat();

    Ok(Reduced {
        roots: [witness_root, table_root],
        oods: [witness_ood, table_ood],
        witness: (embed_point(&witness_point), witness_value),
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
    if !supported(log_rows) {
        return Err(VerifyError::Shape);
    }
    let mut stream = Stream {
        chain: VerifierChain::new(&label(index, statement), proof),
        statement: *statement,
    };
    let reduced = reduce(&mut stream, log_rows)?;
    let commitment = |root: &[F192; 2], ood: F192| -> Result<Commitment, VerifyError> {
        let root: Hash = halves_root(root).map_err(VerifyError::Transcript)?;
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

/// The openings of the three claims, one each (plain WHIR: the layouts make them zero knowledge).
pub struct Openings(pub [opening::Proof; 3]);

/// Open the claims on the tables the proof committed and the index. The tables are taken by value: `W` and `T` are
/// opened **exactly once each** (`V5Z.md` §2: the zero-knowledge theorems cover one opening a commitment, a second
/// opening of either at another point would show more than the masks hide). [`super::prover::Tables`] is opaque and
/// not `Clone`, and nothing else in the crate's API opens a table, so `W` and `T` cannot be opened twice through it.
/// Each table is freed as its opening is done with it (its words and tree once its level-0 queries are answered),
/// `T` first, then the index, then `W`, whose words are made again for it.
pub fn open(tables: super::prover::Tables, claims: &Claims, index: &Index) -> Openings {
    let index: &Committed = index.commit();
    let super::prover::Tables {
        witness,
        w_data,
        key,
        table,
    } = tables;
    let t = tracing::info_span!("open T").in_scope(|| opening::open_once(table, &claims.copy));
    let i = tracing::info_span!("open index").in_scope(|| opening::open(index, &claims.wiring, Codeword::Keep));
    let words = tracing::info_span!("W layout").in_scope(|| super::layout::masked_witness(&w_data, &key));
    drop(w_data);
    let w = tracing::info_span!("open W").in_scope(|| opening::open_owned(words, witness, &claims.witness));
    Openings([w, i, t])
}

/// A fingerprint of a proof and its openings: the Keccak-256 of every scalar, row word and digest they carry, each
/// list after its length. Two provers that agree on it made the same proof.
pub fn digest(proof: &Proof, openings: &Openings) -> Hash {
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
        scalars(&mut bytes, &opening.stream);
        bytes.extend_from_slice(&(opening.merkle.len() as u64).to_le_bytes());
        for paths in &opening.merkle {
            bytes.extend_from_slice(&(paths.leaf_data.len() as u64).to_le_bytes());
            for row in &paths.leaf_data {
                bytes.extend_from_slice(&(row.len() as u64).to_le_bytes());
                row.iter()
                    .for_each(|word| bytes.extend_from_slice(&word.0.to_le_bytes()));
            }
            bytes.extend_from_slice(&(paths.sibling_hashes.len() as u64).to_le_bytes());
            paths
                .sibling_hashes
                .iter()
                .for_each(|hash| bytes.extend_from_slice(hash));
        }
    }
    primitives::hash::hash(&bytes)
}

/// Check the three openings against the commitments they name.
pub fn verify_openings(
    log_rows: usize,
    index: &Commitment,
    commitments: &Commitments,
    claims: &Claims,
    openings: &Openings,
) -> Result<(), verifier::VerifierError> {
    if !supported(log_rows) {
        return Err(verifier::VerifierError::WhirShape);
    }
    for ((on, claim), proof) in claims.on(index, commitments).into_iter().zip(&openings.0) {
        opening::verify(&on, claim, proof)?;
    }
    Ok(())
}
