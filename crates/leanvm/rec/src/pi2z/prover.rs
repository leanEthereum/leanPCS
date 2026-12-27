// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sumcheck π2's prover (`docs/pi2z.md`; the verifier: [`super::verifier`]):
//!
//! 1. `W` (the witness, `2^m` words) committed; `α, γ`;
//! 2. every position's push `P` and the helper `H = W / (α + id) + P / (α + σ)` (one batched inversion), committed as
//!    three limbs; `τ, λ`;
//! 3. the sumcheck of `g = eq(ϱ, ·)(H A S + W S + A P) + λ H` (`ϱ_j = τ^{2^j}`): the role variables on the tables
//!    (`P` a table: each position's push is the value at its tag, a port's its public term), the first by `Z`'s
//!    zeros on the cube; then the row variables, the pushes as the rows' formulas of their cells (each kind of row one
//!    quadratic form weighed by `eq(ρ_k, ·)`, [`Form`]), mixed by the multilinear indicators of the rows' kinds where a
//!    fold mixes rows of two kinds ([`Mix`]);
//! 4. the row's cells at the point and `σ(ρ)`; `ρ'`; the three claims, one opening each.

use std::time::Instant;

use leanvm_statement::field::E;
use leanvm_statement::transcript::{ChainWriter, Checks, Iv, squares};
use pcs_claim::lean_pcs::{Committed, PcsClaim, Root as Hash};
use primitives::field::{F64, F64x8, F192, F192Unreduced, F192x8, Prod8};
use quotient::domain::{beta, point};

use super::verifier::ZSpec;
use crate::circuit::spec::CallWord;
use crate::pi2::circuit::{Circuit, Formula, Lin, NONE, Read, gamma_powers};
use crate::pi2::one_setup::{self, GSetup, ReducedOne, SetupStack};
use crate::pi2::prover::{Openings, PublicValue, public_scalars};
use crate::pi2::verifier::{Fold, Pi2Stack, Reduced, Spec, claim, public_input_of, seed, verify};

/// `W`'s and `H`'s codewords kept from their commitments to their openings (which otherwise encode the rows their
/// first queries open again): the same proofs.
const KEEP_CODEWORDS: bool = false;

/// The setup: `σ`'s table, the push tags `ω_{σ(i)}` (`2^m` words), committed; its tree alone kept, as the quotient
/// π2's (each opening encodes the rows its first queries open again). With one setup commitment (p6,
/// `pi2::one_setup`), `σ`'s table is a block of `G` and not committed here ([`Setup::uncommitted`]).
pub struct Setup {
    oracle: Option<pcs_claim::Oracle>,
    /// `σ`'s table, or with one setup commitment `G`'s whole stack, `σ`'s from `at` ([`one_setup::SetupStack`]).
    words: Vec<F64>,
    at: usize,
    n: usize,
    /// The rows' kinds, the ports' positions.
    prepared: Prepared,
}

impl Setup {
    pub fn new(circuit: &Circuit) -> Self {
        let z = ZSpec::of(circuit);
        let words: Vec<F64> = parallel::map_collect(circuit.n(), |i| point(circuit.sigma[i] as usize));
        let (oracle, words) = pcs_claim::lean_pcs::commit_leading(words, z.stack_vars()[2], false).into_parts();
        Self {
            oracle: Some(oracle),
            words,
            at: 0,
            n: circuit.n(),
            prepared: Prepared::new(circuit),
        }
    }

    /// `σ`'s table and the prover's per-circuit data, `σ` not committed (it is `G`'s block, `pi2::one_setup::GSetup`).
    pub fn uncommitted(circuit: &Circuit) -> Self {
        Self {
            oracle: None,
            words: parallel::map_collect(circuit.n(), |i| point(circuit.sigma[i] as usize)),
            at: 0,
            n: circuit.n(),
            prepared: Prepared::new(circuit),
        }
    }

    fn oracle(&self) -> &pcs_claim::Oracle {
        self.oracle.as_ref().expect("σ committed on its own (not one setup commitment)")
    }

    pub fn root(&self) -> Hash {
        self.oracle().root
    }

    pub fn ood(&self) -> F192 {
        self.oracle().ood
    }

    /// `σ`'s table.
    pub fn words(&self) -> &[F64] {
        &self.words[self.at..self.at + self.n]
    }

    pub fn open(&self, claim: &PcsClaim) -> pcs_claim::lean_pcs::Proof {
        self.oracle().open(&self.words, claim)
    }
}

impl SetupStack for Setup {
    fn sigma_words(&self) -> &[F64] {
        self.words()
    }

    fn stack_words(&self) -> &[F64] {
        &self.words
    }

    fn adopt(&mut self, stack: Vec<F64>, at: usize) {
        assert!(self.oracle.is_none(), "an uncommitted setup's words");
        let n = self.words.len();
        assert!(stack[at..].len() >= n && stack[at..at + n] == self.words[..], "σ's words at `at`");
        self.words = stack;
        self.at = at;
    }
}

/// A proof: the stream, the roots (`W`'s, `H`'s), the commitments the openings need, the verifier's reduction.
pub struct Proved {
    pub stream: Vec<u8>,
    pub roots: [Hash; 2],
    pub witness: Committed,
    pub helper: Committed,
    pub reduced: Reduced<E>,
    /// With one setup commitment ([`prove_line`]): `G`'s claim, the line's at `s*`.
    pub g: Option<(Vec<E>, E)>,
    pub timings: Vec<(&'static str, f64)>,
}

type U = F192Unreduced;

/// The widest row the prover takes (S32's).
const MAX_WIDTH: usize = 32;

#[inline]
fn mul(a: F192, b: F192) -> U {
    a.mul_unreduced(b)
}

#[inline]
fn mulk(a: F192, k: F64) -> U {
    a.mul_base_unreduced(k)
}

fn u_zero<const N: usize>() -> [U; N] {
    [U::ZERO; N]
}

/// `Σ` of per-index arrays of unreduced products, reduced.
fn sum_rounds<const N: usize>(count: usize, f: impl Fn(usize, &mut [U; N]) + Sync) -> [F192; N] {
    parallel::fold_reduce(
        count,
        u_zero::<N>,
        |acc, i| f(i, acc),
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    )
    .map(U::reduce)
}

/// The table's lowest variable bound to `x`.
fn fold(table: &[F192], x: F192) -> Vec<F192> {
    let half = table.len() / 2;
    if !half.is_multiple_of(8) {
        return parallel::map_collect(half, |j| {
            let (lo, hi) = (table[2 * j], table[2 * j + 1]);
            lo + x * (lo + hi)
        });
    }
    let x8 = F192x8::splat(x);
    let mut out = vec![F192::ZERO; half];
    parallel::chunks_mut(&mut out, 1 << 10, |c, chunk| {
        for (k, block) in chunk.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            let (lo, hi) = pairs8(table, (c << 7) + k);
            block.copy_from_slice(&(lo + x8 * (lo + hi)).to_array());
        }
    });
    out
}

/// The eight pairs `8b .. 8b + 8` of a table: their low and high entries, lane by lane.
#[inline]
fn pairs8(t: &[F192], b: usize) -> (F192x8, F192x8) {
    let at = |k: usize| F192x8::from_array(t[k..k + 8].try_into().expect("eight"));
    F192x8::even_odd(at(16 * b), at(16 * b + 8))
}

/// A round of the sumcheck sent and its challenge drawn: the round's polynomial is
/// `s(X) = prefix (e + X) q(X) + λ (h_0 + X h_1)` (`e = 1 + ϱ_i`: `eq(ϱ_i, X) = e + X`), its coefficients `c_0, c_2, …`
/// sent (the verifier makes `c_1` from the claim).
struct Rounds {
    writer: ChainWriter,
    prefix: F192,
    claim: F192,
    lambda: F192,
    /// The witness is one (`prove`'s `check`): each round's sum is then the claim. (The pushes are taken from `w` at the
    /// tags in the role rounds and from the rows' formulas in the row rounds, which differ for a `w` that is not one.)
    honest: bool,
}

impl Rounds {
    fn send(&mut self, e: F192, q: &[F192], h: [F192; 2]) -> F192 {
        let mut c = vec![F192::ZERO; q.len() + 1];
        for (t, &qt) in q.iter().enumerate() {
            let p = self.prefix * qt;
            c[t] += e * p;
            c[t + 1] += p;
        }
        c[0] += self.lambda * h[0];
        c[1] += self.lambda * h[1];
        debug_assert!(
            !self.honest || c[1..].iter().fold(F192::ZERO, |a, &x| a + x) == self.claim,
            "the round's sum is the claim"
        );
        self.writer.send(E::from(c[0]));
        c[2..].iter().for_each(|&x| self.writer.send(E::from(x)));
        let x = F192::from(self.writer.sample());
        self.claim = c.iter().rev().fold(F192::ZERO, |acc, &k| acc * x + k);
        self.prefix *= e + x;
        x
    }
}

/// `Z = H A S + W S + A P` on a pair of entries as a cubic in the bound variable: `A = a_0 + β X`, the others the
/// lines through the pair's values. Its four coefficients, unreduced, weighed by `weight`.
#[allow(clippy::too_many_arguments)]
#[inline]
fn z_cubic(
    weight: F192,
    h: [F192; 2],
    a0: F192,
    beta: F64,
    s: [F192; 2],
    w: [F192; 2],
    p: [F192; 2],
    acc: &mut [U; 4],
) {
    let (dh, ds, dw, dp) = (h[0] + h[1], s[0] + s[1], w[0] + w[1], p[0] + p[1]);
    let as0 = a0 * s[0];
    let as1 = (mul(a0, ds) ^ mulk(s[0], beta)).reduce();
    let as2 = ds.mul_base(beta);
    let z0 = (mul(h[0], as0) ^ mul(w[0], s[0]) ^ mul(a0, p[0])).reduce();
    let z1 = (mul(h[0], as1) ^ mul(dh, as0) ^ mul(w[0], ds) ^ mul(dw, s[0]) ^ mul(a0, dp) ^ mulk(p[0], beta)).reduce();
    let z2 = (mul(h[0], as2) ^ mul(dh, as1) ^ mul(dw, ds) ^ mulk(dp, beta)).reduce();
    let z3 = dh * as2;
    for (a, z) in acc.iter_mut().zip([z0, z1, z2, z3]) {
        *a ^= mul(weight, z);
    }
}

/// A kind's pushes weighed by `eq(ρ_k, ·)` (`Q_T(c) = Σ_k eq(ρ_k, k)(F_{T_k}(c) + c_k)`) as a quadratic form in the row's
/// cells: a constant, the cells' coefficients, the products of two cells, and the other products (of linear forms).
#[derive(Default)]
struct Form {
    constant: F192,
    linear: Vec<(usize, F192)>,
    simple: Vec<(usize, usize, F192)>,
    general: Vec<(F192, Lin, Lin)>,
}

impl Form {
    fn of(roles: &[(usize, usize)], formulas: &[Formula], eqk: &[F192], gammas: &[F192]) -> Self {
        let width = eqk.len();
        let mut linear = vec![F192::ZERO; width];
        let mut constant = F192::ZERO;
        let mut simple: std::collections::BTreeMap<(usize, usize), F192> = Default::default();
        let mut general = Vec::new();
        let single = |l: &Lin| match (&l.terms[..], l.constant) {
            ([(c, cell)], None) if c.is_base() => Some((F64(c.value[0]), *cell as usize)),
            _ => None,
        };
        for &(k, f) in roles {
            let weight = eqk[k];
            let f = &formulas[f];
            linear[k] += weight;
            for (c, cell) in &f.lin.terms {
                linear[*cell as usize] += weight * c.eval(gammas);
            }
            if let Some(c) = f.lin.constant {
                constant += weight * c.eval(gammas);
            }
            for (c, a, b) in &f.products {
                let coefficient = weight * c.eval(gammas);
                match (single(a), single(b)) {
                    (Some((ka, ca)), Some((kb, cb))) => {
                        *simple.entry((ca.min(cb), ca.max(cb))).or_default() += coefficient.mul_base(ka * kb);
                    }
                    _ => general.push((coefficient, a.clone(), b.clone())),
                }
            }
        }
        Self {
            constant,
            linear: linear.into_iter().enumerate().filter(|(_, c)| !c.is_zero()).collect(),
            simple: simple
                .into_iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|((a, b), c)| (a, b, c))
                .collect(),
            general,
        }
    }

    /// The form on the line `c + X d` (cells in `K`): its three coefficients.
    fn on_line_k(&self, c: &[F64], d: &[F64], gammas: &[F192]) -> [F192; 3] {
        let mut q = [U::ZERO; 3];
        for &(j, l) in &self.linear {
            q[0] ^= mulk(l, c[j]);
            q[1] ^= mulk(l, d[j]);
        }
        for &(a, b, k) in &self.simple {
            let p0 = c[a] * c[b];
            let p2 = d[a] * d[b];
            let p1 = (c[a] + d[a]) * (c[b] + d[b]) + p0 + p2;
            q[0] ^= mulk(k, p0);
            q[1] ^= mulk(k, p1);
            q[2] ^= mulk(k, p2);
        }
        let mut q = q.map(U::reduce);
        q[0] += self.constant;
        if !self.general.is_empty() {
            let ce: Vec<F192> = c.iter().map(|&x| F192::from(x)).collect();
            let de: Vec<F192> = d.iter().map(|&x| F192::from(x)).collect();
            self.general_on_line(&ce, &de, gammas, &mut q);
        }
        q
    }

    /// The form on the line `c + X d` (cells in `E`).
    fn on_line(&self, c: &[F192], d: &[F192], gammas: &[F192]) -> [F192; 3] {
        let mut q = [U::ZERO; 3];
        for &(j, l) in &self.linear {
            q[0] ^= mul(l, c[j]);
            q[1] ^= mul(l, d[j]);
        }
        for &(a, b, k) in &self.simple {
            let p0 = c[a] * c[b];
            let p2 = d[a] * d[b];
            let p1 = (c[a] + d[a]) * (c[b] + d[b]) + p0 + p2;
            q[0] ^= mul(k, p0);
            q[1] ^= mul(k, p1);
            q[2] ^= mul(k, p2);
        }
        let mut q = q.map(U::reduce);
        q[0] += self.constant;
        self.general_on_line(c, d, gammas, &mut q);
        q
    }

    fn general_on_line(&self, c: &[F192], d: &[F192], gammas: &[F192], q: &mut [F192; 3]) {
        for (k, a, b) in &self.general {
            let bare = |l: &Lin| Lin {
                terms: l.terms.clone(),
                constant: None,
            };
            let (a0, b0) = (a.eval(&|i| c[i], gammas), b.eval(&|i| c[i], gammas));
            let (ad, bd) = (bare(a).eval(&|i| d[i], gammas), bare(b).eval(&|i| d[i], gammas));
            q[0] += *k * a0 * b0;
            q[1] += *k * (a0 * bd + ad * b0);
            q[2] += *k * ad * bd;
        }
    }
}

/// The kinds of the folded rows: one kind of weight one (`NONE`: a row of forwards alone), or several weighed.
#[derive(Clone)]
enum Mix {
    Pure(u32),
    Mixed(Vec<(u32, F192)>),
}

impl Mix {
    fn weights(&self) -> Vec<(u32, F192)> {
        match self {
            Mix::Pure(NONE) => Vec::new(),
            Mix::Pure(t) => vec![(*t, F192::ONE)],
            Mix::Mixed(w) => w.clone(),
        }
    }

    /// The pair `(m0, m1)` folded at `x`.
    fn fold(m0: &Mix, m1: &Mix, x: F192) -> Mix {
        if let (Mix::Pure(a), Mix::Pure(b)) = (m0, m1)
            && a == b
        {
            return Mix::Pure(*a);
        }
        let mut out: Vec<(u32, F192)> = m0.weights().into_iter().map(|(t, w)| (t, w + x * w)).collect();
        for (t, w) in m1.weights() {
            match out.iter_mut().find(|(s, _)| *s == t) {
                Some((_, v)) => *v += x * w,
                None => out.push((t, x * w)),
            }
        }
        Mix::Mixed(out)
    }
}

/// The rows' kinds: a kind is a row's formula of each role (or none).
fn kinds(circuit: &Circuit) -> (Vec<Vec<(usize, usize)>>, Vec<Mix>) {
    let (width, rows) = (circuit.width(), circuit.rows());
    let pair_of = circuit.pair_of();
    let mut index: std::collections::HashMap<Vec<u32>, u32> = Default::default();
    let mut roles = Vec::new();
    let mut mix = Vec::with_capacity(rows);
    for y in 0..rows {
        let key: Vec<u32> = (0..width)
            .map(|k| match pair_of[(y << circuit.log_row) + k] {
                NONE => NONE,
                p => circuit.pairs[p as usize].formula as u32,
            })
            .collect();
        if key.iter().all(|&f| f == NONE) {
            mix.push(Mix::Pure(NONE));
            continue;
        }
        let kind = *index.entry(key.clone()).or_insert_with(|| {
            roles.push(
                key.iter()
                    .enumerate()
                    .filter(|&(_, &f)| f != NONE)
                    .map(|(k, &f)| (k, f as usize))
                    .collect(),
            );
            (roles.len() - 1) as u32
        });
        mix.push(Mix::Pure(kind));
    }
    (roles, mix)
}

/// What the prover keeps of a circuit between proofs: its rows' kinds, the ports' positions.
struct Prepared {
    roles: Vec<Vec<(usize, usize)>>,
    mix: Vec<Mix>,
    /// Each position pushing outside `V_m` (a hole): its public term.
    ports: Vec<(usize, usize)>,
}

impl Prepared {
    fn new(circuit: &Circuit) -> Self {
        let (roles, mix) = kinds(circuit);
        let terms: std::collections::HashMap<u32, usize> =
            circuit.public.iter().enumerate().map(|(j, t)| (t.tag, j)).collect();
        let n = circuit.n();
        let ports = (0..n)
            .filter(|&i| circuit.sigma[i] as usize >= n)
            .map(|i| (i, terms[&circuit.sigma[i]]))
            .collect();
        Self { roles, mix, ports }
    }
}

/// Prove that `w` satisfies `circuit` with the public data `values` under the resolved claim `claim`, the pushes
/// taken from `w` itself (each position's push is the value at its tag, a port's its public term's): the proof of a
/// witness. With `check`, panics unless the claims hold (by evaluation; for the tests); without, a `w` that is not a
/// witness gets a proof whose claims are not all true.
#[allow(clippy::too_many_arguments)]
pub fn prove(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &Iv,
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
    check: bool,
) -> Proved {
    prove_line(circuit, spec, setup, iv, claim, values, w, check, None)
}

/// [`prove`], and with `line = Some((g, f_call))` (one setup commitment, p6: `pi2::one_setup`) the stream ended by the
/// line through `F`'s claim (`f_call`, π1's claim the circuit does not hash) and the setup's on `G`: the coefficients
/// `c_2 … c_n` of `G`'s restriction to it, then `s*` (`one_setup::line_reduce`); [`Proved::g`] is `G`'s claim.
#[allow(clippy::too_many_arguments)]
pub fn prove_line(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &Iv,
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
    check: bool,
    line: Option<(&GSetup, &[CallWord])>,
) -> Proved {
    let z = spec.sumcheck.as_deref().expect("the sumcheck π2's spec");
    let prepared = &setup.prepared;
    let max_gamma = circuit.max_gamma();
    let (m, r, n) = (circuit.log_n, circuit.log_row, circuit.n());
    let width = 1usize << r;
    assert!(width <= MAX_WIDTH, "rows of at most {MAX_WIDTH}");
    let rows = n >> r;
    let beta = beta();
    assert_eq!(w.len(), n);
    let mut timings = vec![];
    let mut clock = Instant::now();
    let mut lap = |name: &'static str, timings: &mut Vec<(&'static str, f64)>| {
        timings.push((name, clock.elapsed().as_secs_f64()));
        clock = Instant::now();
    };
    let [wv, hv, _] = z.stack_vars();
    let public_input = public_input_of(claim).expect("π2's resolved claim");
    let mut writer = ChainWriter::new(seed(spec, iv, claim));
    for (read, value) in circuit.reads.iter().zip(values) {
        match (*read, *value) {
            (Read::Integer(bytes), PublicValue::Integer(x)) => writer.send_integer(x, bytes as usize),
            (Read::Root, PublicValue::Root(bytes)) => writer.send_root(&bytes),
            (Read::Scalar, PublicValue::Scalar(x)) => writer.send(E::from(x)),
            (Read::Hash, PublicValue::Hash(bytes)) => {
                for word in bytes.chunks(8) {
                    writer.send_integer(u64::from_be_bytes(word.try_into().expect("8 bytes")), 8);
                }
            }
            other => panic!("a public value of another kind than its read: {other:?}"),
        }
    }
    let public = public_scalars(&public_input, values);

    let witness = pcs_claim::lean_pcs::commit_leading(w.to_vec(), wv, KEEP_CODEWORDS);
    writer.send_root(&witness.root);
    writer.send(E::from(witness.ood));
    let &[alpha, gamma] = &writer.sample_wide(2)[..] else {
        unreachable!("a wide draw of two")
    };
    let [alpha, gamma] = [alpha, gamma].map(F192::from);
    lap("W: commit", &mut timings);

    // The pushes: the value at each position's tag (`K`), a port's public term (`E`, apart).
    let gammas = gamma_powers(gamma, circuit.max_gamma());
    let sigma = setup.words();
    let port_values = circuit.public_values(&public, gamma);
    // `H = (W S + P A) / (A S)`, `A = α + ω_i`, `S = α + σ_i`, `P` the value at the position's tag (a port's push
    // apart): one pass in runs of 4096, one inversion each, writing `H`'s three limbs and `P`.
    let pe: Vec<(usize, F192)> = prepared.ports.iter().map(|&(i, j)| (i, port_values[j])).collect();
    let mut limbs = vec![F64::ZERO; 3 * n];
    let mut pk = vec![F64::ZERO; n];
    {
        // Runs of 4096 positions, eight lanes of products each, one inversion a lane; `ω_i` by its run's base and
        // the low bits' table (`ω` is linear).
        const RUN: usize = 1 << 12;
        let low: Vec<F64> = (0..RUN.min(n)).map(point).collect();
        let (alpha8, alpha2) = (F192x8::splat(alpha), F192x8::splat(alpha * alpha));
        let (l0, rest) = limbs.split_at_mut(n);
        let (l1, l2) = rest.split_at_mut(n);
        parallel::map_reduce_chunks_mut(
            [l0, l1, l2, &mut pk[..]],
            [RUN; 4],
            Vec::new,
            || (),
            |prefix: &mut Vec<F192x8>, _, c, [o0, o1, o2, op]| {
                let base = c * RUN;
                let top = point(base);
                for (k, p) in op.iter_mut().enumerate() {
                    let t = circuit.sigma[base + k] as usize;
                    *p = if t < n { w[t] } else { F64::ZERO };
                }
                let a_s = |g: usize| -> ([F64; 8], [F64; 8]) {
                    (
                        std::array::from_fn(|l| top + low[8 * g + l]),
                        sigma[base + 8 * g..base + 8 * g + 8].try_into().expect("eight"),
                    )
                };
                // `(α + a)(α + s) = α² + α (a + s) + a s`.
                let d8 = |g: usize| {
                    let (a, s) = a_s(g);
                    let sum = F64x8::from_array(&std::array::from_fn(|l| a[l] + s[l]));
                    let product = F64x8::from_array(&std::array::from_fn(|l| a[l] * s[l]));
                    alpha2 + alpha8.mul_base_unreduced(sum).reduce_lanes() + F192x8::from(product)
                };
                let groups = o0.len() / 8;
                prefix.clear();
                let mut acc = F192x8::splat(F192::ONE);
                for g in 0..groups {
                    prefix.push(acc);
                    acc = acc * d8(g);
                }
                let mut inv = F192x8::from_array(&acc.to_array().map(F192::inv));
                for g in (0..groups).rev() {
                    let d_inv = inv * prefix[g];
                    inv = inv * d8(g);
                    let (a, s) = a_s(g);
                    let at = 8 * g;
                    let wp = F64x8::from_array(&std::array::from_fn(|l| w[base + at + l] + op[at + l]));
                    let rest = F64x8::from_array(&std::array::from_fn(|l| w[base + at + l] * s[l] + op[at + l] * a[l]));
                    let h = (d_inv * (alpha8.mul_base_unreduced(wp).reduce_lanes() + F192x8::from(rest))).to_array();
                    for l in 0..8 {
                        (o0[at + l], o1[at + l], o2[at + l]) = (F64(h[l].c0), F64(h[l].c1), F64(h[l].c2));
                    }
                }
            },
            |(), ()| (),
        );
        for &(i, p) in &pe {
            let h = F192::new(l0[i].0, l1[i].0, l2[i].0) + p * (alpha + F192::from(sigma[i])).inv();
            (l0[i], l1[i], l2[i]) = (F64(h.c0), F64(h.c1), F64(h.c2));
        }
    }
    lap("H: pushes, helper", &mut timings);
    let helper_committed = pcs_claim::lean_pcs::commit_leading(limbs, hv, KEEP_CODEWORDS);
    writer.send_root(&helper_committed.root);
    writer.send(E::from(helper_committed.ood));
    let &[tau, lambda] = &writer.sample_wide(2)[..] else {
        unreachable!("a wide draw of two")
    };
    let [tau, lambda] = [tau, lambda].map(F192::from);
    let public_side = spec.port_terms.iter().fold(F192::ZERO, |acc, j| {
        acc + j.value.eval(&|c| public[c], &gammas) * (alpha + F192::from(point(j.tag as usize))).inv()
    });
    lap("H: commit", &mut timings);

    let zero_point: Vec<F192> = squares(E::from(tau), m).into_iter().map(F192::from).collect();
    let eq_y = primitives::multilinear::eq_table(&zero_point[r..]);
    let mut rounds = Rounds {
        writer,
        prefix: F192::ONE,
        claim: lambda * public_side,
        lambda,
        honest: check,
    };
    let mut rho: Vec<F192> = Vec::with_capacity(m);
    let mut c_id = F192::ZERO;

    // Round 0 (role bit 0, `β_0 = 1`): on the cube `Z = H A S + W S + A P` is zero at both ends of every pair (`H` is
    // made from `W` and `P` there), so `Z(X) = X (X + 1)(r_0 + r_1 X)`: its `X²` and `X³` coefficients alone.
    let hw = helper_committed.words();
    let helper = |i: usize| F192::new(hw[i].0, hw[n + i].0, hw[2 * n + i].0);
    let (q, hs) = {
        let eqlow = primitives::multilinear::eq_table(&zero_point[1..r]);
        let per_row = width / 2;
        let ps: Vec<(usize, F192)> = pe.clone();
        let [z2, z3, h0, h1] = sum_rounds::<4>(rows, |y, acc| {
            let mut row = [U::ZERO; 2];
            let mut hsum = [F192::ZERO; 2];
            for jl in 0..per_row {
                let x0 = (y << r) + 2 * jl;
                let (h0, h1) = (helper(x0), helper(x0 + 1));
                let dh = h0 + h1;
                let ds = sigma[x0] + sigma[x0 + 1];
                let dw = w[x0] + w[x0 + 1];
                let dp = pk[x0] + pk[x0 + 1];
                // `A S`'s linear coefficient: `a_0 ds + s_0`, `a_0 = α + ω_{x0}`, `s_0 = α + σ_{x0}`.
                let as1 = alpha.mul_base(ds + F64::ONE) + F192::from(point(x0) * ds + sigma[x0]);
                let z3 = dh.mul_base(ds);
                let z2 = (mulk(h0, ds) ^ mul(dh, as1)).reduce() + F192::from(dw * ds + dp);
                row[0] ^= mul(eqlow[jl], z2);
                row[1] ^= mul(eqlow[jl], z3);
                hsum[0] += h0;
                hsum[1] += dh;
            }
            let e = eq_y[y];
            acc[0] ^= mul(e, row[0].reduce());
            acc[1] ^= mul(e, row[1].reduce());
            acc[2] ^= U::from(hsum[0]);
            acc[3] ^= U::from(hsum[1]);
        });
        // The ports' pushes (in `E`, not in `pk`): their `A P` terms.
        let mut z2 = z2;
        for &(i, p) in &ps {
            let x0 = i & !1;
            let weight = eqlow[(x0 & (width - 1)) >> 1] * eq_y[i >> r];
            // `dp` gains `p`: `X² += β_0 dp` (the `A P` term's).
            z2 += weight * p;
        }
        ([F192::ZERO, z2 + z3, z2, z3], [h0, h1])
    };
    let x = rounds.send(F192::ONE + zero_point[0], &q, hs);
    rho.push(x);
    c_id += x.mul_base(beta[0]);
    let fold_k = |t: &[F64]| -> Vec<F192> {
        parallel::map_collect(n / 2, |j| {
            let (lo, hi) = (t[2 * j], t[2 * j + 1]);
            F192::from(lo) + x.mul_base(lo + hi)
        })
    };
    let mut h: Vec<F192> = parallel::map_collect(n / 2, |j| {
        let (lo, hi) = (helper(2 * j), helper(2 * j + 1));
        lo + x * (lo + hi)
    });
    let mut wc = fold_k(w);
    let mut s: Vec<F192> = {
        let mut s = fold_k(sigma);
        parallel::for_each_mut(&mut s, |_, v| *v += alpha);
        s
    };
    let mut p = fold_k(&pk);
    drop(pk);
    for &(i, value) in &pe {
        // `p` at the pair: `(1 + x) p_0 + x p_1` gains the port's value with its weight.
        p[i >> 1] += if i & 1 == 0 { value + x * value } else { x * value };
    }
    lap("sumcheck: role round 0", &mut timings);

    // The other role variables, on `E` tables, eight pairs at a time.
    for i in 1..r {
        let pairs = h.len() / 2;
        let eqrest = primitives::multilinear::eq_table(&zero_point[i + 1..]);
        let b = beta[i];
        let (q, hs) = if pairs.is_multiple_of(8) {
            let beta8 = F64x8::from_array(&[b; 8]);
            let base = alpha + c_id;
            let (acc, h0, h1) = parallel::fold_reduce(
                pairs / 8,
                || ([Prod8::ZERO; 4], F192x8::splat(F192::ZERO), F192x8::splat(F192::ZERO)),
                |(acc, hs0, hs1), blk| {
                    let a0 = F192x8::from_array(&std::array::from_fn(|l| {
                        base + F192::from(point((8 * blk + l) << (i + 1)))
                    }));
                    let ((h0, h1), (s0, s1)) = (pairs8(&h, blk), pairs8(&s, blk));
                    let ((w0, w1), (p0, p1)) = (pairs8(&wc, blk), pairs8(&p, blk));
                    let (dh, ds, dw, dp) = (h0 + h1, s0 + s1, w0 + w1, p0 + p1);
                    let as0 = a0 * s0;
                    let as1 = (a0.mul_unreduced(ds) ^ s0.mul_base_unreduced(beta8)).reduce_lanes();
                    let as2 = ds.mul_base_unreduced(beta8).reduce_lanes();
                    let z = [
                        (h0.mul_unreduced(as0) ^ w0.mul_unreduced(s0) ^ a0.mul_unreduced(p0)).reduce_lanes(),
                        (h0.mul_unreduced(as1)
                            ^ dh.mul_unreduced(as0)
                            ^ w0.mul_unreduced(ds)
                            ^ dw.mul_unreduced(s0)
                            ^ a0.mul_unreduced(dp)
                            ^ p0.mul_base_unreduced(beta8))
                        .reduce_lanes(),
                        (h0.mul_unreduced(as2)
                            ^ dh.mul_unreduced(as1)
                            ^ dw.mul_unreduced(ds)
                            ^ dp.mul_base_unreduced(beta8))
                        .reduce_lanes(),
                        dh * as2,
                    ];
                    let e = F192x8::from_array(eqrest[8 * blk..8 * blk + 8].try_into().expect("eight"));
                    for (a, z) in acc.iter_mut().zip(z) {
                        *a ^= e.mul_unreduced(z);
                    }
                    *hs0 = *hs0 + h0;
                    *hs1 = *hs1 + dh;
                },
                |(mut a, x0, x1), (b, y0, y1)| {
                    for (u, v) in a.iter_mut().zip(b) {
                        *u ^= v;
                    }
                    (a, x0 + y0, x1 + y1)
                },
            );
            let lanes = |v: F192x8| v.to_array().iter().fold(F192::ZERO, |a, &x| a + x);
            (acc.map(Prod8::reduce), [lanes(h0), lanes(h1)])
        } else {
            let [q0, q1, q2, q3, h0, h1] = sum_rounds::<6>(pairs, |j, acc| {
                let a0 = alpha + c_id + F192::from(point(j << (i + 1)));
                let pair = |t: &[F192]| [t[2 * j], t[2 * j + 1]];
                let hp = pair(&h);
                let mut row = [U::ZERO; 4];
                z_cubic(eqrest[j], hp, a0, b, pair(&s), pair(&wc), pair(&p), &mut row);
                for t in 0..4 {
                    acc[t] ^= row[t];
                }
                acc[4] ^= U::from(hp[0]);
                acc[5] ^= U::from(hp[0] + hp[1]);
            });
            ([q0, q1, q2, q3], [h0, h1])
        };
        let x = rounds.send(F192::ONE + zero_point[i], &q, hs);
        rho.push(x);
        c_id += x.mul_base(b);
        h = fold(&h, x);
        wc = fold(&wc, x);
        s = fold(&s, x);
        p = fold(&p, x);
    }
    drop(p);
    lap("sumcheck: role rounds", &mut timings);

    // The row variables: the pushes as the rows' formulas of their cells, by kinds.
    let eqk = primitives::multilinear::eq_table(&rho);
    let forms: Vec<Form> = prepared
        .roles
        .iter()
        .map(|roles| Form::of(roles, &circuit.formulas, &eqk, &gammas))
        .collect();
    let mut mix = prepared.mix.clone();
    let mut kappa: Vec<F192> = if z.kappa.is_empty() {
        Vec::new()
    } else {
        let mut k = vec![F192::ZERO; rows];
        for &(i, v) in &z.kappa {
            k[i >> r] += eqk[i & (width - 1)].mul_base(v);
        }
        k
    };
    let mut cells: Vec<F192> = Vec::new();
    for i in r..m {
        let pairs = h.len() / 2;
        let eqrest = primitives::multilinear::eq_table(&zero_point[i + 1..]);
        let b = beta[i];
        let first = i == r;
        let [q0, q1, q2, q3, q4, h0, h1] = sum_rounds::<7>(pairs, |u, acc| {
            // The kinds' pushes `Φ` on the pair's line (cubic).
            let mut phi = [F192::ZERO; 4];
            // The pair's cells and their differences, on the stack (rows of at most 32).
            let (mut dk, mut de) = ([F64::ZERO; MAX_WIDTH], [F192::ZERO; MAX_WIDTH]);
            let (ck, ce): (&[F64], &[F192]) = if first {
                let (c, c1) = (
                    &w[(2 * u) << r..(2 * u + 1) << r],
                    &w[(2 * u + 1) << r..(2 * u + 2) << r],
                );
                (0..width).for_each(|j| dk[j] = c[j] + c1[j]);
                (c, &[])
            } else {
                let c = &cells[(2 * u) * width..(2 * u + 1) * width];
                let c1 = &cells[(2 * u + 1) * width..(2 * u + 2) * width];
                (0..width).for_each(|j| de[j] = c[j] + c1[j]);
                (&[], c)
            };
            let mut on_line = |form: &Form, weight: Option<[F192; 2]>| {
                let q = if first {
                    form.on_line_k(ck, &dk[..width], &gammas)
                } else {
                    form.on_line(ce, &de[..width], &gammas)
                };
                match weight {
                    None => (0..3).for_each(|t| phi[t] += q[t]),
                    Some([w0, dw]) => {
                        for t in 0..3 {
                            phi[t] += w0 * q[t];
                            phi[t + 1] += dw * q[t];
                        }
                    }
                }
            };
            match (&mix[2 * u], &mix[2 * u + 1]) {
                (Mix::Pure(a), Mix::Pure(b)) if a == b => {
                    if *a != NONE {
                        on_line(&forms[*a as usize], None);
                    }
                }
                (m0, m1) => {
                    let mut kinds: Vec<(u32, [F192; 2])> = Vec::new();
                    for (t, v) in m0.weights() {
                        kinds.push((t, [v, F192::ZERO]));
                    }
                    for (t, v) in m1.weights() {
                        match kinds.iter_mut().find(|(s, _)| *s == t) {
                            Some((_, wt)) => wt[1] += v,
                            None => kinds.push((t, [F192::ZERO, v])),
                        }
                    }
                    for (t, [w0, w1]) in kinds {
                        on_line(&forms[t as usize], Some([w0, w0 + w1]));
                    }
                }
            }
            if !kappa.is_empty() {
                phi[0] += kappa[2 * u];
                phi[1] += kappa[2 * u] + kappa[2 * u + 1];
            }
            let (h0, h1) = (h[2 * u], h[2 * u + 1]);
            let (w0, w1) = (wc[2 * u], wc[2 * u + 1]);
            let (s0, s1) = (s[2 * u], s[2 * u + 1]);
            let (dh, dw, ds) = (h0 + h1, w0 + w1, s0 + s1);
            let a0 = alpha + c_id + F192::from(point(u << (i + 1)));
            // `P = W + Φ`; `Z = H A S + W S + A P`, `A = a_0 + b X`.
            let pf = [w0 + phi[0], dw + phi[1], phi[2], phi[3]];
            let as0 = a0 * s0;
            let as1 = (mul(a0, ds) ^ mulk(s0, b)).reduce();
            let as2 = ds.mul_base(b);
            let z = [
                (mul(h0, as0) ^ mul(w0, s0) ^ mul(a0, pf[0])).reduce(),
                (mul(h0, as1) ^ mul(dh, as0) ^ mul(w0, ds) ^ mul(dw, s0) ^ mul(a0, pf[1]) ^ mulk(pf[0], b)).reduce(),
                (mul(h0, as2) ^ mul(dh, as1) ^ mul(dw, ds) ^ mul(a0, pf[2]) ^ mulk(pf[1], b)).reduce(),
                (mul(dh, as2) ^ mul(a0, pf[3]) ^ mulk(pf[2], b)).reduce(),
                pf[3].mul_base(b),
            ];
            let e = eqrest[u];
            for t in 0..5 {
                acc[t] ^= mul(e, z[t]);
            }
            acc[5] ^= U::from(h0);
            acc[6] ^= U::from(dh);
        });
        let x = rounds.send(F192::ONE + zero_point[i], &[q0, q1, q2, q3, q4], [h0, h1]);
        rho.push(x);
        c_id += x.mul_base(b);
        h = fold(&h, x);
        wc = fold(&wc, x);
        s = fold(&s, x);
        if !kappa.is_empty() {
            kappa = fold(&kappa, x);
        }
        cells = if first {
            parallel::map_collect(pairs * width, |e| {
                let (u, j) = (e >> r, e & (width - 1));
                let (lo, hi) = (w[((2 * u) << r) + j], w[((2 * u + 1) << r) + j]);
                F192::from(lo) + x.mul_base(lo + hi)
            })
        } else {
            parallel::map_collect(pairs * width, |e| {
                let (u, j) = (e >> r, e & (width - 1));
                let (lo, hi) = (cells[(2 * u) * width + j], cells[(2 * u + 1) * width + j]);
                lo + x * (lo + hi)
            })
        };
        mix = parallel::map_collect(pairs, |u| Mix::fold(&mix[2 * u], &mix[2 * u + 1], x));
    }
    lap("sumcheck: row rounds", &mut timings);

    let Rounds { mut writer, .. } = rounds;
    match spec.fold {
        Fold::Values => {
            for &v in &cells[..width] {
                writer.send(E::from(v));
            }
            writer.send(E::from(s[0] + alpha));
        }
        Fold::Block => block_fold(z, &mut writer, &cells[..width], &rho, [alpha, gamma, s[0]], max_gamma),
    }
    let _fold = writer.sample();
    let (reduced, _) =
        verify(spec, iv, claim, &writer.stream, Checks::Enforce).expect("the verifier accepts its own stream");
    lap("the cells, σ(ρ)", &mut timings);
    // One setup commitment: the line on `G` from `F`'s claim to the setup's (`one_setup::line_reduce`'s prover).
    let g_claim = line.map(|(g, f_call)| {
        let f = one_setup::f_claim(spec, f_call, &reduced);
        let (a, b) = one_setup::line_ends(&f.0, &reduced.setup.0, g.vars());
        let to = |x: &[E]| -> Vec<F192> { x.iter().map(|&y| F192::from(y)).collect() };
        let (a, b) = (to(&a), to(&b));
        let c = one_setup::line_coefficients(g.words(setup), &a, &b);
        debug_assert!(!check || E::from(c[0]) == f.1, "ĝ(0) is F's claim's value");
        debug_assert!(
            !check || E::from(c.iter().fold(F192::ZERO, |acc, &x| acc + x)) == reduced.setup.1,
            "ĝ(1) is the setup's"
        );
        c[2..].iter().for_each(|&x| writer.send(E::from(x)));
        let s = F192::from(writer.sample());
        let point = a.iter().zip(&b).map(|(&x, &y)| E::from(x + s * (x + y))).collect();
        let value = c.iter().rev().fold(F192::ZERO, |acc, &k| acc * s + k);
        lap("G: the line", &mut timings);
        (point, E::from(value))
    });
    let proved = Proved {
        stream: writer.stream,
        roots: [witness.root, helper_committed.root],
        witness,
        helper: helper_committed,
        reduced,
        g: g_claim,
        timings,
    };
    if check {
        assert_eq!(
            claims_hold(&proved, setup),
            vec![true; 3],
            "the claims hold: the witness satisfies the circuit"
        );
        if let (Some((g, _)), Some(c)) = (line, &proved.g) {
            let (point, value) = crate::pi2::verifier::claim(c);
            assert_eq!(pcs_claim::evaluate_lanes(g.words(setup), &point), value, "G's claim holds");
        }
    }
    proved
}

/// The monomial coefficients of the polynomial of degree `< xs.len()` through `(xs[i], ys[i])`.
fn coefficients(xs: &[F192], ys: &[F192]) -> Vec<F192> {
    let n = xs.len();
    let mut out = vec![F192::ZERO; n];
    for i in 0..n {
        let (mut basis, mut denominator) = (vec![F192::ONE], F192::ONE);
        for j in (0..n).filter(|&j| j != i) {
            let mut next = vec![F192::ZERO; basis.len() + 1];
            for (k, &b) in basis.iter().enumerate() {
                next[k] += b * xs[j];
                next[k + 1] += b;
            }
            basis = next;
            denominator *= xs[i] + xs[j];
        }
        let scale = ys[i] * denominator.inv();
        for (o, b) in out.iter_mut().zip(basis) {
            *o += scale * b;
        }
    }
    out
}

/// The block fold's stream after the sumcheck (`super::verifier`, `Fold::Block`): the cubic `P(μ) = S W_p + A P_w`
/// on the half row's line `b(μ)` (the verifier's own last check at four points, interpolated), `x`, `b(x)`.
fn block_fold(
    z: &ZSpec,
    writer: &mut ChainWriter,
    v: &[F192],
    rho: &[F192],
    [alpha, gamma, s]: [F192; 3],
    max_gamma: usize,
) {
    use super::verifier::{block_cells, eq_table, kappa_at, pushes_at};
    let r = z.log_row;
    let half = 1usize << (r - 1);
    let e = |x: F192| E::from(x);
    let rho: Vec<E> = rho.iter().map(|&x| e(x)).collect();
    let (rho_k, rho_y) = rho.split_at(r);
    let eqk = eq_table(rho_k);
    let gammas = leanvm_statement::scalar::powers(e(gamma), max_gamma + 1);
    let a = rho
        .iter()
        .zip(beta())
        .fold(e(alpha), |acc, (&x, &b)| acc + E::new(b.0, 0, 0) * x);
    let kappa = kappa_at(z, &rho);
    let b_at = |mu: E| -> Vec<E> { (0..half).map(|j| e(v[j]) + mu * (e(v[j]) + e(v[j + half]))).collect() };
    let p_at = |mu: E| -> E {
        let (p, u, k) = block_cells(&b_at(mu), mu);
        let w_p = (0..1 << r).fold(E::default(), |acc, j| acc + eqk[j] * p[j]);
        e(s) * w_p + a * (pushes_at(z, &eqk, rho_y, &p, &gammas, Some((&u, k))) + k * kappa)
    };
    let one = E::new(1, 0, 0);
    let g = E::new(2, 0, 0);
    let xs = [E::default(), one, g, g + one];
    let ys = xs.map(p_at);
    let c = coefficients(&xs.map(F192::from), &ys.map(F192::from));
    c.iter().for_each(|&x| writer.send(e(x)));
    let x = writer.sample();
    debug_assert_eq!(
        e(c[0]) + x * (e(c[1]) + x * (e(c[2]) + x * e(c[3]))),
        p_at(x),
        "the block fold's cubic"
    );
    b_at(x).into_iter().for_each(|y| writer.send(y));
}

/// π2's claims in the contract's order (`W`, the setup, `H`), each a leanPCS claim on its commitment.
pub fn claims(z: &ZSpec, reduced: &Reduced<E>, roots: &[Hash; 2], setup_root: &Hash, setup_ood: F192) -> Vec<PcsClaim> {
    let [wv, hv, sv] = z.stack_vars();
    let pcs = |vars: usize, root: &Hash, ood: F192, c: &(Vec<E>, E)| {
        let (point, value) = claim(c);
        assert_eq!(point.len(), vars, "a point of the whole stack");
        PcsClaim {
            n: vars as u8,
            root: *root,
            ood,
            point,
            value,
        }
    };
    let [w_ood, h_ood] = reduced.oods.map(F192::from);
    reduced
        .claims()
        .into_iter()
        .map(|(stack, c)| match stack {
            Pi2Stack::Witness => pcs(wv, &roots[0], w_ood, c),
            Pi2Stack::Setup => pcs(sv, setup_root, setup_ood, c),
            Pi2Stack::Quotient => pcs(hv, &roots[1], h_ood, c),
        })
        .collect()
}

/// With one setup commitment (p6): the claims after π1's two, `G`'s, `W`'s, `H`'s (`one_setup::claims`' order).
pub fn claims_line(z: &ZSpec, one: &ReducedOne<E>, roots: &[Hash; 2], g: &GSetup) -> Vec<PcsClaim> {
    let [wv, hv, _] = z.stack_vars();
    let [w_ood, h_ood] = one.reduced.oods.map(F192::from);
    let pcs = |vars: usize, root: &Hash, ood: F192, c: &(Vec<E>, E)| {
        let (point, value) = claim(c);
        assert_eq!(point.len(), vars, "a point of the whole stack");
        PcsClaim {
            n: vars as u8,
            root: *root,
            ood,
            point,
            value,
        }
    };
    vec![
        g.claim(&one.g),
        pcs(wv, &roots[0], w_ood, &one.reduced.witness),
        pcs(hv, &roots[1], h_ood, &one.reduced.quotient),
    ]
}

/// With one setup commitment (p6): the three openings, `G`'s, `W`'s, `H`'s ([`claims_line`]).
pub fn open_line(proved: Proved, z: &ZSpec, setup: &Setup, g: &GSetup) -> ([Hash; 2], Openings) {
    let one = ReducedOne {
        reduced: proved.reduced.clone(),
        g: proved.g.clone().expect("a proof with the line"),
    };
    let all = claims_line(z, &one, &proved.roots, g);
    let Proved {
        roots,
        witness,
        helper,
        ..
    } = proved;
    let pg = g.open(setup, &all[0]);
    let pw = pcs_claim::lean_pcs::open_owned(witness, &all[1]);
    let ph = pcs_claim::lean_pcs::open_owned(helper, &all[2]);
    (
        roots,
        Openings {
            proofs: vec![pg, pw, ph],
        },
    )
}

/// The three openings, one a claim (`W`, the setup, `H`).
pub fn open(proved: Proved, z: &ZSpec, setup: &Setup) -> (Reduced<E>, [Hash; 2], Openings) {
    let Proved {
        roots,
        witness,
        helper,
        reduced,
        ..
    } = proved;
    let all = claims(z, &reduced, &roots, &setup.root(), setup.ood());
    let profile = std::env::var_os("PI2_PROFILE").is_some();
    let timed = |name: &str, f: &mut dyn FnMut() -> pcs_claim::lean_pcs::Proof| {
        let clock = Instant::now();
        let proof = f();
        if profile {
            eprintln!("    open: {:7.3} s  {name}", clock.elapsed().as_secs_f64());
        }
        proof
    };
    let (mut witness, mut helper) = (Some(witness), Some(helper));
    let pw = timed("W", &mut || {
        pcs_claim::lean_pcs::open_owned(witness.take().expect("once"), &all[0])
    });
    let ps = timed("setup", &mut || setup.open(&all[1]));
    let ph = timed("H", &mut || {
        pcs_claim::lean_pcs::open_owned(helper.take().expect("once"), &all[2])
    });
    (
        reduced,
        roots,
        Openings {
            proofs: vec![pw, ps, ph],
        },
    )
}

/// What the openings prove of π2's three claims (`pcs_claim::lean_pcs::verify_claim`).
pub fn verify_openings(
    z: &ZSpec,
    reduced: &Reduced<E>,
    roots: &[Hash; 2],
    setup_root: &Hash,
    setup_ood: F192,
    openings: &Openings,
) -> Result<(), ::leanvm_verifier::VerifierError> {
    let claims = claims(z, reduced, roots, setup_root, setup_ood);
    if openings.proofs.len() != claims.len() {
        return Err(::leanvm_verifier::VerifierError::ProofNotConsumed);
    }
    for (claim, proof) in claims.iter().zip(&openings.proofs) {
        pcs_claim::lean_pcs::verify_claim(claim, proof)?;
    }
    Ok(())
}

/// Whether each claim holds on its table (by evaluation): `W`, the setup, `H`.
pub fn claims_hold(proved: &Proved, setup: &Setup) -> Vec<bool> {
    let holds = |words: &[F64], c: &(Vec<E>, E)| {
        let (point, value) = claim(c);
        pcs_claim::evaluate_lanes(words, &point) == value
    };
    proved
        .reduced
        .claims()
        .into_iter()
        .map(|(stack, c)| match stack {
            Pi2Stack::Witness => holds(proved.witness.words(), c),
            Pi2Stack::Setup => holds(setup.words(), c),
            Pi2Stack::Quotient => holds(proved.helper.words(), c),
        })
        .collect()
}
