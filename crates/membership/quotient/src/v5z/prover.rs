// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's prover (`docs/membership.md`).
//!
//! 1. The cells, the padding rows filled ([`Randomness`]), as two columns `ũ`, `ṽ` over `T'`; their
//!    coefficients `W`'s data, laid out masked ([`layout::committed_witness`], `2^(m+2)` words) and committed.
//! 2. `α`; `h = (ũ S_u D_v + ṽ⁺ S_v D_u) / (D_u D_v)` on `T'` (`ṽ⁺(y) = ṽ(y + 1)`, the copy slot's second cell;
//!    one inverse a point, Montgomery's trick), its coefficients.
//! 3. `q` on the quotient's coset's two halves (the identity of [`super`], the gate and the pins with `Y^3`), its
//!    coefficients (degree `< 2n'`); the `b` correction (`docs/membership.md`): `b = q_{n'} / ((D_u D_v)_{n'} + c_u c_v)`,
//!    `q += b D_u D_v` made on `q`'s values before their interpolation (the index keeps no `E_k`), so `q = A_0 + ζ A_1` (`ζ = Z' y`, `A_1 = Q_h / y`), and `P = y h + ζ b`
//!    (`B_0 = y h`, `B_1 = b`).
//! 4. `T` in the kernel layout with partner lanes (`2^(m+4)` fresh words: `A_0`, `A_1`, `B_0` written into their runs
//!    as they are made, `layout::data_columns`, then the masks, `layout::kernel_masks`), committed.
//! 5. `s`; `X, C, S = ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s)` (`S = V + Y`), `next_u, next_v = σ_u(s), σ_v(s)`; `t, r` (one
//!    step's two challenges).
//!
//! [`prove_plain`], the plain variant's (v5p), takes the same steps without the masks and the padding rows.

use primitives::field::{F64, F192};

use super::Variant;
use super::circuit::{HalfCircuit, gamma1, pin_interpolant, pins, rows_vanishing};
use super::index::{Index, coset, half_offset};
use super::layout::{self, STREAM_PADDING, random_fill};
use super::verifier::{self, Claims, Commitments, label, verify_with};
use crate::circuit::anchor_values;
use crate::domain::{chain, point};
use crate::half::cell_at;
use crate::ntt::{self, Ex8, Kx8};
use crate::opening::{self, Commitment, Committed};
use crate::poly::{div_x, evaluate_interleaved, mul_x_word};
use crate::statement::Statement;
use crate::transcript::{Proof, ProverChain};

/// A proof's secret randomness: the padding rows' cells, and the key the masks are drawn from (ChaCha12, a CSPRNG:
/// [`layout`]). Fresh per proof, secret, never reused; no public prover takes it.
#[cfg_attr(test, derive(Clone))]
pub struct Randomness {
    /// The padding rows' cells `(X, Y, C, V)`, from row `used_rows` on: `X, C, Y` uniform, `V = Y + C + X C`.
    pub(crate) padding: Vec<[F64; 4]>,
    /// The masks' key.
    pub(crate) key: [u8; 32],
}

const KDF_KEY: &[u8] = b"membership-v5z-kdf-key";

impl Randomness {
    /// The randomness of a proof from its 32-byte `seed`: a key `Keccak-256(tag ‖ seed ‖ label ‖ cells' digest)`
    /// (the label binds the index commitment and the statement), from which ChaCha12 draws the padding rows
    /// (stream [`STREAM_PADDING`]) and the masks. A seed reused for another witness or statement gives unrelated
    /// randomness; it must still be fresh and secret ([`prove`] draws it from the operating system). Outside the
    /// crate: [`Randomness::derive_insecure`].
    pub(crate) fn derive(
        seed: &[u8; 32],
        circuit: &HalfCircuit,
        index: &Commitment,
        statement: &Statement,
        cells: &[F64],
    ) -> Self {
        let key = primitives::hash::hash(&[KDF_KEY, seed, &label(index, statement), &cells_digest(cells)].concat());
        let rows = circuit.padding_rows().len();
        let mut words = vec![F64::ZERO; 3 * rows];
        random_fill(&key, STREAM_PADDING, &mut words);
        let padding = words
            .as_chunks::<3>()
            .0
            .iter()
            .map(|&[x, y, c]| [x, y, c, y + c + x * c])
            .collect();
        Self { padding, key }
    }

    /// `Randomness::derive`, public for the Lean vectors (`examples/v5z_statement_vectors.rs`,
    /// [`Randomness::key`]). Tests and benchmarks only: a chosen or repeated seed breaks zero knowledge.
    #[doc(hidden)]
    pub fn derive_insecure(
        seed: &[u8; 32],
        circuit: &HalfCircuit,
        index: &Commitment,
        statement: &Statement,
        cells: &[F64],
    ) -> Self {
        Self::derive(seed, circuit, index, statement, cells)
    }

    /// The masks' key (the Lean vectors carry it).
    #[doc(hidden)]
    pub fn key(&self) -> &[u8; 32] {
        &self.key
    }
}

/// The tag of the cells' digest ([`cells_digest`]), the earlier membership protocol's.
const KDF_CELLS: &[u8] = b"pcs-quotient-kdf-v3-cells";

/// The cells' digest the key binds ([`Randomness::derive`]): Keccak-256 of its tag, the number of cells, and the
/// digests of their runs of `2^12` cells (each the Keccak-256 of its cells' words, 8 little-endian bytes each), the
/// runs hashed in parallel.
fn cells_digest(cells: &[F64]) -> [u8; 32] {
    const RUN: usize = 1 << 12;
    /// Whole runs a task hashes together, as the batched Keccak-256 takes them (`hash_many`: the same digests).
    const BATCH: usize = 16;
    let bytes = |run: &[F64]| -> Vec<u8> { run.iter().flat_map(|w| w.0.to_le_bytes()).collect() };
    let whole = cells.len() / RUN;
    let mut runs = vec![[0u8; 32]; cells.len().div_ceil(RUN)];
    parallel::chunks_mut(&mut runs[..whole], BATCH, |b, out| {
        let words = &cells[b * BATCH * RUN..(b * BATCH + out.len()) * RUN];
        // The words' little-endian bytes: on a little-endian target, their memory.
        #[cfg(target_endian = "little")]
        // SAFETY: `F64` is a transparent `u64`; the bytes of the words, read as they lie.
        let data = unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), 8 * words.len()) };
        #[cfg(not(target_endian = "little"))]
        let data = &bytes(words)[..];
        primitives::hash::hash_many(data, 8 * RUN, out.as_flattened_mut());
    });
    if whole < runs.len() {
        runs[whole] = primitives::hash::hash(&bytes(&cells[whole * RUN..]));
    }
    let mut hasher = primitives::hash::Hasher::new();
    hasher.update(KDF_CELLS).update(&(cells.len() as u64).to_le_bytes());
    runs.iter().for_each(|digest| {
        hasher.update(digest);
    });
    hasher.finalize()
}

/// A proof's 32-byte seed from the operating system's generator (`rand`'s `OsRng`, that is `getrandom`), which
/// keeps no state in the process: a forked process does not repeat it. [`prove`] draws one per proof.
fn fresh_seed() -> [u8; 32] {
    use rand::TryRngCore;
    let mut seed = [0; 32];
    rand::rngs::OsRng
        .try_fill_bytes(&mut seed)
        .expect("the operating system's random generator");
    seed
}

/// The two tables a proof commits, kept to be opened once each: opaque, [`super::verifier::open`] takes them by value
/// and is the only way to open them. `W`'s words are not kept: its commitment is kept apart from them
/// (`pcs_claim::Oracle`), and its opening makes them again from its data and the masks' key
/// ([`layout::committed_witness`], `2^(m+2)` words), so that they do not take memory through `T`'s commitment.
pub struct Tables {
    pub(crate) witness: opening::Oracle,
    pub(crate) w_data: Vec<F64>,
    pub(crate) key: [u8; 32],
    pub(crate) table: Committed,
}

#[cfg(test)]
impl Tables {
    /// `W`'s committed words, made again.
    pub(crate) fn witness_words(&self) -> Vec<F64> {
        layout::committed_witness(&self.w_data, &self.key)
    }
}

/// A proof and what the prover keeps to open its claims: v5z's opaque [`Tables`], or the plain variant's
/// [`TablesPlain`].
pub struct Proved<T = Tables> {
    pub proof: Proof,
    pub commitments: Commitments,
    pub claims: Claims,
    pub tables: T,
}

/// The membership prover's memory settings, process-wide (night `mmem2`, `docs/prover.md`), for a binary whose
/// global allocator is `prover_alloc::ProverAlloc`: `prover_alloc`'s big-buffer arena off (this prover's peak is its
/// live set: the arena lowers nothing here and costs +2–3% on AVX2; a binary may set it after, by
/// `prover_alloc::set_arena`). The Merkle trees are `lean_pcs_prover`'s, their levels below 4 never stored.
pub fn set_memory_defaults() {
    prover_alloc::set_arena(0);
}

/// Prove `statement` from a witness's `cells` ([`crate::circuit::Circuit::cells`]; the padding rows'
/// overwritten), with a fresh seed from the operating system.
pub fn prove(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
) -> Proved {
    prove_with_seed(circuit, index, commitment, statement, cells, &fresh_seed())
}

/// [`prove`] with its seed given: **deterministic**. Outside the crate: [`prove_with_seed_insecure`].
pub(crate) fn prove_with_seed(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
    seed: &[u8; 32],
) -> Proved {
    let randomness =
        tracing::info_span!("randomness").in_scope(|| Randomness::derive(seed, circuit, commitment, statement, cells));
    prove_with_randomness(circuit, index, commitment, statement, cells, &randomness)
}

/// [`prove`] with its seed given, deterministic. Tests and benchmarks only: a chosen or repeated seed breaks zero
/// knowledge; deployed proofs come from [`prove`].
#[doc(hidden)]
pub fn prove_with_seed_insecure(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
    seed: &[u8; 32],
) -> Proved {
    prove_with_seed(circuit, index, commitment, statement, cells, seed)
}

/// The tests' cheating prover's hooks ([`super::tests`]): here, nothing.
#[cfg(not(test))]
mod cheat {
    use primitives::field::{F64, F192};

    use super::{HalfCircuit, Statement};

    #[inline(always)]
    pub(super) fn absorb(_: &HalfCircuit, _: &Statement, _: &[F64], _: &[F64], _: F192, _: [&mut [F64]; 3]) {}

    #[inline(always)]
    pub(super) fn spill(_: [F64; 3]) -> [F64; 3] {
        [F64::ZERO; 3]
    }
}
#[cfg(test)]
use super::tests::cheat;

/// The parts `T`'s commitment encodes each coset of its codeword in, a coset's buffer a `T_PARTS`-th at once
/// (`lean_pcs_prover`'s `CommitOptions::parts`, docs/prover.md). The same
/// commitment. Four on iOS, whose per-app memory limit counts every page touched (`mobile/ios`): `T`'s commitment then
/// peaks 0.3 GiB lower, for +8% on the reduction (a GitHub M1 runner).
const T_PARTS: usize = if cfg!(target_os = "ios") { 4 } else { 2 };

/// The parts `W`'s commitment encodes each coset in. The same commitment.
const W_PARTS: usize = 1;

const _: () = assert!(T_PARTS.is_power_of_two() && W_PARTS.is_power_of_two());

/// The options of a commitment of the lanes `shapes`: its codeword not kept (the opening encodes the rows it queries
/// again: `T`'s codeword is `2^29` words, 4 GiB, `W`'s 1 GiB), each coset in `parts` parts.
fn commit_options(shapes: &[pcs_claim::lean_pcs::LaneShape], parts: usize) -> opening::Options<'_> {
    opening::Options {
        shapes,
        keep_codeword: false,
        parts,
    }
}

/// The words, in units of `n'`, of the prover's one large working allocation, which serves the quotient's buffers
/// (`h`'s coefficients `3n'`, `q`'s `6n'`, a half's values `5n'`). Freed whole before `T`'s commitment.
const ARENA: usize = 15;

/// Words of a transparent huge page (2 MiB): what [`quotient_data`] leaves `T`'s sparse runs on small pages for.
const SMALL_PAGES: usize = (2 << 20) / size_of::<F64>();

/// `(c_0 + c_1 Y + c_2 Y^2)(1 + Y)`, the product by `Y^3`, limbwise.
#[inline(always)]
fn times_y3(e: Ex8) -> Ex8 {
    let [c0, c1, c2] = e.limbs();
    Ex8::from_limbs([c0 + c2, c0 + c1 + c2, c1 + c2])
}

/// [`prove`] with its randomness given. Panics on a challenge the verifier rejects, and if the `b` correction's
/// denominator `(D_u D_v)_{n'} + c_u c_v`, a nonzero quadratic in `α` ([`Index::new`] checks it), vanishes at `α`:
/// probability at most `2/|E|` over `α`, which the verifier does not reject (a completeness error `≤ 2/|E|`, as
/// `docs/membership.md` states).
pub(crate) fn prove_with_randomness(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: &[F64],
    randomness: &Randomness,
) -> Proved {
    let n = circuit.cells();
    assert_eq!(cells.len(), n);
    assert!(Variant::Zk.supported(circuit.log_rows), "2^{} rows", circuit.log_rows);
    assert_eq!(randomness.padding.len(), circuit.padding_rows().len());
    let m = n.trailing_zeros() as usize;
    let key = &randomness.key;
    let mut ps = ProverChain::new(verifier::seed(commitment, statement));

    // 1. The columns over T', the padding rows filled, and their coefficients, W's data; W masked and committed.
    let span = tracing::info_span!("W").entered();
    let [u_vals, v_vals] = columns(circuit, cells, &randomness.padding);
    let w_data = coefficients(&u_vals, &v_vals);
    // Its words but the trailing zero partner lane, its lanes' shapes told (zero, dense, or runs of masks).
    let w_words = tracing::info_span!("W layout").in_scope(|| layout::committed_witness(&w_data, key));
    assert_eq!(w_words.len(), 4 * n / 64 * 63, "W's words but its last lane");
    let w_shapes = layout::w_lane_shapes(m + 2);
    let witness = tracing::info_span!("W commit")
        .in_scope(|| opening::commit_leading_with(w_words, m + 2, &commit_options(&w_shapes, W_PARTS)));
    ps.send_root(&witness.root);
    ps.send(witness.ood);
    // Its words dropped: the opening makes them again (`layout::committed_witness`).
    let (witness, w_words) = witness.into_parts();
    drop(w_words);
    // The commitment's freed buffers and `W`'s words returned to the system: the allocator would keep them resident
    // to the end.
    prover_alloc::release();
    drop(span);
    let alpha = ps.sample();

    let (mut t_words, b1) = quotient_table(Variant::Zk, circuit, index, statement, [u_vals, v_vals], &w_data, alpha);

    // 4. T's masks (and B_1) in the kernel layout with partner lanes, committed (its lanes' shapes told: 29 zero, 7 a
    // run of short masks at each slot's start, the rest dense), then step 5.
    let span = tracing::info_span!("T").entered();
    tracing::info_span!("T layout").in_scope(|| {
        layout::put_b1(Variant::Zk, m, &mut t_words, b1);
        layout::kernel_masks(m, &mut t_words, key);
    });
    let (table, proof, commitments, claims) = finish(Variant::Zk, ps, t_words, index, &w_data, commitment, statement);
    drop(span);
    Proved {
        proof,
        commitments,
        claims,
        tables: Tables {
            witness,
            w_data,
            key: *key,
            table,
        },
    }
}

/// Steps 4's commitment and 5, shared by both variants: `T` committed (its lanes' shapes told, [`layout::t_shapes`])
/// and sent, `s` and the revealed values, the claims' coins; `T`, the proof, and its commitments and claims.
fn finish(
    variant: Variant,
    mut ps: ProverChain,
    t_words: pcs_claim::FreshWords,
    index: &Index,
    w_data: &[F64],
    commitment: &Commitment,
    statement: &Statement,
) -> (Committed, Proof, Commitments, Claims) {
    // `W`'s data: the coefficients of the `4 · 2^log_rows` cells.
    let log_rows = (w_data.len().trailing_zeros() - 2) as usize;
    let span = tracing::info_span!("T commit").entered();
    let t_shapes = layout::t_shapes(variant, log_rows + 2);
    let table = opening::commit_fresh(t_words, &commit_options(&t_shapes, T_PARTS));
    // Returned to the system: the openings' buffers, of other sizes, would fragment it.
    prover_alloc::release();
    ps.send_root(&table.root);
    ps.send(table.ood);
    drop(span);

    let s = ps.sample();
    revealed(index, w_data, s).into_iter().for_each(|e| ps.send(e));
    ps.sample_wide(2);
    let proof = ps.into_proof();
    let (commitments, claims) =
        verify_with(variant, commitment, statement, &proof, log_rows).expect("a challenge to reject");
    (table, proof, commitments, claims)
}

/// Steps 2 and 3, shared by both variants: `h` on `T'` and its coefficients, `q`'s with the `b` correction, and
/// `T`'s data written in `variant`'s layout, from the columns' values and coefficients (`w_data`) and `α`, in the
/// prover's one large working allocation ([`ARENA`]: `h`'s coefficients `3n'`, `q`'s `6n'`, a half's values `5n'`),
/// freed before it returns. Returns `T`'s words (`B_1` and the masks the caller's) and `B_1`'s limbs.
fn quotient_table(
    variant: Variant,
    circuit: &HalfCircuit,
    index: &Index,
    statement: &Statement,
    [u_vals, v_vals]: [Vec<F64>; 2],
    w_data: &[F64],
    alpha: F192,
) -> (pcs_claim::FreshWords, [F64; 3]) {
    let (n, np) = (w_data.len(), w_data.len() / 2);
    // SAFETY: plain words, each written before it is read: `h_values`, `q_coefficients`, `quotient_data` write the
    // parts they read.
    let mut arena = unsafe { pcs_claim::mapped_words(ARENA * np) };
    let (hc, rest) = arena.split_at_mut(3 * np);
    let (qc, temps) = rest.split_at_mut(3 * n);
    let mut hc: [&mut [F64]; 3] = {
        let mut it = hc.chunks_exact_mut(np);
        std::array::from_fn(|_| it.next().expect("three limbs"))
    };
    let mut qc: [&mut [F64]; 3] = {
        let mut it = qc.chunks_exact_mut(n);
        std::array::from_fn(|_| it.next().expect("three limbs"))
    };

    // 2. h on T', then its coefficients.
    let span = tracing::info_span!("h").entered();
    h_values(variant, circuit, &u_vals, &v_vals, alpha, &mut hc);
    {
        let [h0, h1, h2] = &mut hc;
        cheat::absorb(
            circuit,
            statement,
            &u_vals,
            &v_vals,
            alpha,
            [&mut h0[..], &mut h1[..], &mut h2[..]],
        );
        ntt::coefficients_cols(&mut [&mut h0[..], &mut h1[..], &mut h2[..]], F64::ZERO);
    }
    drop((u_vals, v_vals));
    drop(span);

    // 3. q's coefficients, then T's data written as it is made, the arena's words `quotient_data` does not read (its
    // temps past `np`, and the last `n'`) returned first.
    let hc = hc.map(|h| &*h);
    let b = tracing::info_span!("q").in_scope(|| q_coefficients(index, statement, w_data, hc, alpha, &mut qc, temps));
    prover_alloc::discard(&mut temps[np..]);
    let table = tracing::info_span!("b").in_scope(|| quotient_data(variant, index, qc, hc, b, &mut temps[..np]));
    // The arena done with, returned before `T`'s masks are written and `T`'s commitment.
    drop(arena);
    prover_alloc::release();
    table
}

/// The plain variant's tables (v5p): `W` (the columns' coefficients, `2^m` words) and `T` (the plain layout,
/// `2^(m+3)` words), with their words, for [`super::verifier::open_plain`].
pub struct TablesPlain {
    pub(crate) witness: Committed,
    pub(crate) table: Committed,
}

/// The prover of the plain variant v5p ([`Variant::Plain`]): the padding rows' cells as given (the gate holds on
/// them: zero), the cells taken by value and freed once the columns are made. Panics as [`prove_with_randomness`]
/// does (a challenge the verifier rejects; the `b` correction's denominator vanishing at `α`).
pub fn prove_plain(
    circuit: &HalfCircuit,
    index: &Index,
    commitment: &Commitment,
    statement: &Statement,
    cells: Vec<F64>,
) -> Proved<TablesPlain> {
    let variant = Variant::Plain;
    let n = circuit.cells();
    assert_eq!(cells.len(), n);
    assert!(variant.supported(circuit.log_rows), "2^{} rows", circuit.log_rows);
    let m = n.trailing_zeros() as usize;
    let mut ps = ProverChain::new(verifier::seed_with(variant, commitment, statement));

    // 1. The columns over T' and their coefficients: W, committed.
    let span = tracing::info_span!("W").entered();
    let columns = columns(circuit, &cells, &[]);
    drop(cells);
    let w_data = coefficients(&columns[0], &columns[1]);
    let dense = [pcs_claim::lean_pcs::LaneShape::Dense; 64];
    let witness = tracing::info_span!("W commit")
        .in_scope(|| opening::commit_leading_with(w_data, m, &commit_options(&dense, W_PARTS)));
    prover_alloc::release();
    ps.send_root(&witness.root);
    ps.send(witness.ood);
    drop(span);
    let alpha = ps.sample();
    let w_data = witness.words();
    assert_eq!(w_data.len(), n, "W has no zero trailing lane");

    // 2, 3. h, q, T's data in the plain layout; 4. B_1, T committed.
    let (mut t_words, b1) = quotient_table(variant, circuit, index, statement, columns, w_data, alpha);
    layout::put_b1(variant, m, &mut t_words, b1);
    let (table, proof, commitments, claims) = finish(variant, ps, t_words, index, w_data, commitment, statement);
    Proved {
        proof,
        commitments,
        claims,
        tables: TablesPlain { witness, table },
    }
}

/// The columns `ũ`, `ṽ` over `T'` (`n'` words each): row `r`'s `X, Y, C, V` are `ũ[2r], ṽ[2r], ṽ[2r + 1], ũ[2r + 1]`
/// ([`crate::half::cell_at`]), from `cells` below the padding rows and from `padding` from them on.
fn columns(circuit: &HalfCircuit, cells: &[F64], padding: &[[F64; 4]]) -> [Vec<F64>; 2] {
    let np = cells.len() / 2;
    let mut u_vals: Vec<F64> = parallel::map_collect(np, |j| cells[cell_at(j, 0)]);
    let mut v_vals: Vec<F64> = parallel::map_collect(np, |j| cells[cell_at(j, 1)]);
    let first = circuit.used_rows;
    for (k, &[x, y, c, v]) in padding.iter().enumerate() {
        let j = 2 * (first + k);
        (u_vals[j], v_vals[j], v_vals[j + 1], u_vals[j + 1]) = (x, y, c, v);
    }
    [u_vals, v_vals]
}

/// `W`'s data: the coefficients of the columns `ũ`, `ṽ` (`n'` words each), `ũ`'s then `ṽ`'s.
fn coefficients(u_vals: &[F64], v_vals: &[F64]) -> Vec<F64> {
    let np = u_vals.len();
    // SAFETY: written whole by the transform.
    let mut w_data = unsafe { pcs_claim::mapped_words(2 * np) };
    let (uc, vc) = w_data.split_at_mut(np);
    ntt::coefficients_from_cols(&[u_vals, v_vals], &mut [uc, vc], F64::ZERO);
    w_data
}

/// `(α + a)(α + b) = α^2 + α (a + b) + a b` on eight lanes: `D_u`, `D_v`'s factors.
#[derive(Clone, Copy)]
struct Pair8 {
    alpha: Ex8,
    alpha2: Ex8,
}

impl Pair8 {
    fn new(alpha: F192) -> Self {
        Self {
            alpha: Ex8::splat(alpha),
            alpha2: Ex8::splat(alpha * alpha),
        }
    }

    #[inline(always)]
    fn at(self, a: Kx8, b: Kx8) -> Ex8 {
        self.alpha2 + self.alpha.mul_k(a + b) + Ex8::from_k(a * b)
    }
}

/// The points `point(0 .. 8)`, added to a run's first point to make its eight.
fn points8() -> Kx8 {
    Kx8::new(std::array::from_fn(point))
}

/// `h = (ũ S_u D_v + ṽ⁺ S_v D_u) / (D_u D_v)` on `T'` (`ṽ⁺(y) = ṽ(y + 1)`, `S_v = y + 1 + γ + σ_v`), three limb
/// columns of `n'` words: one inverse a run of `2^12` points (Montgomery's trick on eight lanes). `σ_u`, `σ_v` on `T'`
/// are the circuit's wiring's labels (`point(label_index(σ(cell)))`), the index's polynomials' values there.
fn h_values(
    variant: Variant,
    circuit: &HalfCircuit,
    u_vals: &[F64],
    v_vals: &[F64],
    alpha: F192,
    hc: &mut [&mut [F64]; 3],
) {
    let np = u_vals.len();
    let pair8 = Pair8::new(alpha);
    let (gamma8, points8) = (Kx8::splat(gamma1(np)), points8());
    let sigma = &circuit.sigma;
    assert_eq!(sigma.len(), 2 * np);
    // `point` is F_2-linear in its index's bits: tables of the label index's low 12 bits and of its high `m - 12`.
    let m = (2 * np).trailing_zeros() as usize;
    assert!(m <= super::MAX_LOG_ROWS + 3, "2^{m} cells");
    let low: Vec<F64> = (0..1 << 12).map(point).collect();
    let high: Vec<F64> = (0..1usize << m.saturating_sub(12)).map(|i| point(i << 12)).collect();
    // The successor's label of the copy slot's cell at `i + l`: the `ũ`-cell there, or the `ṽ`-cell at the next point.
    let labels = |i: usize, column: usize| {
        Kx8::new(std::array::from_fn(|l| {
            let j = crate::half::label_index(sigma[cell_at((i + l) ^ column, column)] as usize, 2 * np);
            low[j & 0xfff] + high[j >> 12]
        }))
    };
    let [h0, h1, h2] = hc;
    assert!([&h0, &h1, &h2].iter().all(|h| h.len() == np));
    parallel::map_reduce_chunks_mut(
        [h0, h1, h2],
        [1 << 12; 3],
        || (),
        || (),
        |(), (), chunk, [h0, h1, h2]| {
            let base = chunk << 12;
            let run = base..base + h0.len();
            // `h = 0` where `ũ = ṽ = 0` (v5p's padding rows): no inverse to make. Not in v5z, whose prover's time
            // should not depend on the witness's zeros.
            let plain = variant == Variant::Plain;
            if plain && u_vals[run.clone()].iter().chain(&v_vals[run]).all(|x| *x == F64::ZERO) {
                [h0, h1, h2].into_iter().for_each(|h| h.fill(F64::ZERO));
                return;
            }
            let steps = h0.len() / 8;
            let (mut dds, mut nums, mut prefix) = (
                Vec::with_capacity(steps),
                Vec::with_capacity(steps),
                Vec::with_capacity(steps),
            );
            let mut acc = Ex8::splat(F192::ONE);
            for st in 0..steps {
                let i = base + 8 * st;
                let y = Kx8::splat(point(i)) + points8;
                let (su, sv) = (labels(i, 0), labels(i, 1));
                let (u, v) = (Kx8::load(&u_vals[i..]), Kx8::load(&v_vals[i..]).xor_lanes(1));
                let (du, dv) = (pair8.at(y, su), pair8.at(y + gamma8, sv));
                let dd = du * dv;
                nums.push(du.mul_k(v * (y + gamma8 + sv)) + dv.mul_k(u * (y + su)));
                prefix.push(acc);
                acc = acc * dd;
                dds.push(dd);
            }
            let last = acc.to_array().map(|x| x.inv());
            let mut inv = Ex8::from_limbs(std::array::from_fn(|l| {
                Kx8::new(std::array::from_fn(|j| F64([last[j].c0, last[j].c1, last[j].c2][l])))
            }));
            for st in (0..steps).rev() {
                let out = inv * prefix[st] * nums[st];
                inv = inv * dds[st];
                for (h, c) in [&mut h0[..], &mut h1[..], &mut h2[..]].into_iter().zip(out.limbs()) {
                    c.store_to(&mut h[8 * st..8 * st + 8]);
                }
            }
        },
        |(), ()| (),
    );
}

/// `q`'s coefficients with the `b` correction (`q + b D_u D_v`: degree `≤ 2n'`, its coefficient `2n'`, `b c_u c_v`,
/// added to its coefficient 0 by the interpolation on the coset; three limb columns of `n = 2n'` words) from its
/// values on the quotient's coset's two halves, `(h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y^3 [ρ (ũ + v) D_v +
/// Z_{R'+1} G]) / Z'` (the identity of [`super`], `ṽ⁺(y) = ṽ(y + 1)`, `ρ = Z'/Z_{P'}`, `v` the pins' interpolant),
/// `w_data` the columns' coefficients and `hc` `h`'s, into `qc`; `temps` (`5n'` words) holds a half's values of the
/// columns and of `h`. Returns `b`.
///
/// The `b` correction, `q_{n'} + q_{2n'} + b ((D_u D_v)_{n'} + c_u c_v) = 0` (`q_{2n'} = 0`), is made on the
/// values: the fill also sums `q`'s and `D_u D_v`'s values against [`Index::coefficient_weights`] (their
/// coefficients `n'`), then adds `b D_u D_v` to `q`'s values before the interpolation.
fn q_coefficients(
    index: &Index,
    statement: &Statement,
    w_data: &[F64],
    hc: [&[F64]; 3],
    alpha: F192,
    qc: &mut [&mut [F64]; 3],
    temps: &mut [F64],
) -> F192 {
    let n = w_data.len();
    let (m, np) = (n.trailing_zeros() as usize, n / 2);
    let h_bits = m - 1;
    let pair8 = Pair8::new(alpha);
    let (gamma8, points8) = (Kx8::splat(gamma1(np)), points8());
    let tau = rows_vanishing(h_bits);
    let interpolant = pin_interpolant(&anchor_values(&statement.words()));
    let (pin_points, _) = pins();
    assert!(qc.iter().all(|q| q.len() == n) && temps.len() >= 5 * np);
    let weights = index.coefficient_weights();
    // q's and D_u D_v's coefficients n'.
    let (mut q_n, mut d_n) = (F192::ZERO, F192::ZERO);
    for k in 0..2 {
        let at = half_offset(m, k);
        // Each written whole by the transforms.
        let (uk, rest) = temps.split_at_mut(np);
        let (vk, rest) = rest.split_at_mut(np);
        let (a, rest) = rest.split_at_mut(np);
        let (b, rest) = rest.split_at_mut(np);
        let c = &mut rest[..np];
        ntt::values_from_cols(&[&w_data[..np], &w_data[np..]], &mut [&mut *uk, &mut *vk], at);
        ntt::values_from_cols(&hc, &mut [&mut *a, &mut *b, &mut *c], at);
        let (uk, vk, h0, h1, h2) = (&*uk, &*vk, &*a, &*b, &*c);
        let [suk, svk] = &index.sigma_on[k];
        let chain_at = chain(at, m);
        // `Z'/Z_{P'}` (`Z'` the constant `chain_at[h_bits]` on the half), a block of runs at a time: `Z_{P'}`'s
        // product over the pins, inverted once a block.
        let z8 = Kx8::splat(chain_at[h_bits]);
        let inv_z = Kx8::splat(chain_at[h_bits].inv());
        // `ρ = Z'/Z_{P'}` and `1/y` a run: `Z' / (y Z_{P'})` by one inversion a block, then `ρ` its product by `y` and
        // `1/y` by `Z_{P'}/Z'`.
        let pin_weights = |first: usize, rho: &mut [Kx8], inv_y: &mut [Kx8]| {
            // Four runs' products side by side, four independent chains of products.
            for (c, (chunk, pchunk)) in rho.chunks_mut(4).zip(inv_y.chunks_mut(4)).enumerate() {
                let ys: [Kx8; 4] = std::array::from_fn(|r| Kx8::splat(at + point(8 * (first + 4 * c + r))) + points8);
                let mut acc = [Kx8::splat(F64::ONE); 4];
                for &p in pin_points {
                    let p = Kx8::splat(p);
                    for (a, &y) in acc.iter_mut().zip(&ys) {
                        *a = *a * (y + p);
                    }
                }
                for r in 0..chunk.len() {
                    pchunk[r] = acc[r];
                    chunk[r] = acc[r] * ys[r];
                }
            }
            ntt::invert_lanes_scaled(rho, z8);
            for (r, (t, p)) in rho.iter_mut().zip(inv_y.iter_mut()).enumerate() {
                let y = Kx8::splat(at + point(8 * (first + r))) + points8;
                *p = *t * *p * inv_z;
                *t = *t * y;
            }
        };
        // Z_{R'}(x + 1) at x = at + point(i): Z_{R'}(at) + (1 + (i & 1)) τ_0.
        let z_at: F64 = chain_at.iter().zip(&tau).fold(F64::ZERO, |acc, (&w, &t)| acc + t * w);
        let zr1 = Kx8::new(std::array::from_fn(|l| if l & 1 == 0 { z_at + tau[0] } else { z_at }));
        let [q0, q1, q2] = qc;
        let range = k * np..(k + 1) * np;
        let sums = ntt::fill_limbs8_sums(
            [&mut q0[range.clone()], &mut q1[range.clone()], &mut q2[range]],
            pin_weights,
            |j, rho, inv_y| {
                let i = 8 * j;
                let y = Kx8::splat(at + point(i)) + points8;
                let (su, sv) = (Kx8::load(&suk[i..]), Kx8::load(&svk[i..]));
                // `ṽ` at `y` and at `y + 1` (`ṽ⁺`, the copy slot's cell): the coset's point `y + 1` is lane `l ^ 1`.
                let (u, v) = (Kx8::load(&uk[i..]), Kx8::load(&vk[i..]));
                let v1 = v.xor_lanes(1);
                let (du, dv) = (pair8.at(y, su), pair8.at(y + gamma8, sv));
                let hv = Ex8::from_limbs([Kx8::load(&h0[i..]), Kx8::load(&h1[i..]), Kx8::load(&h2[i..])]);
                let d = du * dv;
                let copy = hv * d + dv.mul_k(u * (y + su)) + du.mul_k(v1 * (y + gamma8 + sv));
                let pv = interpolant
                    .iter()
                    .rev()
                    .fold(Kx8::splat(F64::ZERO), |acc, &c| acc * y + Kx8::splat(c));
                let pin = rho * (u + pv);
                // G = Y + V + C + X C: `ṽ(y) + ũ(y + 1) + ṽ(y + 1) + ũ(y) ṽ(y + 1)`.
                let u1 = u.xor_lanes(1);
                let g = v + u1 + v1 + u * v1;
                let extra = dv.mul_k(pin) + Ex8::from_k(zr1 * g);
                let q = (copy + times_y3(extra)).mul_k(inv_z);
                (q, [q.mul_k(inv_y), d.mul_k(inv_y)])
            },
        );
        q_n += sums[0].mul_base(weights[k]);
        d_n += sums[1].mul_base(weights[k]);
    }
    // b, from the coefficients n': `(D_u D_v)_{n'} + c_u c_v`, `b_denominator` at `α`.
    let denominator = d_n + F192::from(index.top);
    debug_assert_eq!(denominator, {
        let [d0, d1, d2] = index.b_denominator();
        F192::from(d0) + alpha.mul_base(d1) + (alpha * alpha).mul_base(d2)
    });
    assert!(
        !denominator.is_zero(),
        "a challenge to reject: the b correction's denominator vanishes"
    );
    let b = q_n * denominator.inv();
    // q's values + b D_u D_v.
    let b8 = Ex8::splat(b);
    for k in 0..2 {
        let at = half_offset(m, k);
        let [suk, svk] = &index.sigma_on[k];
        let range = k * np..(k + 1) * np;
        let [q0, q1, q2] = qc;
        parallel::map_reduce_chunks_mut(
            [&mut q0[range.clone()], &mut q1[range.clone()], &mut q2[range]],
            [1 << 12; 3],
            || (),
            || (),
            |(), (), c, [q0, q1, q2]| {
                for s in (0..q0.len()).step_by(8) {
                    let i = (c << 12) + s;
                    let y = Kx8::splat(at + point(i)) + points8;
                    let (su, sv) = (Kx8::load(&suk[i..]), Kx8::load(&svk[i..]));
                    let d = pair8.at(y, su) * pair8.at(y + gamma8, sv);
                    let q = Ex8::from_limbs([Kx8::load(&q0[s..]), Kx8::load(&q1[s..]), Kx8::load(&q2[s..])]) + b8 * d;
                    for (out, l) in [&mut q0[..], &mut q1[..], &mut q2[..]].into_iter().zip(q.limbs()) {
                        l.store_to(&mut out[s..s + 8]);
                    }
                }
            },
            |(), ()| (),
        );
    }
    {
        let [q0, q1, q2] = qc;
        ntt::coefficients_cols(&mut [&mut q0[..], &mut q1[..], &mut q2[..]], coset(m));
    }
    b
}

/// `T`'s data from `q`'s coefficients with the `b` correction ([`q_coefficients`]): `T` fresh (zero but where
/// written), `A_0`, `A_1` and `B_0` written into its data runs as they are made ([`layout::data_columns`]: no copy of
/// the data), `qc` and `hc` (`q`'s and `h`'s coefficients) freed on the way. Returns `T` and `B_1`'s limbs (`b`, and
/// what the tests' cheating prover spills into it); its masks are the caller's.
fn quotient_data(
    variant: Variant,
    index: &Index,
    mut qc: [&mut [F64]; 3],
    hc: [&[F64]; 3],
    b: F192,
    scratch: &mut [F64],
) -> (pcs_claim::FreshWords, [F64; 3]) {
    let n = qc[0].len();
    let (m, np) = (n.trailing_zeros() as usize, n / 2);
    let mut t_words = tracing::info_span!("T alloc").in_scope(|| {
        if variant == Variant::Plain {
            return pcs_claim::FreshWords::new(1 << (m + 3));
        }
        let mut t = pcs_claim::FreshWords::new(1 << (m + 4));
        // The runs of a few mask words on small pages where they are written: a huge page would map 2 MiB for each
        // 16 KiB. The rest of each run, never written, stays on huge pages, whose reads (the commitment's scans) map
        // the huge zero page.
        let written = layout::mask_run(m).next_multiple_of(SMALL_PAGES);
        layout::sparse_runs(m).for_each(|run| t.small_pages(run.start..run.end.min(run.start + written)));
        t
    });
    // SAFETY: `t_words` outlives the columns (dropped before it is returned), of distinct slots and groups; while
    // they live, `t_words` is not touched but through them (a `&mut` reborrow of it would invalidate their pointer).
    let [t_q0, t_q1, t_p] = unsafe { layout::data_columns(variant, t_words.as_mut_ptr(), m) };
    // A_0 = q's low half, its coefficient 0 freed of b c_u c_v (the interpolation's fold of coefficient 2n'), into T.
    {
        let lo: [&[F64]; 3] = std::array::from_fn(|l| &qc[l][..np]);
        let constant = b.mul_base(index.top);
        let constant = [F64(constant.c0), F64(constant.c1), F64(constant.c2)];
        let cols: Vec<&layout::Column> = t_q0.iter().collect();
        layout::fill_columns(&cols, 1 << 16, |base, outs| {
            for (out, q) in outs.iter_mut().zip(&lo) {
                out.copy_from_slice(&q[base..base + out.len()]);
            }
            // The fold taken out at coefficient 0, through the column (never `t_words`, whose `&mut` would
            // invalidate the columns' pointers while `t_q1`, `t_p` still write through them).
            if base == 0 {
                for (out, c) in outs.iter_mut().zip(constant) {
                    out[0] += c;
                }
            }
        });
    }
    // q's coefficient 2n' and A_1 = Q_h / y: Q_h = (q[n'..] with q_{2n'} added at 0) + q_{2n'} Z', Z'/y = Σ_{j<n'} X_j;
    // A_1 into T.
    let q_top = b.mul_base(index.top);
    let top_limbs = [F64(q_top.c0), F64(q_top.c1), F64(q_top.c2)];
    {
        // Written whole by `div_x`.
        let scratch = &mut scratch[..np];
        for ((column, &lc), col) in qc.iter_mut().zip(&top_limbs).zip(&t_q1) {
            let high = &mut column[np..];
            high[0] += lc;
            let remainder = div_x(high, scratch);
            assert!(remainder.is_zero(), "b zeroes q's coefficient n'");
            let scratch = &*scratch;
            layout::fill_columns(&[col], 1 << 16, |start, outs| {
                for (o, &s) in outs[0].iter_mut().zip(&scratch[start..]) {
                    *o = s + lc;
                }
            });
        }
    }
    // P = y h + ζ b: B_0 = y h (its coefficient n' is h's top one, zero when Σ_{T'} h is) into T, B_1 = b.
    let overflow: [F64; 3] = std::array::from_fn(|l| {
        let f = hc[l];
        layout::fill_columns(&[&t_p[l]], 1 << 16, |start, outs| {
            for (i, o) in outs[0].iter_mut().enumerate() {
                *o = mul_x_word(f, start + i);
            }
        });
        f[np - 1]
    });
    drop((t_q0, t_q1, t_p));
    let spill = cheat::spill(overflow);
    let b1 = [F64(b.c0) + spill[0], F64(b.c1) + spill[1], F64(b.c2) + spill[2]];
    (t_words, b1)
}

/// The revealed values at `s`: `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` (`V + Y`; `w_data` the columns'
/// coefficients) and `next_u, next_v = σ_u(s), σ_v(s)`, in the stream's order.
fn revealed(index: &Index, w_data: &[F64], s: F192) -> [F192; 5] {
    let np = w_data.len() / 2;
    let digits = chain(s, np.trailing_zeros() as usize);
    let pair = |coeffs: &[F64]| {
        let ab = evaluate_interleaved(coeffs, 2, &digits[1..]);
        (ab[0] + s * ab[1], ab[0] + (s + F192::ONE) * ab[1])
    };
    let (x, v) = pair(&w_data[..np]);
    let (y, c) = pair(&w_data[np..]);
    let (su_c, sv_c) = index.sigma_coefficients();
    let next_u = evaluate_interleaved(su_c, 1, &digits)[0];
    let next_v = evaluate_interleaved(sv_c, 1, &digits)[0];
    [x, c, v + y, next_u, next_v]
}
