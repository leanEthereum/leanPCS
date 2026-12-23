// Part of this repository. The quotient's computation on an extension coset follows
// crates/membership/quotient/src/protocol.rs (`prove_with_randomness`, adapted there from leanVM's `flock::quotient`,
// branch PCS-openings-aggregation, commit 651453c6), without its hiding; the transforms are crates/membership/quotient's
// (`ntt`, AVX-512), the commitments and openings the EIP draft's PCS claims (`crates/pcs_claim`, leanPCS's by
// leanVM's `lean_pcs_prover`). MIT OR Apache-2.0; see AGENTS.md.
//! π2's prover (`docs/recursion.md`; the linear copy argument with virtual pushes: `docs/recursion.md`), for any
//! [`Circuit`]:
//!
//! 1. `w`'s novel coefficients (one transform on `V_m`), then its `B` coefficients (subset sums): the table `W`,
//!    committed (`2^m` words);
//! 2. `α, γ`; on `V_m`, `h = w / (α + x) + (P_v + κ) / (α + σ)` (`P_v` every position's push: a pair's formula of its
//!    row, a port's fingerprint at a hole, its own value at a forward; eight rows at a time, one batched inversion per
//!    run, `h_on_v`), in `Q`'s stack (in the zero slot `G`, until step 4); its sum is `c(α) = Σ_J F_J / (α + τ_J)`, its
//!    top novel coefficient; `h`'s novel coefficients;
//! 3. on the coset `D = β_{m+1} + V_{m+1}` (`2N` points, disjoint from `V_m`), one coset of `V_m` at a time: `w`, `h`
//!    by transforms (`σ`, `κ` the setup's), the row's cells `w(x + ω_c)` (a coset of `V_r` stays in `D`), every pair's
//!    indicator (one batched inversion per chunk of points), `P_v` (the internal groups' pushes as one quadratic form of
//!    the cells, `Quadratic`; the ports' fingerprints), `q = (h D + w (α + σ) + (P_v + κ)(α + x)) / Z_V`, `D = (α +
//!    x)(α + σ)`; its novel coefficients (degree below `2N`);
//! 4. the stack `Q`: `H = x h'` (`h' = h + c(α) L_0`, degree below `N`: `quotient::poly::mul_x`, which drops `x h`'s
//!    coefficient `N`) and `q`'s two chunks, three limbs each, in sixteen slots of `N` words
//!    (`verifier::QUOTIENT_SLOTS`, seven of them zero: `G` and limb code 3), committed;
//! 5. `t`; the fold values and `σ(t)` (`κ(t)` is the verifier's, `docs/recursion.md`); `ρ`; the claims (the verifier's three, each a point of its commitment's
//!    whole stack), opened: one opening per claim (`pcs_claim`).

use std::sync::Mutex;
use std::time::Instant;

use leanvm_statement::field::E;
use leanvm_statement::transcript::{
    Checks, KeccakWriter, PAYLOAD_BYTES, ROOT_BYTES, payload_words, root_halves, statement_words,
};
use pcs_claim::lean_pcs::Root as Hash;
use pcs_claim::lean_pcs::{Committed, LaneShape, PcsClaim};
use pcs_claim::{FileWords, Oracle, SharedWords, Words};
use primitives::field::{F64, F192};
use quotient::domain::{beta, chain, point};
use quotient::ntt::{self, ESplat, Ex8, Kx8, Kx8U, MixedSum};

use super::circuit::{Circuit, Formula, Lin, Read};
use super::verifier::{
    EMPTY_SLOTS, Fold, Pi2Stack, QUOTIENT_SLOTS, Reduced, Spec, at_t, claim, h_slot, pushes_bilinear, q_slot,
    stack_vars, theta_coefficients,
};

/// The leading slots of `Q`'s stack the prover holds and commits (`H`, `q`, `G` for limbs 0, 1; `H`, `q` for limb 2):
/// `G`'s limb 2 and limb code 3, the last five slots, are zero, so the commitment of these `11 N` words is the whole
/// stack's (`pcs_claim::lean_pcs::commit_leading`), and each leaf of its tree hashes its 20 zero lanes (160 bytes, a
/// whole SHAKE256 block) from one precomputed state (`lean_pcs_prover`'s trees).
const QUOTIENT_WORDS: usize = 11;

/// Words copied by the workers in runs of this many (`parallel::map_collect` writes each run whole).
const COPY_RUN: usize = 64;

/// `src` copied into `dst` (as long) by the workers.
fn copy_into(dst: &mut [F64], src: &[F64]) {
    const RUN: usize = 1 << 15;
    assert_eq!(dst.len(), src.len());
    parallel::chunks_mut(dst, RUN, |i, c| c.copy_from_slice(&src[i * RUN..][..c.len()]));
}

/// Each column's coefficients from its values on `offset + V`, the columns in a file mapping
/// ([`Setup::map_files`]): one at a time through a buffer on the heap (copied in, transformed, copied back), so that
/// the transform's passes run over anonymous memory and the file's pages are written once, not once a pass (a phone
/// writes a mapping's dirty pages back to its storage, again after each pass that dirties them).
fn coefficients_through_heap(cols: [&mut [F64]; 3], offset: F64) {
    let mut buffer = ntt::zeros(cols[0].len());
    for col in cols {
        copy_into(&mut buffer, col);
        ntt::coefficients_cols(&mut [&mut buffer[..]], offset);
        copy_into(col, &buffer);
    }
}

/// With [`Setup::map_files`], whether `q`'s values on the extension coset and their transforms are on the heap (its
/// three columns, `6 N` words, 0.75 GiB at `2^24` positions), copied into `Q`'s file once made: on iOS, whose
/// footprint has room for them (a 4 GB Android has not: there they are made in the file, each column transformed
/// through the heap).
const Q_ON_HEAP: bool = cfg!(target_os = "ios");

/// The `B` coefficients from the novel ones (or back), into a new column (no copy of `novel` first).
fn b_coefficients(novel: &[F64]) -> Vec<F64> {
    ntt::subset_sums_of_cols(&[novel]).pop().expect("one column")
}

/// The extension coset `D = β_{m+1} + V_{m+1}` (`2N` points, disjoint from `V_m`): its offset.
fn extension_offset(log_n: usize) -> F64 {
    beta()[log_n + 1]
}

/// The sub-cosets `Memory::Low` takes each coset's columns' values on, one at a time (2: their buffers half as long,
/// −0.3 GB at the proof's peak).
const SUBCOSETS: usize = 2;

/// The parts `Memory::Low` encodes each coset of `Q`'s codeword in (`lean_pcs_prover`'s `CommitOptions::parts`).
const QUOTIENT_PARTS: usize = 2;

/// The parts with [`Setup::map_files`]: the encode's buffer a quarter of a coset (0.34 GB at `2^24` positions); on
/// iOS, whose footprint has room for half a coset, two (four sweeps of `Q`'s file rather than eight; on a 4 GB Android
/// two were slower).
const FILES_QUOTIENT_PARTS: usize = if cfg!(target_os = "ios") { 2 } else { 4 };

const _: () =
    assert!(QUOTIENT_PARTS.is_power_of_two() && FILES_QUOTIENT_PARTS.is_power_of_two() && SUBCOSETS.is_power_of_two());

/// `Q`'s commitment, its words moved in: with `Memory::Fast` its codeword kept for the opening, with `Memory::Low`
/// none, each coset encoded in [`QUOTIENT_PARTS`] parts.
fn commit_quotient(words: Vec<F64>, vars: usize, memory: Memory) -> Committed {
    match memory {
        Memory::Fast => pcs_claim::lean_pcs::commit_leading(words, vars, true),
        Memory::Low => pcs_claim::lean_pcs::commit_leading_in_parts(words, vars, QUOTIENT_PARTS),
    }
}

/// What the prover keeps between its steps: the same proofs either way (`docs/prover.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Memory {
    /// `Q`'s codeword kept from its commitment to its openings (3.2 GB at `2^24` positions), whose level-0 rows are
    /// read from it, and `Q`'s stack kept between proofs (`Setup::spare`, its `11 N` words held: 1.5 GB).
    Fast,
    /// `Q` committed one replica at a time (its tree kept, a replica's buffer meanwhile), its openings' level-0 rows
    /// encoded again, no stack kept between proofs, and `σ`, `κ` on the extension coset made again each proof (0.54 GB
    /// less kept): the prover's live peak 9.5 → 6.3 GB, +0.3 s on AVX2.
    Low,
}

/// The setup: `σ` and `κ` on the prover's extension coset `D` (`extension_offset`; fixed by the circuit, so
/// computed once here, not per proof), and the committed stack of `σ`'s `B` coefficients
/// (`docs/recursion.md`: `κ` is not committed; the verifier sums it, and D8t's circuits have none).
pub struct Setup {
    /// `σ`'s values on `V_m`, the points `ω_(σ(i))`.
    pub sigma_on_v: Words,
    /// `σ` on `D` (`Memory::Fast`, or [`Setup::map_files`]), else empty.
    pub sigma_on_d: Words,
    /// `κ` on `D` (`Memory::Fast`), or its novel coefficients (`Memory::Low`); empty if `κ` is zero.
    pub kappa_on_d: Vec<F64>,
    kappa_novel: Vec<F64>,
    /// The stack's commitment and its words (`σ`'s `B` coefficients, `2^m`, its leading lanes).
    oracle: Oracle,
    words: Words,
    /// `Q`'s stack, which a proof's openings hand back once done with it, for the next proof to build its own `Q` in:
    /// every word of it is written again (`11 N` words held, 1.5 GB at `2^24`
    /// positions, kept between proofs).
    spare: Mutex<Vec<F64>>,
    /// What the proofs keep.
    pub memory: Memory,
    /// The directory of the files a proof's big tables are mapped from ([`Setup::map_files`]), if any.
    files: Option<std::path::PathBuf>,
    /// Those mappings, handed back by a proof for the next (their pages written again, not mapped again).
    spare_files: Mutex<Vec<SharedWords>>,
}

impl Setup {
    /// The setup of `circuit`, which must be valid ([`Circuit::validate`]: `Spec::of` checks it, once a circuit), for
    /// [`Memory::Fast`] proofs.
    pub fn new(circuit: &Circuit) -> Self {
        Self::with_memory(circuit, Memory::Fast)
    }

    /// [`Self::new`], for proofs keeping what `memory` says.
    pub fn with_memory(circuit: &Circuit, memory: Memory) -> Self {
        let (m, n) = (circuit.log_n, circuit.n());
        let sigma_on_v: Vec<F64> = parallel::map_collect(n, |i| point(circuit.sigma[i] as usize));
        let sigma = ntt::coefficients_cols_of(&[&sigma_on_v], F64::ZERO)
            .pop()
            .expect("one column");
        let kappa_zero = circuit.kappa.iter().all(|&k| k == F64::ZERO);
        let kappa = if kappa_zero {
            Vec::new()
        } else {
            let mut kappa = circuit.kappa.clone();
            ntt::coefficients(&mut kappa, F64::ZERO);
            kappa
        };
        // The claim at `t`'s digits is `σ(t)`, the one value the identity needs of the setup.
        let words = b_coefficients(&sigma);
        debug_assert_eq!(words.len(), n);
        // Its tree alone kept, not its codeword (537 MB at `2^24` positions, for the prover's whole life): every proof's
        // opening encodes the rows its first queries open again (about 10 ms on AVX2).
        let (oracle, words) = pcs_claim::lean_pcs::commit_leading(words, stack_vars(m)[2], false).into_parts();
        let offset = extension_offset(m);
        // With `Memory::Low`, `σ` and `κ` on `D` are made again each proof, coset by coset, from the stack's words
        // (`κ`'s from its coefficients, kept).
        let fast = memory == Memory::Fast;
        let on_d = |novel: &[F64]| {
            if fast && !novel.is_empty() {
                on_extension(novel, m, offset)
            } else {
                Vec::new()
            }
        };
        // With cubic formulas (`Circuit::cubic`) the quotient is taken on three cosets of `V_m` from the index `4N`, and
        // its slots on the coset `β_m + V_m` (`cubic_slots`): `σ` on these four, in this order.
        let sigma_on_d = if circuit.cubic() && fast {
            assert!(kappa_zero, "cubic formulas: no setup constant κ");
            let mut out = Vec::with_capacity(4 * n);
            for first in [4 * n, 5 * n, 6 * n, n] {
                out.extend(
                    ntt::on_coset_prefix_cols(&[&sigma[..]], first, m)
                        .pop()
                        .expect("one column"),
                );
            }
            out
        } else {
            on_d(&sigma)
        };
        Self {
            sigma_on_v: Words::Heap(sigma_on_v),
            sigma_on_d: Words::Heap(sigma_on_d),
            kappa_on_d: on_d(&kappa),
            kappa_novel: if fast { Vec::new() } else { kappa },
            oracle,
            words: Words::Heap(words),
            spare: Mutex::new(Vec::new()),
            memory,
            files: None,
            spare_files: Mutex::new(Vec::new()),
        }
    }

    /// For `Memory::Low`: `σ`'s values on `V_m` and the stack's words moved to read-only mappings of files in `dir`,
    /// `σ` on `D` made once into a shared mapping of one (rather than each proof), and each proof's `W`, `h` and `Q`
    /// in shared mappings of files there ([`pcs_claim::FileWords`], [`pcs_claim::SharedWords`]): file pages, which
    /// iOS does not count in an app's footprint and Android can write back and drop under pressure (π2 at `2^24`
    /// positions on 4 GB phones). The same proofs.
    ///
    /// # Errors
    ///
    /// If a file cannot be made, written or mapped; the tables not moved stay where they are.
    pub fn map_files(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        assert_eq!(self.memory, Memory::Low, "the low-memory provers' files");
        let n = self.sigma_on_v.len();
        let m = n.trailing_zeros() as usize;
        if self.sigma_on_d.is_empty() {
            let novel = b_coefficients(&self.words[..n]);
            let mut on_d = SharedWords::new(2 * n, dir)?;
            on_extension_into(&novel, m, extension_offset(m), &mut on_d);
            self.sigma_on_d = Words::Shared(on_d);
        }
        for table in [&mut self.sigma_on_v, &mut self.words] {
            if let Words::Heap(words) = table {
                *table = Words::File(FileWords::new(words, dir)?);
            }
        }
        self.files = Some(dir.to_owned());
        Ok(())
    }

    /// `len` words in a file mapping ([`Setup::map_files`]): a spare one of that length (its words those of the proof
    /// before: every one the proof reads it writes first, and the words of `Q`'s `G` slots are never written), or a
    /// new one, zero.
    fn shared_words(&self, len: usize) -> SharedWords {
        let dir = self.files.as_deref().expect("a directory for the files");
        let mut spare = self.spare_files.lock().expect("no panic held the spare files");
        if let Some(k) = spare.iter().position(|w| w.len() == len) {
            return spare.swap_remove(k);
        }
        drop(spare);
        SharedWords::new(len, dir).unwrap_or_else(|e| panic!("π2's tables in a file in {}: {e}", dir.display()))
    }

    /// `words`, if in a file mapping, kept for the next proof's [`Setup::shared_words`].
    fn keep_words(&self, words: Words) {
        if let Words::Shared(words) = words
            && let Ok(mut spare) = self.spare_files.lock()
        {
            spare.push(words);
        }
    }

    /// Whether the proofs' big tables are in files ([`Setup::map_files`]).
    pub fn has_files(&self) -> bool {
        self.files.is_some()
    }

    /// A buffer of `len` words for `Q`'s stack, the spare if it is that long, else zeros.
    fn stack(&self, len: usize) -> Vec<F64> {
        let spare = std::mem::take(&mut *self.spare.lock().expect("no panic held the spare"));
        if spare.len() == len {
            spare
        } else {
            drop(spare);
            parallel::map_collect(len, |_| F64::ZERO)
        }
    }

    pub fn root(&self) -> Hash {
        self.oracle.root
    }

    /// The setup commitment's out-of-domain answer.
    pub fn ood(&self) -> F192 {
        self.oracle.ood
    }

    /// The stack's words (`σ`'s `B` coefficients, `2^m`, its leading lanes).
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    /// The opening of `claim` on the setup commitment, which stays for the next proofs.
    pub fn open(&self, claim: &PcsClaim) -> pcs_claim::lean_pcs::Proof {
        self.oracle.open(&self.words, claim)
    }
}

/// A proof's committed stack: a commitment holding its words, or one whose words are in a file mapping
/// ([`Setup::map_files`]).
pub enum Stack {
    Heap(Committed),
    Lent(Oracle, Words),
}

impl Stack {
    pub fn words(&self) -> &[F64] {
        match self {
            Self::Heap(committed) => committed.words(),
            Self::Lent(_, words) => words,
        }
    }

    pub fn root(&self) -> Hash {
        match self {
            Self::Heap(committed) => committed.root,
            Self::Lent(oracle, _) => oracle.root,
        }
    }

    pub fn ood(&self) -> F192 {
        match self {
            Self::Heap(committed) => committed.ood,
            Self::Lent(oracle, _) => oracle.ood,
        }
    }

    /// An opening of `claim` that keeps the stack (the sumcheck fold's second claim on `W`, before its last).
    fn open_ref(&self, claim: &PcsClaim) -> pcs_claim::lean_pcs::Proof {
        match self {
            Self::Heap(committed) => pcs_claim::lean_pcs::open(committed, claim),
            Self::Lent(oracle, words) => oracle.open(words, claim),
        }
    }

    /// Its one opening, of `claim`: what it holds freed as the opening is done with it, its file mapping kept for
    /// `setup`'s next proof.
    fn open_once(self, claim: &PcsClaim, setup: &Setup) -> pcs_claim::lean_pcs::Proof {
        match self {
            Self::Heap(committed) => pcs_claim::lean_pcs::open_owned(committed, claim),
            Self::Lent(oracle, words) => {
                let proof = oracle.open(&words, claim);
                setup.keep_words(words);
                proof
            }
        }
    }
}

/// π2's IV: Keccak-256 of a tag, π1's contract IV, the setup commitment (its root, its out-of-domain answer as a
/// claim encodes it), the circuit's digest and `log_n` (one byte).
pub fn iv(pi1_iv: &[u8; 32], circuit_digest: &[u8; 32], setup_root: &Hash, setup_ood: F192, log_n: usize) -> [u8; 32] {
    primitives::hash::hash(
        &[
            b"leanvm-rec-iv-v4".as_slice(),
            pi1_iv,
            setup_root,
            &pcs_claim::element_bytes(setup_ood),
            circuit_digest,
            &[log_n as u8],
        ]
        .concat(),
    )
}

/// A public value as the stream carries it, one per [`Read`]: an integer, a root's 40 bytes as they are (π1's roots,
/// which its calls take as they are), an element of `E`.
#[derive(Clone, Copy, Debug)]
pub enum PublicValue {
    Integer(u64),
    Root([u8; ROOT_BYTES]),
    Scalar(F192),
    /// A claim's hash (`Read::Hash`): its 40 bytes in the stream.
    Hash([u8; PAYLOAD_BYTES]),
}

/// The public scalars: the public input's four words, then the values ([`Circuit::public_scalars`]).
pub fn public_scalars(public_input: &[u8; 32], values: &[PublicValue]) -> Vec<F192> {
    let mut out: Vec<F192> = statement_words(public_input).map(F192::from).to_vec();
    for v in values {
        match *v {
            PublicValue::Integer(x) => out.push(F192::new(x, 0, 0)),
            PublicValue::Root(bytes) => out.extend(root_halves(&bytes).map(F192::from)),
            PublicValue::Scalar(x) => out.push(x),
            PublicValue::Hash(w) => out.extend(payload_words(&w).map(F192::from)),
        }
    }
    out
}

/// A proof: the stream (the calldata after the public input), the roots, and what the openings need: each stack's
/// commitment, which holds its words.
pub struct Proved {
    pub stream: Vec<u8>,
    pub roots: [Hash; 2],
    pub witness: Stack,
    pub quotient: Stack,
    /// The verifier's reduction of the stream: its claims.
    pub reduced: Reduced<E>,
    /// Seconds per step.
    pub timings: Vec<(&'static str, f64)>,
}

/// The holes whose port does not hold: each hole `i` whose push (its pair's formula of its row, the port's fingerprint)
/// is not its public term's value `F_J`, or whose own value is not zero (no push reaches a hole: the linear copy argument
/// forces its pull to zero, `docs/recursion.md`). Empty for a witness.
fn broken_holes(circuit: &Circuit, w: &[F64], public: &[F192], gammas: &[F192]) -> Vec<usize> {
    let values: std::collections::HashMap<u32, F192> = circuit
        .public
        .iter()
        .map(|t| (t.tag, t.value.eval(&|c| public[c], gammas)))
        .collect();
    let mut out = vec![];
    for pair in circuit.pairs.iter().filter(|p| !p.pulls) {
        let formula = &circuit.formulas[pair.formula];
        for row in pair.first_row..pair.first_row + (1 << pair.log_rows) {
            let base = row << circuit.log_row;
            let i = base + pair.role;
            let push = formula.eval(&|c| F192::from(w[base + c]), gammas);
            if push != values[&circuit.sigma[i]] || w[i] != F64::ZERO {
                out.push(i);
            }
        }
    }
    out
}

/// The public side `c(α) = Σ_J F_J / (α + ω_{τ_J})` over the ports of nonzero value.
fn public_side(spec: &Spec, public: &[F192], alpha: F192, gammas: &[F192]) -> F192 {
    spec.port_terms.iter().fold(F192::ZERO, |acc, j| {
        acc + j.value.eval(&|c| public[c], gammas) * (alpha + F192::from(point(j.tag as usize))).inv()
    })
}

/// A linear form in `K` on eight points, its cells' indices permuted by a role.
struct KLin {
    /// The cells of coefficient 1, and the others with theirs (summed unreduced, one reduction).
    ones: Vec<usize>,
    scaled: Vec<(Kx8, usize)>,
    constant: F64,
}

impl KLin {
    fn new(l: &Lin, role: usize) -> Self {
        let terms = l.terms.iter().map(|&(c, cell)| (F64(c.value[0]), cell as usize ^ role));
        Self {
            ones: terms.clone().filter(|&(c, _)| c == F64::ONE).map(|(_, i)| i).collect(),
            scaled: terms
                .filter(|&(c, _)| c != F64::ONE)
                .map(|(c, i)| (Kx8::splat(c), i))
                .collect(),
            constant: l.constant.map_or(F64::ZERO, |c| F64(c.value[0])),
        }
    }

    #[inline(always)]
    fn eval(&self, cells: &[Kx8]) -> Kx8 {
        let sum = self
            .ones
            .iter()
            .fold(Kx8::splat(self.constant), |acc, &i| acc + cells[i]);
        if self.scaled.is_empty() {
            sum
        } else {
            sum + self
                .scaled
                .iter()
                .fold(Kx8U::zero(), |acc, &(c, i)| acc + Kx8U::product(c, cells[i]))
                .reduce()
        }
    }
}

/// A group's formula on the extension coset: in `K` (every internal push), linear in `E` (a port's fingerprint, its
/// powers of `γ` evaluated), or any other formula of `E` (point by point).
enum Compiled {
    K {
        lin: KLin,
        products: Vec<(F64, KLin, KLin)>,
        /// Products of three (the packed Keccak-f's χ, `Circuit::cubic`).
        cubics: Vec<(F64, KLin, KLin, KLin)>,
    },
    ELinear {
        terms: Vec<(ESplat, usize)>,
        constant: F192,
    },
    E {
        formula: Formula,
        role: usize,
    },
}

impl Compiled {
    fn new(f: &Formula, role: usize, gammas: &[F192]) -> Self {
        if f.is_base() {
            Compiled::K {
                lin: KLin::new(&f.lin, role),
                products: f
                    .products
                    .iter()
                    .map(|(c, a, b)| (F64(c.value[0]), KLin::new(a, role), KLin::new(b, role)))
                    .collect(),
                cubics: f
                    .cubics
                    .iter()
                    .map(|(k, a, b, c)| {
                        (
                            F64(k.value[0]),
                            KLin::new(a, role),
                            KLin::new(b, role),
                            KLin::new(c, role),
                        )
                    })
                    .collect(),
            }
        } else if f.products.is_empty() && f.cubics.is_empty() {
            Compiled::ELinear {
                terms: f
                    .lin
                    .terms
                    .iter()
                    .map(|(c, cell)| (ESplat::new(c.eval(gammas)), *cell as usize ^ role))
                    .collect(),
                constant: f.lin.constant.map_or(F192::ZERO, |c| c.eval(gammas)),
            }
        } else {
            Compiled::E {
                formula: f.clone(),
                role,
            }
        }
    }
}

/// The `K` groups' pushes `Σ_g S_g (E_g + w)` (and every group's `S_g w`) as one quadratic form of the row's cells,
/// `Σ_a c_a (L_a + Σ_b T_ab c_b) + T_1`, whose coefficients are `K`-combinations of the groups' indicator sums. On a
/// chunk the wide pairs' indicators are periodic (`pv` vectors), and so are these combinations: they are computed once
/// a chunk, and a point's share costs one product a distinct monomial of the formulas (rather than one a product of
/// each group's formula, and one a group).
struct Quadratic {
    /// The cells `a` with products, each with its cells `b` (`T_ab`'s coefficients, then `L_a`'s, in this order).
    rows: Vec<(usize, Vec<usize>)>,
    /// The cells with a linear coefficient alone (one coefficient each, after the rows').
    linear: Vec<usize>,
    /// The coefficients a chunk's vector reads (the constant `T_1` last).
    len: usize,
    /// Each group's share: `(coefficient, factor)`, `T[coefficient] += factor S_g`.
    shares: Vec<Vec<(usize, F64)>>,
}

impl Quadratic {
    /// The plan of `spec`'s groups `groups` (rows of `width` cells; `shares[i]` is `groups[i]`'s): `K` groups' formulas
    /// expanded into monomials of their cells (`cell ^ role`), and every group's `w = c_0` (the push `E_g + w`).
    fn new(spec: &Spec, groups: &[usize], width: usize) -> Self {
        use std::collections::BTreeMap;
        let k = |c: &super::circuit::Coeff| F64(c.value[0]);
        // Each group's monomials: `(a, b)` with `a <= b`, `(a, NONE)` linear, `(NONE, NONE)` the constant.
        const NONE: usize = usize::MAX;
        let monomials: Vec<BTreeMap<(usize, usize), F64>> = groups
            .iter()
            .map(|&g| &spec.groups[g])
            .map(|g| {
                let mut m = BTreeMap::new();
                let mut add = |key: (usize, usize), c: F64| *m.entry(key).or_insert(F64::ZERO) += c;
                add((0, NONE), F64::ONE);
                if g.formula.is_base() {
                    let role = g.role;
                    let f = &g.formula;
                    let terms = |l: &Lin| -> Vec<(F64, usize)> {
                        l.terms.iter().map(|(c, cell)| (k(c), *cell as usize ^ role)).collect()
                    };
                    terms(&f.lin).into_iter().for_each(|(c, cell)| add((cell, NONE), c));
                    if let Some(c) = &f.lin.constant {
                        add((NONE, NONE), k(c));
                    }
                    for (c, a, b) in &f.products {
                        let c = k(c);
                        let (ka, kb) = (a.constant.as_ref().map(k), b.constant.as_ref().map(k));
                        for &(x, i) in &terms(a) {
                            for &(y, j) in &terms(b) {
                                add((i.min(j), i.max(j)), c * x * y);
                            }
                            if let Some(kb) = kb {
                                add((i, NONE), c * x * kb);
                            }
                        }
                        if let Some(ka) = ka {
                            terms(b).into_iter().for_each(|(y, j)| add((j, NONE), c * ka * y));
                            if let Some(kb) = kb {
                                add((NONE, NONE), c * ka * kb);
                            }
                        }
                    }
                }
                m.retain(|_, c| *c != F64::ZERO);
                m
            })
            .collect();
        // The coefficients' order: each row's products then its linear coefficient, the linear cells, the constant.
        let mut products: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut linear = vec![false; width];
        for m in &monomials {
            for &(a, b) in m.keys() {
                if a != NONE && b != NONE {
                    products.entry(a).or_default().push(b);
                } else if a != NONE {
                    linear[a] = true;
                }
            }
        }
        let mut index = BTreeMap::new();
        let mut rows = vec![];
        let mut len = 0;
        for (a, mut bs) in products {
            bs.sort_unstable();
            bs.dedup();
            for &b in &bs {
                index.insert((a, b), len);
                len += 1;
            }
            index.insert((a, NONE), len);
            len += 1;
            rows.push((a, bs));
        }
        let linear: Vec<usize> = (0..width)
            .filter(|a| linear[*a] && !index.contains_key(&(*a, NONE)))
            .collect();
        for &a in &linear {
            index.insert((a, NONE), len);
            len += 1;
        }
        index.insert((NONE, NONE), len);
        len += 1;
        let shares = monomials
            .iter()
            .map(|m| m.iter().map(|(key, &c)| (index[key], c)).collect())
            .collect();
        Self {
            rows,
            linear,
            len,
            shares,
        }
    }

    /// A chunk's coefficients, `pv` sets of [`Self::len`]: the `g`-th planned group's wide sum at vector `k` is
    /// `sum(g, k)` (`None`: no wide pair).
    fn coefficients(&self, pv: usize, sum: impl Fn(usize, usize) -> Option<Kx8>) -> Vec<Kx8> {
        let mut t = vec![Kx8::splat(F64::ZERO); pv * self.len];
        for (g, shares) in self.shares.iter().enumerate() {
            for k in 0..pv {
                let Some(s) = sum(g, k) else { continue };
                let t = &mut t[k * self.len..(k + 1) * self.len];
                for &(i, c) in shares {
                    t[i] = t[i] + if c == F64::ONE { s } else { Kx8::splat(c) * s };
                }
            }
        }
        t
    }

    /// The form at a vector's `cells`, its coefficients `t`, unreduced.
    #[inline(always)]
    fn eval(&self, t: &[Kx8], cells: &[Kx8]) -> Kx8U {
        let mut t = t.iter();
        let mut next = || *t.next().expect("the plan's coefficients");
        let mut acc = Kx8U::zero();
        for (a, bs) in &self.rows {
            let inner = bs
                .iter()
                .fold(Kx8U::zero(), |acc, &b| acc + Kx8U::product(next(), cells[b]));
            acc = acc + Kx8U::product(inner.reduce() + next(), cells[*a]);
        }
        for &a in &self.linear {
            acc = acc + Kx8U::product(next(), cells[a]);
        }
        acc + Kx8U::product(next(), Kx8::splat(F64::ONE))
    }
}

/// The lanes of eight elements.
fn lanes(x: Kx8) -> [F64; 8] {
    x.to_row().0
}

/// Eight elements of `E` as lanes.
fn ex8(x: [F192; 8]) -> Ex8 {
    let limb = |k: usize| Kx8::new(x.map(|e| F64([e.c0, e.c1, e.c2][k])));
    Ex8::from_limbs([limb(0), limb(1), limb(2)])
}

/// A formula of `K`'s value at eight points' cells.
#[inline(always)]
fn k_value(lin: &KLin, products: &[(F64, KLin, KLin)], cubics: &[(F64, KLin, KLin, KLin)], cells: &[Kx8]) -> Kx8 {
    if !cubics.is_empty() {
        let p = products.iter().fold(Kx8U::zero(), |acc, (c, a, b)| {
            let (x, y) = (a.eval(cells), b.eval(cells));
            acc + Kx8U::product(if *c == F64::ONE { x } else { Kx8::splat(*c) * x }, y)
        });
        let q = cubics.iter().fold(p, |acc, (k, a, b, c)| {
            let (x, y, z) = (a.eval(cells), b.eval(cells), c.eval(cells));
            acc + Kx8U::product(Kx8::splat(*k) * x * y, z)
        });
        lin.eval(cells) + q.reduce()
    } else if products.is_empty() {
        lin.eval(cells)
    } else {
        let p = products.iter().fold(Kx8U::zero(), |acc, (c, a, b)| {
            let (x, y) = (a.eval(cells), b.eval(cells));
            acc + Kx8U::product(if *c == F64::ONE { x } else { Kx8::splat(*c) * x }, y)
        });
        lin.eval(cells) + p.reduce()
    }
}

impl Compiled {
    /// Its value at eight points' cells (`cells[c]` the cell `c` of the lanes' rows, before the role's permutation).
    fn eval(&self, cells: &[Kx8], gammas: &[F192]) -> Ex8 {
        match self {
            Compiled::K { lin, products, cubics } => Ex8::from_k(k_value(lin, products, cubics, cells)),
            Compiled::ELinear { terms, constant } => {
                let mut v = MixedSum::default();
                terms.iter().for_each(|(c, cell)| v.add(c, cells[*cell]));
                v.reduce() + Ex8::splat(*constant)
            }
            Compiled::E { formula, role } => {
                let rows: Vec<[F64; 8]> = cells.iter().map(|&c| lanes(c)).collect();
                ex8(std::array::from_fn(|l| {
                    formula.eval(&|c| F192::from(rows[c ^ role][l]), gammas)
                }))
            }
        }
    }
}

/// `f(i, a_i, b_i, c_i)` for every chunk `i` of `chunk` words of the three slices, of the same length, in parallel.
fn chunks_mut3<F>(a: &mut [F64], b: &mut [F64], c: &mut [F64], chunk: usize, f: F)
where
    F: Fn(usize, &mut [F64], &mut [F64], &mut [F64]) + Sync,
{
    assert!(
        [b.len(), c.len()].iter().all(|&l| l == a.len()),
        "chunks_mut3: slices differ in length"
    );
    parallel::map_reduce_chunks_mut(
        [a, b, c],
        [chunk; 3],
        || (),
        || (),
        |(), (), i, [a, b, c]| f(i, a, b, c),
        |(), ()| (),
    );
}

/// `q`'s values on `D = β_{m+1} + V_{m+1}` (`extension_offset`), limb by limb, eight consecutive points at a time
/// (`quotient::ntt`'s lanes: one carry-less product for eight), then its novel coefficients (degree below `2N`): `q =
/// (h D + w (α + σ) + (P_v + κ)(α + x)) / Z_V`, `D = (α + x)(α + σ)`, `P_v = w + Σ_p I_p (E_p + w)` over every pair (the
/// internal ones in `K`, the ports' fingerprints in `E`).
#[allow(clippy::too_many_arguments)]
fn quotient_on_extension(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    w_novel: &[F64],
    h_novel: [&[F64]; 3],
    [alpha, gamma]: [F192; 2],
    [l0, l1, l2]: [&mut [F64]; 3],
    in_file: bool,
) {
    let (m, r, n) = (circuit.log_n, circuit.log_row, circuit.n());
    // With cubic formulas `q` is below `3N`: its values on three cosets of `V_m` in `β_{m+2} + V_{m+2}` (the indices
    // from `4N`), then its digits in radix `Z` from the three cosets' own coefficients (below).
    let (cosets, base) = if spec.cubic { (3, 4) } else { (2, 2) };
    let big = cosets * n;
    let offset = if spec.cubic { beta()[m + 2] } else { extension_offset(m) };
    let profile = std::env::var_os("PI2_PROFILE").is_some();
    let mut clock = Instant::now();
    let mut lap = |name: &str| {
        if profile && !name.is_empty() {
            eprintln!("    q: {:7.3} s  {name}", clock.elapsed().as_secs_f64());
        }
        clock = Instant::now();
    };
    if profile {
        let mut hist = std::collections::BTreeMap::new();
        spec.pairs
            .iter()
            .for_each(|p| *hist.entry(p.log_rows).or_insert(0usize) += 1);
        let kinds = spec.groups.iter().fold([0usize; 3], |mut k, g| {
            k[if g.formula.is_base() {
                0
            } else if g.formula.products.is_empty() {
                1
            } else {
                2
            }] += 1;
            k
        });
        let terms: usize = spec.groups.iter().map(|g| g.formula.lin.terms.len()).sum();
        let products: usize = spec.groups.iter().map(|g| g.formula.products.len()).sum();
        eprintln!(
            "    q: m {m} r {r}; {} pairs by log_rows {hist:?}; {} pull-less; {} groups (K, E-linear, E: {kinds:?}), {terms} terms, {products} products; {} public terms",
            spec.pairs.len(),
            spec.pull_less.len(),
            spec.groups.len(),
            spec.port_terms.len()
        );
    }
    let (sd, kd) = (&setup.sigma_on_d, &setup.kappa_on_d);
    let gammas = primitives::field::powers(gamma, spec.max_gamma + 1);

    // `Z_V` on `D`: `w_m(β_{m+1}) + ω_{i >> m}`, one value per coset of `V_m`, and its inverses.
    let zv_off = chain(offset, m + 1)[m];
    let zv: Vec<F64> = (0..cosets).map(|c| zv_off + point(c)).collect();
    let zv_inv: Vec<F64> = zv.iter().map(|z| z.inv()).collect();

    // The normalised `Ẑ_s` on `D`, linear: at `β_{m+1}`, and on the low and high bits of the index.
    let s_max = spec.max_log_rows();
    // `Ẑ_0(x) … Ẑ_{s_max}(x)`, each from the one before.
    let zhats = |x: F64| -> Vec<F64> {
        let mut out = Vec::with_capacity(s_max + 1);
        let mut z = x;
        out.push(z);
        for &c in &spec.c[..s_max] {
            z = z + c * z.square();
            out.push(z);
        }
        out
    };
    // A table of `Ẑ_s` at `count` points, `s` major.
    let table = |count: usize, at: &(dyn Fn(usize) -> F64 + Sync)| -> Vec<Vec<F64>> {
        let rows: Vec<Vec<F64>> = parallel::map_collect(count, |j| zhats(at(j)));
        (0..=s_max).map(|s| rows.iter().map(|r| r[s]).collect()).collect()
    };
    const LOW: usize = 12;
    let at_offset: Vec<F64> = zhats(offset);
    let low = table(1 << LOW, &point);
    let high = table((big >> LOW).max(1), &|j| point(j << LOW));

    // The indicators, a chunk of `run` points at a time: a chunk lies in one coset of `V_m` (one `Z_V` value) and
    // fixes the index's bits from `log run` up. `Ẑ_s` vanishes on `U_s = ⟨β_r, …, β_{r+s-1}⟩`, so pair `p`'s indicator
    // reads the bits below `r` and from `r + s_p` up only: if `r + s_p ≥ log run` it is periodic in the chunk, of
    // period `2^r` (a *wide* pair: `period` points of it per chunk); otherwise it is computed at every point of the
    // chunk. Every chunk's indicators are one batched inversion.
    let width = 1usize << r;
    // Chunks of `2^12` points; in rows of 32 (S32) of `2^11`, so that its blocks of 64 rows are wide (their
    // indicators periodic in a chunk). Not in rows of 8: D8t's chunks, and so its prover's work, unchanged.
    let log_run = if r >= 5 { LOW - 1 } else { LOW };
    let run = n.min(1 << log_run);
    // A vector of eight points lies in one row (`Φ` is one value on it).
    assert!(r >= 3 && run.is_power_of_two() && run >= 8 * width);
    let log_run = run.trailing_zeros() as usize;
    let period = width.max(8);
    let pv = period / 8;
    let wide: Vec<bool> = spec
        .pairs
        .iter()
        .map(|p| period <= run && r + p.log_rows >= log_run)
        .collect();
    // Pair `p`'s vectors in a chunk's table: from `at[p]`, `pv` of them if wide, else `run / 8`.
    let mut at = Vec::with_capacity(spec.pairs.len());
    let mut vectors = 0;
    for &w in &wide {
        at.push(vectors);
        vectors += if w { pv } else { run / 8 };
    }
    let narrow = |members: &[usize]| -> Vec<usize> { members.iter().copied().filter(|&p| !wide[p]).collect() };

    let pairs: Vec<(usize, F64)> = spec.pairs.iter().map(|p| (p.log_rows, p.z)).collect();
    let groups: Vec<(Compiled, &[usize], Vec<usize>)> = spec
        .groups
        .iter()
        .map(|g| {
            (
                Compiled::new(&g.formula, g.role, &gammas),
                &g.pairs[..],
                narrow(&g.pairs),
            )
        })
        .collect();
    // The internal groups' wide parts, as one quadratic form of the row's cells whose coefficients are periodic in a
    // chunk ([`Quadratic`]); their narrow pairs are evaluated group by group. The port groups (their fingerprints in
    // `E`) group by group.
    let internal: Vec<usize> = (0..groups.len()).filter(|&g| spec.groups[g].pulls).collect();
    // The groups with a cubic formula (`Circuit::cubic`) are evaluated group by group, their indicators' sums whole.
    let internal_cubic: Vec<usize> = (internal.iter().copied())
        .filter(|&g| !spec.groups[g].formula.cubics.is_empty())
        .collect();
    assert!(
        internal.iter().all(|&g| matches!(groups[g].0, Compiled::K { .. })),
        "the internal pushes are in K"
    );
    let internal: Vec<usize> = (internal.iter().copied())
        .filter(|g| !internal_cubic.contains(g))
        .collect();
    let quadratic = Quadratic::new(spec, &internal, width);
    let has_wide: Vec<bool> = spec.groups.iter().map(|g| g.pairs.iter().any(|&p| wide[p])).collect();
    let internal_narrow: Vec<usize> = internal.iter().copied().filter(|&g| !groups[g].2.is_empty()).collect();
    let ports: Vec<usize> = (0..groups.len()).filter(|&g| !spec.groups[g].pulls).collect();
    let alpha8 = Ex8::splat(alpha);
    let alpha2 = Ex8::splat(alpha * alpha);
    let zero8 = Kx8::splat(F64::ZERO);
    let one8 = Kx8::splat(F64::ONE);
    // `x` at a chunk's points: `offset + ω_start + ω_(8 j + l)` (the index's bits below `log run` and above are
    // disjoint), a table of the chunk's vectors plus one constant.
    let x_low: Vec<Kx8> = (0..run / 8)
        .map(|j| Kx8::new(std::array::from_fn(|l| point(8 * j + l))))
        .collect();

    assert!(l0.len() == big && l1.len() == big && l2.len() == big);
    // One coset `offset + ω_(c N) + V_m = ω_((2 + c) N) + V_m` of `D` at a time: `w`'s and `h`'s values there (one
    // transform of `N` each, from their coefficients, the four in the same dispatches, into buffers the cosets share),
    // then the numerators on it.
    // With `Memory::Low`, `σ`'s and `κ`'s values on each coset too, from their coefficients (`σ`'s kept on `D` in a
    // file with `Setup::map_files`): the setup's words are `σ`'s `B` coefficients, whose subset sums are its novel
    // ones; `κ`'s are kept (none in D8t's circuits).
    let sigma_again = sd.is_empty();
    assert!(
        sigma_again || sd.len() == (cosets + spec.cubic as usize) * n,
        "σ on the quotient's cosets"
    );
    let kappa_again = !setup.kappa_novel.is_empty();
    let sk_clock = Instant::now();
    let kappa_zero = setup.kappa_on_d.is_empty() && !kappa_again;
    let sk_novel: Vec<Vec<F64>> = if sigma_again {
        ntt::subset_sums_of_cols(&[&setup.words()[..n]])
    } else {
        Vec::new()
    };
    if profile && sigma_again {
        eprintln!(
            "    q: {:7.3} s  σ, κ: coefficients from the setup's words",
            sk_clock.elapsed().as_secs_f64()
        );
    }
    let mut polys: Vec<&[F64]> = vec![w_novel, h_novel[0], h_novel[1], h_novel[2]];
    polys.extend(sk_novel.iter().map(|c| &c[..]));
    if kappa_again {
        polys.push(&setup.kappa_novel);
    }
    let mut on_coset: Vec<Vec<F64>> = vec![];
    let (mut transforms, mut numerator) = (0.0, 0.0);
    // With `Memory::Low`, each coset in `parts` sub-cosets of `V_{m - log parts}`, the columns' values on one at a time
    // ([`SUBCOSETS`]).
    let parts: usize = if setup.memory == Memory::Low { SUBCOSETS } else { 1 };
    assert!(parts.is_power_of_two(), "sub-cosets a power of two");
    // A sub-coset holds whole chunks (small circuits: one sub-coset a coset).
    let parts = parts.min(n / run).max(1);
    let lp = parts.trailing_zeros() as usize;
    let per = n / parts;
    for sub in 0..cosets * parts {
        let coset = sub / parts;
        let clock = Instant::now();
        let first = ((base * parts) + sub) << (m - lp);
        debug_assert_eq!(point(first), offset + point(sub * per));
        if sub == 0 || parts > 1 {
            // The last sub-coset's buffers freed first.
            drop(std::mem::take(&mut on_coset));
            on_coset = ntt::on_coset_prefix_cols(&polys, first, m - lp);
        } else {
            let mut buffers: Vec<&mut [F64]> = on_coset.iter_mut().map(|b| &mut b[..]).collect();
            ntt::values_from_cols(&polys, &mut buffers, point(first));
        }
        let [wd, h0d, h1d, h2d] = &on_coset[..4] else {
            unreachable!("four columns")
        };
        // `σ` and `κ` on the coset, by the index in it (the setup's words are `σ`'s alone).
        let sd: &[F64] = if sigma_again {
            &on_coset[4]
        } else {
            &sd[sub * per..(sub + 1) * per]
        };
        let kd: &[F64] = if kappa_zero {
            &[]
        } else if kappa_again {
            &on_coset[4 + sigma_again as usize]
        } else {
            &kd[sub * per..(sub + 1) * per]
        };
        let hd = [h0d, h1d, h2d];
        transforms += clock.elapsed().as_secs_f64();
        let clock = Instant::now();
        let quarter = sub * per..(sub + 1) * per;
        let (l0, l1, l2) = (&mut l0[quarter.clone()], &mut l1[quarter.clone()], &mut l2[quarter]);
        chunks_mut3(l0, l1, l2, run, |chunk, o0, o1, o2| {
            let start = sub * per + chunk * run;
            // The chunk's indicators: denominators, then one batched inversion, times `Z_V`.
            let mut table = vec![one8; vectors];
            for (p, &(s, z)) in pairs.iter().enumerate() {
                let len = if wide[p] { pv } else { run / 8 };
                for v in 0..len {
                    let i = start + 8 * v;
                    table[at[p] + v] =
                        Kx8::load(&low[s][i & ((1 << LOW) - 1)..]) + Kx8::splat(at_offset[s] + high[s][i >> LOW] + z);
                }
            }
            // Four interleaved chains (vector `i` in chain `i mod 4`), so that the products' latencies overlap; one
            // inversion of their product, each chain's inverse from it.
            let mut prefix = vec![one8; vectors];
            let mut acc = [one8; 4];
            for (i, (pre, &d)) in prefix.iter_mut().zip(&table).enumerate() {
                *pre = acc[i % 4];
                acc[i % 4] = acc[i % 4] * d;
            }
            let (p01, p23) = (acc[0] * acc[1], acc[2] * acc[3]);
            let inv_all = Kx8::new(lanes(p01 * p23).map(|x| x.inv())) * Kx8::splat(zv[coset]);
            let (i01, i23) = (inv_all * p23, inv_all * p01);
            let mut inv = [i01 * acc[1], i01 * acc[0], i23 * acc[3], i23 * acc[2]];
            for (i, (d, &pre)) in table.iter_mut().zip(&prefix).enumerate().rev() {
                let next = inv[i % 4] * *d;
                *d = inv[i % 4] * pre;
                inv[i % 4] = next;
            }
            drop(prefix);
            // The wide pairs' sums by group, `pv` vectors each.
            let wide_sum = |members: &[usize], k: usize| {
                members
                    .iter()
                    .filter(|&&p| wide[p])
                    .fold(zero8, |acc, &p| acc + table[at[p] + k])
            };
            let group_wide: Vec<Kx8> = groups
                .iter()
                .flat_map(|(_, members, _)| (0..pv).map(|k| wide_sum(members, k)).collect::<Vec<_>>())
                .collect();
            let coefficients = quadratic.coefficients(pv, |i, k| {
                let g = internal[i];
                has_wide[g].then(|| group_wide[g * pv + k])
            });
            let x_start = Kx8::splat(offset + point(start));
            let zv_inv8 = Kx8::splat(zv_inv[coset]);

            let mut cells = vec![one8; width];
            for j in 0..run / 8 {
                let i = start + 8 * j;
                let jw = j % pv;
                // Lane `l` is the point `i + l`, its row's cell `c` the point `(i + l) ^ c`.
                for (c, cell) in cells.iter_mut().enumerate() {
                    *cell = Kx8::load(&wd[(i ^ (c & !7)) & (per - 1)..]).xor_lanes(c & 7);
                }
                let w = cells[0];
                // `P_v - w` of the internal groups: their wide share (the quadratic form), then their narrow pairs'.
                let mut pushed = quadratic.eval(&coefficients[jw * quadratic.len..(jw + 1) * quadratic.len], &cells);
                let mut selected = zero8;
                for &g in &internal_narrow {
                    let (compiled, _, narrow) = &groups[g];
                    let narrow_sum = narrow.iter().fold(zero8, |acc, &p| acc + table[at[p] + j]);
                    selected = selected + narrow_sum;
                    if let Compiled::K { lin, products, cubics } = compiled {
                        pushed = pushed + Kx8U::product(narrow_sum, k_value(lin, products, cubics, &cells));
                    }
                }
                for &g in &internal_cubic {
                    let (compiled, _, narrow) = &groups[g];
                    let wide_part = if has_wide[g] { group_wide[g * pv + jw] } else { zero8 };
                    let sum = narrow.iter().fold(wide_part, |acc, &p| acc + table[at[p] + j]);
                    selected = selected + sum;
                    if let Compiled::K { lin, products, cubics } = compiled {
                        pushed = pushed + Kx8U::product(sum, k_value(lin, products, cubics, &cells));
                    }
                }
                let ix = i & (per - 1);
                let kappa = if kappa_zero { zero8 } else { Kx8::load(&kd[ix..]) };
                let sigma = Kx8::load(&sd[ix..]);
                let x = x_start + x_low[j];
                // `p = P_v + κ` but the ports' share, in `K`.
                let p = w + (pushed + Kx8U::product(w, selected)).reduce() + kappa;
                let h = Ex8::from_limbs([
                    Kx8::load(&hd[0][ix..]),
                    Kx8::load(&hd[1][ix..]),
                    Kx8::load(&hd[2][ix..]),
                ]);
                let d = alpha2 + alpha8.mul_k(x + sigma) + Ex8::from_k(x * sigma);
                // `h D + w (α + σ) + p (α + x)`, the `K` parts summed first.
                let mut num = h * d + alpha8.mul_k(w + p) + Ex8::from_k(w * sigma + p * x);
                // The ports' share `Σ_g S_g (E_g + w)`, times `α + x`.
                if !ports.is_empty() {
                    let mut e = Ex8::splat(F192::ZERO);
                    for &g in &ports {
                        let (compiled, _, narrow) = &groups[g];
                        let sum = narrow
                            .iter()
                            .fold(group_wide[g * pv + jw], |acc, &p| acc + table[at[p] + j]);
                        e = e + (compiled.eval(&cells, &gammas) + Ex8::from_k(w)).mul_k(sum);
                    }
                    num = num + e * (alpha8 + Ex8::from_k(x));
                }
                let [q0, q1, q2] = num.mul_k(zv_inv8).limbs();
                o0[8 * j..8 * j + 8].copy_from_slice(&q0.to_row().0);
                o1[8 * j..8 * j + 8].copy_from_slice(&q1.to_row().0);
                o2[8 * j..8 * j + 8].copy_from_slice(&q2.to_row().0);
            }
        });
        numerator += clock.elapsed().as_secs_f64();
    }
    drop(on_coset);
    if profile {
        eprintln!("    q: {transforms:7.3} s  w, h on D");
        eprintln!("    q: {numerator:7.3} s  the numerators over Z_V");
    }
    lap(""); // the clock, from here
    if spec.cubic {
        // On coset `j` (`Z = z_j`) `q` is `r_0 + z_j r_1 + z_j² r_2`, below `N`: the cosets' coefficients (nine transforms
        // of `N`), then the digits by Lagrange in `Z`: `r_2 = Σ_j c_j / d_j`, `r_1 = Σ_j c_j (z_a + z_b) / d_j`, `r_0 = Σ_j
        // c_j z_a z_b / d_j`, `d_j = (z_j + z_a)(z_j + z_b)`.
        let offsets: Vec<F64> = (0..9).map(|k| offset + point((k % 3) * n)).collect();
        {
            let mut cols: Vec<&mut [F64]> = Vec::with_capacity(9);
            for l in [&mut *l0, &mut *l1, &mut *l2] {
                let (a, rest) = l.split_at_mut(n);
                let (b, c) = rest.split_at_mut(n);
                cols.extend([a, b, c]);
            }
            ntt::coefficients_cols_each(&mut cols, &offsets);
        }
        let lagrange: [[F64; 3]; 3] = std::array::from_fn(|j| {
            let (a, b) = (zv[(j + 1) % 3], zv[(j + 2) % 3]);
            let d = ((zv[j] + a) * (zv[j] + b)).inv();
            [a * b * d, (a + b) * d, d]
        });
        let run = n.min(1 << 12);
        for l in [l0, l1, l2] {
            let (a, rest) = l.split_at_mut(n);
            let (b, c) = rest.split_at_mut(n);
            chunks_mut3(a, b, c, run, |_, a, b, c| {
                for j in 0..a.len() {
                    let v = [a[j], b[j], c[j]];
                    let digit = |i: usize| lagrange[0][i] * v[0] + lagrange[1][i] * v[1] + lagrange[2][i] * v[2];
                    (a[j], b[j], c[j]) = (digit(0), digit(1), digit(2));
                }
            });
        }
        lap("q's digits (three cosets)");
        return;
    }
    // The three columns' transforms in the same dispatches; in a file, one at a time through the heap.
    if in_file {
        coefficients_through_heap([l0, l1, l2], offset);
    } else {
        ntt::coefficients_cols(&mut [l0, l1, l2], offset);
    }
    lap("q's coefficients");
}

/// The inverses of `d` (all nonzero) by one inversion.
fn batch_inverse<T: Copy + std::ops::Mul<Output = T>>(d: &[T], one: T, inv: impl Fn(T) -> T) -> Vec<T> {
    let mut prefix = Vec::with_capacity(d.len());
    let mut acc = one;
    for &x in d {
        prefix.push(acc);
        acc = acc * x;
    }
    let mut inverse = inv(acc);
    let mut out = vec![one; d.len()];
    for i in (0..d.len()).rev() {
        out[i] = inverse * prefix[i];
        inverse = inverse * d[i];
    }
    out
}

/// [`cubic_slots_reference`]'s slots with the constant `c` from sums over `V` (16 transforms of `N` words, not 23).
///
/// `N = x r_1 + c + D C` vanishes on `V`; `B' = N / (x Z)` is a polynomial iff `N'(0) = 0`. For `f` below `N`,
/// `f'(0) = Σ_{v ≠ 0} f(v) / v + κ f(0)` (Lagrange on `V`, `Z' = a_0` constant; `κ = Σ_{v ≠ 0} 1 / v`, from `f = 1`).
/// With `C(v) = (v r_1(v) + c) / D(v)`: `C(0) = c / D(0)`, `C'(0) = S_g + c (S_e + κ / D(0))`, `S_g = Σ_{v ≠ 0} r_1(v) /
/// D(v)`, `S_e = Σ_{v ≠ 0} 1 / (v D(v))`, and `N'(0) = r_1(0) + D'(0) C(0) + D(0) C'(0) = 0` gives
/// `c (D'(0) / D(0) + D(0) S_e + κ) = r_1(0) + D(0) S_g`, `D'(0) = α + σ(0) + α σ'(0)`.
///
/// `check`: the witness is one (the tests' dishonest witnesses leave a `q` that is no polynomial below `3N`, and a
/// false claim on `Q`).
fn cubic_slots(
    circuit: &Circuit,
    setup: &Setup,
    alpha: F192,
    [l0, l1, l2]: [&mut [F64]; 3],
    dinv: [&[F64]; 3],
    check: bool,
) {
    let (m, n) = (circuit.log_n, circuit.n());
    if check && std::env::var_os("PI2_SLOTS_CHECK").is_some() {
        let mut copy = [l0.to_vec(), l1.to_vec(), l2.to_vec()];
        let [a, b, c] = &mut copy;
        cubic_slots_reference(circuit, setup, alpha, [&mut a[..], &mut b[..], &mut c[..]]);
        cubic_slots_fast(circuit, setup, alpha, [&mut *l0, &mut *l1, &mut *l2], dinv);
        for (l, r) in [&*l0, &*l1, &*l2].into_iter().zip(&copy) {
            assert!(l[..3 * n] == r[..3 * n], "the slots are the reference's");
        }
        eprintln!("    slots: checked against the reference (m = {m})");
    } else {
        cubic_slots_fast(circuit, setup, alpha, [l0, l1, l2], dinv);
    }
}

fn cubic_slots_fast(circuit: &Circuit, setup: &Setup, alpha: F192, [l0, l1, l2]: [&mut [F64]; 3], dinv: [&[F64]; 3]) {
    let (m, n) = (circuit.log_n, circuit.n());
    let profile = std::env::var_os("PI2_PROFILE").is_some();
    let mut clock = Instant::now();
    let mut lap = |name: &str| {
        if profile {
            eprintln!("    slots: {:7.3} s  {name}", clock.elapsed().as_secs_f64());
        }
        clock = Instant::now();
    };
    // Chunks of whole blocks of `BLOCK` vectors of eight points (one batched inversion a block).
    const BLOCK: usize = 128;
    let run = n.min(8 * BLOCK);
    assert!(n >= 8, "eight points a vector");
    let sv: &[F64] = &setup.sigma_on_v;
    assert_eq!(sv.len(), n, "σ on V");
    let load3 = |c: [&[F64]; 3], i: usize| {
        Ex8::from_limbs([Kx8::load(&c[0][i..]), Kx8::load(&c[1][i..]), Kx8::load(&c[2][i..])])
    };
    let lane_sum = |x: Ex8| x.to_array().into_iter().fold(F192::ZERO, |a, b| a + b);
    let k_sum = |x: Kx8| x.to_row().0.into_iter().fold(F64::ZERO, |a, b| a + b);
    // The points of a chunk's vectors: `offset + ω_start + ω_(8 j + l)`.
    let x_low: Vec<Kx8> = (0..run / 8)
        .map(|j| Kx8::new(std::array::from_fn(|l| point(8 * j + l))))
        .collect();
    let (alpha8, alpha2) = (Ex8::splat(alpha), Ex8::splat(alpha * alpha));
    // r_1 on V.
    let mut cv: Vec<Vec<F64>> = (0..3).map(|_| ntt::zeros(n)).collect();
    {
        let r1: [&[F64]; 3] = [&l0[n..2 * n], &l1[n..2 * n], &l2[n..2 * n]];
        let mut dsts: Vec<&mut [F64]> = cv.iter_mut().map(|b| &mut b[..]).collect();
        ntt::values_from_cols(&r1, &mut dsts, F64::ZERO);
    }
    lap("r_1 on V");
    // The sums over `V` without 0: `S_g`, `S_e`, `κ`, `Σ σ(v) / v` (`1 / D` on `V` is `h_on_v`'s).
    let (s_g, s_e, kappa, s_sigma) = {
        let cv: [&[F64]; 3] = [&cv[0], &cv[1], &cv[2]];
        parallel::map_reduce(
            n / run,
            || (F192::ZERO, F192::ZERO, F64::ZERO, F64::ZERO),
            |chunk| {
                let start = chunk * run;
                let x_start = Kx8::splat(point(start));
                // `v = 0` (the first point) takes no share: its inverse is replaced by zero.
                let mask = Kx8::new(std::array::from_fn(|l| {
                    if start == 0 && l == 0 { F64::ZERO } else { F64::ONE }
                }));
                let fix = Kx8::new(std::array::from_fn(|l| {
                    if start == 0 && l == 0 { F64::ONE } else { F64::ZERO }
                }));
                let (mut g, mut e) = (Ex8::splat(F192::ZERO), Ex8::splat(F192::ZERO));
                let (mut k, mut s) = (Kx8::splat(F64::ZERO), Kx8::splat(F64::ZERO));
                for block in 0..(run / 8).div_ceil(BLOCK) {
                    let vectors = block * BLOCK..((block + 1) * BLOCK).min(run / 8);
                    let mut inv: Vec<Kx8> = vectors
                        .clone()
                        .map(|j| x_start + x_low[j] + if j == 0 { fix } else { Kx8::splat(F64::ZERO) })
                        .collect();
                    ntt::invert_lanes_scaled(&mut inv, Kx8::splat(F64::ONE));
                    for (j, &inv) in vectors.zip(&inv) {
                        let i = start + 8 * j;
                        let inv = if j == 0 { inv * mask } else { inv };
                        let di = load3(dinv, i);
                        let r1 = load3(cv, i);
                        g = g + (r1 * di).mul_k(if j == 0 { mask } else { Kx8::splat(F64::ONE) });
                        e = e + di.mul_k(inv);
                        k = k + inv;
                        s = s + Kx8::load(&sv[i..]) * inv;
                    }
                }
                (lane_sum(g), lane_sum(e), k_sum(k), k_sum(s))
            },
            |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2, a.3 + b.3),
        )
    };
    let d0 = (alpha + F192::from(F64::ZERO)) * (alpha + F192::from(sv[0]));
    let r1_0 = F192::new(l0[n].0, l1[n].0, l2[n].0);
    let sigma_prime = s_sigma + kappa * sv[0];
    let d_prime = alpha + F192::from(sv[0]) + alpha.mul_base(sigma_prime);
    let den = d_prime * d0.inv() + d0 * s_e + F192::from(kappa);
    assert!(den != F192::ZERO, "the cubic slots: a degenerate α");
    let c = (r1_0 + d0 * s_g) * den.inv();
    let c8 = Ex8::splat(c);
    lap("the sums over V, c");
    // C = (x r_1 + c) / D on V, then its coefficients.
    {
        let [a, b, cc] = &mut cv[..] else { unreachable!() };
        chunks_mut3(&mut a[..], &mut b[..], &mut cc[..], run, |chunk, a, b, cc| {
            let start = chunk * run;
            let x_start = Kx8::splat(point(start));
            for j in 0..a.len() / 8 {
                let r1 = Ex8::from_limbs([Kx8::load(&a[8 * j..]), Kx8::load(&b[8 * j..]), Kx8::load(&cc[8 * j..])]);
                let v = (r1.mul_k(x_start + x_low[j]) + c8) * load3(dinv, start + 8 * j);
                let [v0, v1, v2] = v.limbs();
                v0.store_to(&mut a[8 * j..8 * j + 8]);
                v1.store_to(&mut b[8 * j..8 * j + 8]);
                v2.store_to(&mut cc[8 * j..8 * j + 8]);
            }
        });
    }
    {
        let mut cols: Vec<&mut [F64]> = cv.iter_mut().map(|b| &mut b[..]).collect();
        ntt::coefficients_cols(&mut cols, F64::ZERO);
    }
    lap("C: values, coefficients");
    // On the coset `β_m + V`: r_1, C, σ; then B' = (x r_1 + c + D C) / (x Z) there, and its coefficients.
    let o = beta()[m];
    let z_inv = chain(o, m + 1)[m].inv();
    // `σ` there: the setup's with `Memory::Fast` (after its three cosets of the quotient), else made from its words.
    let sigma_kept = setup.sigma_on_d.len() == 4 * n;
    let sigma_novel = if sigma_kept {
        Vec::new()
    } else {
        ntt::subset_sums_of_cols(&[&setup.words()[..n]])
    };
    let mut on: Vec<Vec<F64>> = (0..if sigma_kept { 6 } else { 7 }).map(|_| ntt::zeros(n)).collect();
    {
        let mut srcs: Vec<&[F64]> = vec![&l0[n..2 * n], &l1[n..2 * n], &l2[n..2 * n]];
        srcs.extend(cv.iter().map(|c| &c[..]));
        srcs.extend(sigma_novel.iter().map(|c| &c[..]));
        let mut dsts: Vec<&mut [F64]> = on.iter_mut().map(|b| &mut b[..]).collect();
        ntt::values_from_cols(&srcs, &mut dsts, o);
    }
    drop(sigma_novel);
    lap("r_1, C, σ on the coset");
    {
        let (r1o, rest) = on.split_at_mut(3);
        let (co, so) = rest.split_at(3);
        let co: [&[F64]; 3] = [&co[0], &co[1], &co[2]];
        let so: &[F64] = if sigma_kept { &setup.sigma_on_d[3 * n..] } else { &so[0] };
        let [a, b, cc] = r1o else { unreachable!() };
        chunks_mut3(&mut a[..], &mut b[..], &mut cc[..], run, |chunk, a, b, cc| {
            let start = chunk * run;
            let x_start = Kx8::splat(o + point(start));
            for block in 0..(a.len() / 8).div_ceil(BLOCK) {
                let vectors = block * BLOCK..((block + 1) * BLOCK).min(a.len() / 8);
                let xs: Vec<Kx8> = vectors.clone().map(|j| x_start + x_low[j]).collect();
                let mut inv = xs.clone();
                ntt::invert_lanes_scaled(&mut inv, Kx8::splat(z_inv));
                for ((j, &x), &inv) in vectors.zip(&xs).zip(&inv) {
                    let i = start + 8 * j;
                    let r1 = Ex8::from_limbs([Kx8::load(&a[8 * j..]), Kx8::load(&b[8 * j..]), Kx8::load(&cc[8 * j..])]);
                    let sigma = Kx8::load(&so[i..]);
                    let d = alpha2 + alpha8.mul_k(x + sigma) + Ex8::from_k(x * sigma);
                    let v = (r1.mul_k(x) + c8 + d * load3(co, i)).mul_k(inv);
                    let [v0, v1, v2] = v.limbs();
                    v0.store_to(&mut a[8 * j..8 * j + 8]);
                    v1.store_to(&mut b[8 * j..8 * j + 8]);
                    v2.store_to(&mut cc[8 * j..8 * j + 8]);
                }
            }
        });
    }
    {
        let mut cols: Vec<&mut [F64]> = on[..3].iter_mut().map(|b| &mut b[..]).collect();
        ntt::coefficients_cols(&mut cols, o);
    }
    lap("B': values, coefficients");
    // A = r_0 + c L, C, B = r_2 + B'. `L = Z / x` is `Σ_(i < N) X_i` in the novel basis: `x Σ X_i = X_N = Z`
    // (`quotient::poly::mul_x`: coefficient `j ≥ 1` is `f[j − 1] + f[j + low(j) − 1] = 0`, the top one 1; the reference
    // divides `X_N` by `x`). So every coefficient of `A` takes `c`.
    let (a0, rest0) = l0.split_at_mut(n);
    let (a1, rest1) = l1.split_at_mut(n);
    let (a2, rest2) = l2.split_at_mut(n);
    let (cc0, rest0) = rest0.split_at_mut(n);
    let (cc1, rest1) = rest1.split_at_mut(n);
    let (cc2, rest2) = rest2.split_at_mut(n);
    let (b0, b1, b2) = (&mut rest0[..n], &mut rest1[..n], &mut rest2[..n]);
    let (cv, on) = (&cv, &on);
    chunks_mut3(a0, a1, a2, run, |_, x0, x1, x2| {
        for j in 0..x0.len() {
            (x0[j], x1[j], x2[j]) = (x0[j] + F64(c.c0), x1[j] + F64(c.c1), x2[j] + F64(c.c2));
        }
    });
    chunks_mut3(cc0, cc1, cc2, run, |chunk, x0, x1, x2| {
        let at = chunk * run;
        x0.copy_from_slice(&cv[0][at..at + x0.len()]);
        x1.copy_from_slice(&cv[1][at..at + x1.len()]);
        x2.copy_from_slice(&cv[2][at..at + x2.len()]);
    });
    chunks_mut3(b0, b1, b2, run, |chunk, x0, x1, x2| {
        for j in 0..x0.len() {
            let i = chunk * run + j;
            (x0[j], x1[j], x2[j]) = (x0[j] + on[0][i], x1[j] + on[1][i], x2[j] + on[2][i]);
        }
    });
    lap("L, the slots written");
}

/// With cubic formulas (`Circuit::cubic`, `notes/x6h-arith.md`): `q`, of degree below `3N`, as `Q`'s three slots.
///
/// `l` holds `q`'s digits in radix `Z = W_m`, limb by limb (`3N` each): `q = r_0 + Z r_1 + Z² r_2`
/// (`quotient_on_extension`). The slots' weights at `t` are a product
/// (`verifier::quotient_claim`): `H`, `A`, `C`, `B` with `D H + x Z A + Z² D C + x Z³ B = x R`, so
///
/// `q = A + Z² B + (Z D / x) C`, each below `N`.
///
/// With `L = Z / x` and a constant `c`: `A = r_0 + c L`, `B = r_2 + B'`, and `x Z B' + D C = x r_1 + c`: on `V`,
/// `C = (x r_1 + c) / D` (`C = C_0 + c C_1`, interpolated), and `B' = (x r_1 + c + D C) / (x Z)` is a polynomial iff
/// `M = (x r_1 + c + D C) / Z` vanishes at 0, iff `Σ M / x` over a coset of `V` is zero, which is linear in `c`. On
/// return `l` holds `A`, `C`, `B` in its first `3N` words. The first version (23 transforms of `N` words), which
/// [`cubic_slots`] is checked against (`PI2_SLOTS_CHECK`).
fn cubic_slots_reference(circuit: &Circuit, setup: &Setup, alpha: F192, [l0, l1, l2]: [&mut [F64]; 3]) {
    let (m, n) = (circuit.log_n, circuit.n());
    let profile = std::env::var_os("PI2_PROFILE").is_some();
    let mut clock = Instant::now();
    let mut lap = |name: &str| {
        if profile {
            eprintln!("    slots: {:7.3} s  {name}", clock.elapsed().as_secs_f64());
        }
        clock = Instant::now();
    };
    let run = n.min(1 << 12);
    let e3 = |c: &[Vec<F64>], i: usize| F192::new(c[0][i].0, c[1][i].0, c[2][i].0);
    let zeros3 = || -> Vec<Vec<F64>> { (0..3).map(|_| ntt::zeros(n)).collect() };
    let sv: &[F64] = &setup.sigma_on_v;
    assert_eq!(sv.len(), n, "σ on V");
    let d_at = |x: F64, sigma: F64| (alpha + F192::from(x)) * (alpha + F192::from(sigma));
    // On V: C_1 = 1 / D, C_0 = x r_1 / D, then their coefficients.
    let (mut c0, mut c1) = (zeros3(), zeros3());
    {
        let mut r1v = zeros3();
        {
            let r1: [&[F64]; 3] = [&l0[n..2 * n], &l1[n..2 * n], &l2[n..2 * n]];
            let mut dsts: Vec<&mut [F64]> = r1v.iter_mut().map(|b| &mut b[..]).collect();
            ntt::values_from_cols(&r1, &mut dsts, F64::ZERO);
        }
        {
            let [a, b, c] = &mut c1[..] else { unreachable!() };
            chunks_mut3(&mut a[..], &mut b[..], &mut c[..], run, |chunk, a, b, c| {
                let start = chunk * run;
                let d: Vec<F192> = (0..a.len()).map(|j| d_at(point(start + j), sv[start + j])).collect();
                for (j, x) in batch_inverse(&d, F192::ONE, |x| x.inv()).iter().enumerate() {
                    (a[j], b[j], c[j]) = (F64(x.c0), F64(x.c1), F64(x.c2));
                }
            });
        }
        {
            let [a, b, c] = &mut c0[..] else { unreachable!() };
            let (c1, r1v) = (&c1, &r1v);
            chunks_mut3(&mut a[..], &mut b[..], &mut c[..], run, |chunk, a, b, c| {
                for j in 0..a.len() {
                    let i = chunk * run + j;
                    let x = e3(r1v, i).mul_base(point(i)) * e3(c1, i);
                    (a[j], b[j], c[j]) = (F64(x.c0), F64(x.c1), F64(x.c2));
                }
            });
        }
        lap("r_1 on V, C_0, C_1 on V");
        let mut cols: Vec<&mut [F64]> = c0.iter_mut().chain(c1.iter_mut()).map(|b| &mut b[..]).collect();
        ntt::coefficients_cols(&mut cols, F64::ZERO);
    }
    lap("C_0, C_1: coefficients");
    // On the coset `β_m + V`: r_1, C_0, C_1, σ.
    let o = beta()[m];
    let z = chain(o, m + 1)[m];
    let sigma_novel = ntt::subset_sums_of_cols(&[&setup.words()[..n]]);
    let mut on: Vec<Vec<F64>> = (0..10).map(|_| ntt::zeros(n)).collect();
    {
        let mut srcs: Vec<&[F64]> = vec![&l0[n..2 * n], &l1[n..2 * n], &l2[n..2 * n]];
        srcs.extend(c0.iter().chain(c1.iter()).map(|c| &c[..]));
        srcs.push(&sigma_novel[0]);
        let mut dsts: Vec<&mut [F64]> = on.iter_mut().map(|b| &mut b[..]).collect();
        ntt::values_from_cols(&srcs, &mut dsts, o);
    }
    drop(sigma_novel);
    lap("r_1, C_0, C_1, σ on the coset");
    let (r1o, rest) = on.split_at(3);
    let (c0o, rest) = rest.split_at(3);
    let (c1o, so) = rest.split_at(3);
    let so = &so[0];
    // t_0 = (x r_1 + D C_0) / x, t_1 = (1 + D C_1) / x on the coset: `B' = (t_0 + c t_1) / Z`, `Σ (t_0 + c t_1) = 0`.
    let (mut t0, mut t1) = (zeros3(), zeros3());
    let x_inverses = |start: usize, len: usize| -> (Vec<F64>, Vec<F64>) {
        let x: Vec<F64> = (0..len).map(|j| o + point(start + j)).collect();
        let inv = batch_inverse(&x, F64::ONE, |x| x.inv());
        (x, inv)
    };
    {
        let [a, b, c] = &mut t0[..] else { unreachable!() };
        chunks_mut3(&mut a[..], &mut b[..], &mut c[..], run, |chunk, a, b, c| {
            let start = chunk * run;
            let (x, inv) = x_inverses(start, a.len());
            for j in 0..a.len() {
                let i = start + j;
                let v = (e3(r1o, i).mul_base(x[j]) + d_at(x[j], so[i]) * e3(c0o, i)).mul_base(inv[j]);
                (a[j], b[j], c[j]) = (F64(v.c0), F64(v.c1), F64(v.c2));
            }
        });
    }
    {
        let [a, b, c] = &mut t1[..] else { unreachable!() };
        chunks_mut3(&mut a[..], &mut b[..], &mut c[..], run, |chunk, a, b, c| {
            let start = chunk * run;
            let (x, inv) = x_inverses(start, a.len());
            for j in 0..a.len() {
                let i = start + j;
                let v = (F192::ONE + d_at(x[j], so[i]) * e3(c1o, i)).mul_base(inv[j]);
                (a[j], b[j], c[j]) = (F64(v.c0), F64(v.c1), F64(v.c2));
            }
        });
    }
    let sum = |cols: &[Vec<F64>]| -> F192 {
        parallel::map_reduce(
            n / run,
            || F192::ZERO,
            |chunk| (chunk * run..(chunk + 1) * run).fold(F192::ZERO, |acc, i| acc + e3(cols, i)),
            |a, b| a + b,
        )
    };
    lap("t_0, t_1");
    let (s0, s1) = (sum(&t0), sum(&t1));
    assert!(s1 != F192::ZERO, "the cubic slots: a degenerate α");
    let c = s0 * s1.inv();
    drop(on);
    // B' on the coset, then its coefficients; L = Z / x, likewise.
    let z_inv = z.inv();
    {
        let [a, b, cc] = &mut t0[..] else { unreachable!() };
        let t1 = &t1;
        chunks_mut3(&mut a[..], &mut b[..], &mut cc[..], run, |chunk, a, b, cc| {
            for j in 0..a.len() {
                let i = chunk * run + j;
                let v = (F192::new(a[j].0, b[j].0, cc[j].0) + c * e3(t1, i)).mul_base(z_inv);
                (a[j], b[j], cc[j]) = (F64(v.c0), F64(v.c1), F64(v.c2));
            }
        });
    }
    drop(t1);
    let mut l_over_x = ntt::zeros(n);
    parallel::chunks_mut(&mut l_over_x, run, |chunk, out| {
        let (_, inv) = x_inverses(chunk * run, out.len());
        for (v, &i) in out.iter_mut().zip(&inv) {
            *v = z * i;
        }
    });
    {
        let mut cols: Vec<&mut [F64]> = t0.iter_mut().map(|b| &mut b[..]).collect();
        cols.push(&mut l_over_x[..]);
        ntt::coefficients_cols(&mut cols, o);
    }
    lap("B', L: values, coefficients");
    // A = r_0 + c L, C = C_0 + c C_1, B = r_2 + B'.
    let (a0, rest0) = l0.split_at_mut(n);
    let (a1, rest1) = l1.split_at_mut(n);
    let (a2, rest2) = l2.split_at_mut(n);
    let (cc0, rest0) = rest0.split_at_mut(n);
    let (cc1, rest1) = rest1.split_at_mut(n);
    let (cc2, rest2) = rest2.split_at_mut(n);
    let (b0, b1, b2) = (&mut rest0[..n], &mut rest1[..n], &mut rest2[..n]);
    let (lx, c0, c1, t0) = (&l_over_x, &c0, &c1, &t0);
    chunks_mut3(a0, a1, a2, run, |chunk, x0, x1, x2| {
        for j in 0..x0.len() {
            let v = c.mul_base(lx[chunk * run + j]);
            (x0[j], x1[j], x2[j]) = (x0[j] + F64(v.c0), x1[j] + F64(v.c1), x2[j] + F64(v.c2));
        }
    });
    chunks_mut3(cc0, cc1, cc2, run, |chunk, x0, x1, x2| {
        for j in 0..x0.len() {
            let i = chunk * run + j;
            let v = e3(c0, i) + c * e3(c1, i);
            (x0[j], x1[j], x2[j]) = (F64(v.c0), F64(v.c1), F64(v.c2));
        }
    });
    chunks_mut3(b0, b1, b2, run, |chunk, x0, x1, x2| {
        for j in 0..x0.len() {
            let i = chunk * run + j;
            (x0[j], x1[j], x2[j]) = (x0[j] + t0[0][i], x1[j] + t0[1][i], x2[j] + t0[2][i]);
        }
    });
}

/// `h = w / (α + x) + (P_v + κ) / (α + σ)` on `V_m`, limb by limb (`out`), `P_v` every position's push (a pair's
/// formula of its row: in `K` for an expression slot, a port's fingerprint in `E` at a hole; the position's own value at
/// a forward), in chunks of `run` positions. Eight rows at a time, the positions of one role in them are one vector, of
/// one formula when one pair (or none) covers the eight rows (found by a search in the role's pairs, sorted row
/// intervals), else lane by lane. `h = (w (α + σ) + (P_v + κ)(α + x)) / ((α + x)(α + σ))`: with `P_v + κ = p` in `K`,
/// the numerator is `α (w + p) + (w σ + p x)` and the denominator `α² + α (x + σ) + x σ`; a chunk's denominators are
/// one batched inversion (eight chains).
fn h_on_v(
    circuit: &Circuit,
    sigma_on_v: &[F64],
    kappa: Option<&[F64]>,
    w: &[F64],
    alpha: F192,
    gammas: &[F192],
    run: usize,
    [o0, o1, o2]: [&mut [F64]; 3],
    dinv: Option<&mut [F64]>,
) {
    let (r, n, width) = (circuit.log_row, circuit.n(), circuit.width());
    let tile = 8 * width;
    assert!(
        run.is_multiple_of(tile) && n.is_multiple_of(run),
        "chunks of whole eight-row tiles"
    );
    let compiled: Vec<Compiled> = circuit.formulas.iter().map(|f| Compiled::new(f, 0, gammas)).collect();
    let mut by_role: Vec<Vec<(usize, usize, usize)>> = vec![vec![]; width];
    for (p, pair) in circuit.pairs.iter().enumerate() {
        by_role[pair.role].push((pair.first_row, pair.first_row + (1 << pair.log_rows), p));
    }
    by_role.iter_mut().for_each(|l| l.sort_unstable());
    // The pair of `role` covering `row` (`Ok`), and whether it (or none) covers the rows to `row + 8`.
    let column = |row: usize, role: usize| -> (Option<usize>, bool) {
        let list = &by_role[role];
        let k = list.partition_point(|e| e.0 <= row);
        if k > 0 && row < list[k - 1].1 {
            (Some(list[k - 1].2), list[k - 1].1 >= row + 8)
        } else {
            (None, list.get(k).is_none_or(|e| e.0 >= row + 8))
        }
    };
    // A position's push without `κ`: the formula of its pair, or its own value at a forward.
    let push = |i: usize, cells: &dyn Fn(usize) -> F64| -> F192 {
        match column(i >> r, i & (width - 1)).0 {
            None => F192::from(w[i]),
            Some(p) => {
                let formula = &circuit.formulas[circuit.pairs[p].formula];
                if formula.is_base() {
                    F192::from(formula.eval_k(cells))
                } else {
                    formula.eval(&|c| F192::from(cells(c)), gammas)
                }
            }
        }
    };
    let alpha8 = Ex8::splat(alpha);
    let alpha2 = Ex8::splat(alpha * alpha);
    let one8 = Ex8::splat(F192::ONE);
    let lane_x = Kx8::new(std::array::from_fn(|l| point(l << r)));
    let cell_x: Vec<F64> = (0..width).map(point).collect();
    // A chunk's `h`, and `1 / D` on `V` limb by limb if asked for (`cubic_slots` reads it).
    let body = |chunk: usize, o0: &mut [F64], o1: &mut [F64], o2: &mut [F64], mut inverses: Option<[&mut [F64]; 3]>| {
        let start = chunk * run;
        let mut den: Vec<Ex8> = Vec::with_capacity(run / 8);
        let mut num: Vec<Ex8> = Vec::with_capacity(run / 8);
        let mut cells = vec![Kx8::splat(F64::ZERO); width];
        for t in 0..run / tile {
            let row0 = (start + t * tile) >> r;
            let at = |l: usize, c: usize| ((row0 + l) << r) + c;
            for (c, cell) in cells.iter_mut().enumerate() {
                *cell = Kx8::new(std::array::from_fn(|l| w[at(l, c)]));
            }
            // `ω_i` is linear in `i`'s bits: `ω_(row0 2^r) + ω_(l 2^r) + ω_c` (`row0` a multiple of 8, `c < 2^r`).
            let x_tile = point(row0 << r);
            for c in 0..width {
                let x = lane_x + Kx8::splat(x_tile + cell_x[c]);
                let sigma = Kx8::new(std::array::from_fn(|l| sigma_on_v[at(l, c)]));
                let kappa = kappa.map_or(Kx8::splat(F64::ZERO), |k| {
                    Kx8::new(std::array::from_fn(|l| k[at(l, c)]))
                });
                let own = cells[c];
                den.push(alpha2 + alpha8.mul_k(x + sigma) + Ex8::from_k(x * sigma));
                let (pair, whole) = column(row0, c);
                let k_push = |p: Kx8| {
                    let p = p + kappa;
                    alpha8.mul_k(own + p) + Ex8::from_k(own * sigma + p * x)
                };
                num.push(if whole {
                    match pair.map(|p| &compiled[circuit.pairs[p].formula]) {
                        None => k_push(own),
                        Some(f @ Compiled::K { .. }) => k_push(f.eval(&cells, gammas).limbs()[0]),
                        Some(f) => {
                            let p = f.eval(&cells, gammas) + Ex8::from_k(kappa);
                            alpha8.mul_k(own) + Ex8::from_k(own * sigma) + p * (alpha8 + Ex8::from_k(x))
                        }
                    }
                } else {
                    let (x, sigma, kappa) = (lanes(x), lanes(sigma), lanes(kappa));
                    ex8(std::array::from_fn(|l| {
                        let i = at(l, c);
                        let base = i & !(width - 1);
                        let p = push(i, &|c| w[base + c]) + F192::from(kappa[l]);
                        let wi = F192::from(w[i]);
                        wi * (alpha + F192::from(sigma[l])) + p * (alpha + F192::from(x[l]))
                    }))
                });
            }
        }
        // The batched inversion, eight chains in the lanes.
        let mut prefix = Vec::with_capacity(den.len());
        let mut acc = one8;
        for &d in &den {
            prefix.push(acc);
            acc = acc * d;
        }
        let mut inv = ex8(acc.to_array().map(|x| x.inv()));
        for (d, &pre) in den.iter_mut().zip(&prefix).rev() {
            let next = inv * *d;
            *d = inv * pre;
            inv = next;
        }
        for (k, (&d, &u)) in den.iter().zip(&num).enumerate() {
            let (t, c) = (k / width, k % width);
            let h = (u * d).to_array();
            for (l, x) in h.iter().enumerate() {
                let j = t * tile + (l << r) + c;
                (o0[j], o1[j], o2[j]) = (F64(x.c0), F64(x.c1), F64(x.c2));
            }
            if let Some([d0, d1, d2]) = &mut inverses {
                for (l, x) in d.to_array().iter().enumerate() {
                    let j = t * tile + (l << r) + c;
                    (d0[j], d1[j], d2[j]) = (F64(x.c0), F64(x.c1), F64(x.c2));
                }
            }
        }
    };
    match dinv {
        None => chunks_mut3(o0, o1, o2, run, |chunk, a, b, c| body(chunk, a, b, c, None)),
        Some(d) => {
            assert_eq!(d.len(), 3 * n);
            let (d0, rest) = d.split_at_mut(n);
            let (d1, d2) = rest.split_at_mut(n);
            parallel::map_reduce_chunks_mut(
                [o0, o1, o2, d0, d1, d2],
                [run; 6],
                || (),
                || (),
                |(), (), chunk, [a, b, c, x, y, z]| body(chunk, a, b, c, Some([x, y, z])),
                |(), ()| (),
            );
        }
    }
}

/// `f`'s values on `offset + V_{m+1}` from its novel coefficients (`2^m` of them: degree below `2^m`): one transform
/// of `2^m` points on each coset `offset + ω_{c 2^m} + V_m`, `c < 2`; the values of the transform of the coefficients
/// zero-padded to `2^(m+1)`, whose top layer copies them to the two halves.
fn on_extension(novel: &[F64], m: usize, offset: F64) -> Vec<F64> {
    let n = novel.len();
    assert_eq!(n, 1 << m);
    // The coefficients twice, in parallel runs.
    let mut out: Vec<F64> = if n >= COPY_RUN {
        parallel::map_collect(2 * n / COPY_RUN, |k| -> [F64; COPY_RUN] {
            let at = (k * COPY_RUN) & (n - 1);
            novel[at..at + COPY_RUN].try_into().expect("a run")
        })
        .into_flattened()
    } else {
        (0..2 * n).map(|i| novel[i & (n - 1)]).collect()
    };
    for (c, quarter) in out.chunks_mut(n).enumerate() {
        ntt::values(quarter, offset + point(c << m));
    }
    out
}

/// [`on_extension`] into `out` (`2^(m+1)` words).
fn on_extension_into(novel: &[F64], m: usize, offset: F64, out: &mut [F64]) {
    let n = novel.len();
    assert!(n == 1 << m && out.len() == 2 * n);
    for (c, half) in out.chunks_mut(n).enumerate() {
        ntt::values_from(novel, half, offset + point(c << m));
    }
}

/// Prove that `w` satisfies `circuit` with the public data `values`, under the proof frame's resolved claim `claim`
/// (`verifier::resolved_claim`: the seed hashes it; its message, π1's public input, is the statement): the stream, the
/// committed tables and the claims. Panics if `w` does not (the public side's sum differs).
pub fn prove(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &[u8; 32],
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
) -> Proved {
    prove_with(circuit, spec, setup, iv, claim, values, w, true)
}

/// [`prove`], with `check` false for any `w`: the proof is then made as for a witness (for the tests that show a
/// claim is false).
#[allow(clippy::too_many_arguments)]
pub fn prove_with(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &[u8; 32],
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
    check: bool,
) -> Proved {
    prove_inner(circuit, spec, setup, iv, claim, values, w.into(), check, Cheat::None)
}

/// [`prove`], the witness taken: freed once read (after `h`, before the quotient), 134 MB less at the proof's peak at
/// `2^24` positions.
pub fn prove_owned(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &[u8; 32],
    claim: &[u8],
    values: &[PublicValue],
    w: Vec<F64>,
) -> Proved {
    prove_inner(circuit, spec, setup, iv, claim, values, w.into(), true, Cheat::None)
}

/// The tests' cheats: public with the `test-support` feature alone, so that the production API has no cheating
/// prover.
mod cheat {
    use primitives::field::{F64, F192};

    /// What a test's prover does to `Q` besides the honest steps (`prove_cheating`; `docs/recursion.md`).
    /// For a `w` whose copy sum `Σ_V h` is not the public side's `c(α)` (a dishonest port, a broken copy), `δ = Σ_V h −
    /// c(α)` is what `H = x (h + c(α) L_0)` would need beyond its slot: `x h + c(α) Z_V` has a coefficient `N` of `δ`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[cfg_attr(not(feature = "test-support"), allow(dead_code))]
    pub enum Cheat {
        /// The honest steps: `H = x h` without its coefficient `N` (`x (h + Σ_V h · L_0)`: `h` moved at `0` by `Σ_V h`).
        None,
        /// As `None`, and `G` the constant `δ` (`(Z_V / x)(0) = 1`): what keeps the identity a polynomial one when `G`
        /// weighs `Z_V` against `H` (a layout with `q`'s two digits in one kind: the negative control), not `x² Z_V³ /
        /// c_h`.
        AbsorbInG,
        /// As `None`, and the limb-code-3 slot `slot` (12 … 15, an alias of super-slot `slot − 12` weighed by `Y³`) the
        /// constant `δ`'s low limb.
        AbsorbInK(usize),
        /// `δ` kept in `q`'s second digit's constant coefficient (`q + δ Z_V`).
        OverflowInQ,
        /// An honest `Q` with this constant in every limb of `G`.
        FillG(F192),
        /// An honest `Q` with this constant in the limb-code-3 slot `slot` (12 … 15).
        FillK(usize, F64),
        /// `H`'s constant coefficient moved by this (`H(0) ≠ 0`).
        ConstH(F192),
        /// An honest `Q`, `σ(t)` sent off by this.
        ShiftSigma(F192),
        /// The sumcheck fold: `Θ` sent off by this (the first round's `c_1`), the later rounds' polynomials the honest
        /// ones (so their sums carry the error), and `ĝ(r_1) / eq(0, r_1)` the value that makes the last round check:
        /// the generic way to prove a false `Θ`.
        ShiftTheta(F192),
    }
}

#[cfg(not(feature = "test-support"))]
use cheat::Cheat;
#[cfg(feature = "test-support")]
pub use cheat::Cheat;

/// [`prove_with`], with `Q` changed as `cheat` says (the `test-support` feature: the tests' cheating prover).
#[cfg(feature = "test-support")]
#[allow(clippy::too_many_arguments)]
pub fn prove_cheating(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &[u8; 32],
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
    check: bool,
    cheat: Cheat,
) -> Proved {
    prove_inner(circuit, spec, setup, iv, claim, values, w.into(), check, cheat)
}

#[allow(clippy::too_many_arguments)]
fn prove_inner(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &[u8; 32],
    claim: &[u8],
    values: &[PublicValue],
    w: std::borrow::Cow<'_, [F64]>,
    check: bool,
    cheat: Cheat,
) -> Proved {
    let (m, r, n) = (circuit.log_n, circuit.log_row, circuit.n());
    assert_eq!(w.len(), n);
    assert_eq!(values.len(), circuit.reads.len());
    let mut timings = vec![];
    let mut clock = Instant::now();
    let mut lap = |name: &'static str, timings: &mut Vec<(&'static str, f64)>| {
        timings.push((name, clock.elapsed().as_secs_f64()));
        clock = Instant::now();
    };
    let [wv, qv, _] = stack_vars(m);
    let public_input = &super::verifier::public_input_of(claim).expect("π2's resolved claim");
    let mut writer = KeccakWriter::new(super::verifier::seed(spec, iv, claim));
    for (read, value) in circuit.reads.iter().zip(values) {
        match (*read, *value) {
            (Read::Integer(bytes), PublicValue::Integer(x)) => writer.send_integer(x, bytes as usize),
            (Read::Root, PublicValue::Root(bytes)) => writer.send_root(&bytes),
            (Read::Scalar, PublicValue::Scalar(x)) => writer.send(E::from(x)),
            (Read::Narrow, PublicValue::Scalar(x)) => writer.send_narrow(E::from(x)),
            (Read::Hash, PublicValue::Hash(bytes)) => {
                for word in bytes.chunks(8) {
                    writer.send_integer(u64::from_be_bytes(word.try_into().expect("8 bytes")), 8);
                }
            }
            other => panic!("a public value of another kind than its read: {other:?}"),
        }
    }
    let public = public_scalars(public_input, values);

    // With `Setup::map_files`, `W`, `h` and `Q` in files there (the honest prover's alone).
    let files = setup.files.as_deref().filter(|_| cheat == Cheat::None);

    // W: the B coefficients of w.
    let w_novel = ntt::coefficients_cols_of(&[&w], F64::ZERO).pop().expect("one column");
    // Its tree alone kept, not its codeword (twice the stack, 268 MB at `2^24` positions, which would stay live until
    // the openings): its opening encodes the rows its first queries open again. The stack is `w_b` itself, its leading
    // lanes.
    let witness_committed = match files {
        None => Stack::Heap(pcs_claim::lean_pcs::commit_leading(b_coefficients(&w_novel), wv, false)),
        Some(_) => {
            let mut w_b = setup.shared_words(n);
            ntt::subset_sums_many(&mut [(&w_novel[..], &mut w_b[..])]);
            let options = pcs_claim::lean_pcs::Options::keeping(false);
            let oracle = pcs_claim::lean_pcs::commit_leading_lent(&w_b, wv, &options);
            Stack::Lent(oracle, Words::Shared(w_b))
        }
    };
    let w_b = witness_committed.words();
    writer.send_root(&witness_committed.root());
    writer.send(E::from(witness_committed.ood()));
    let [alpha, gamma] = [(); 2].map(|_| F192::from(writer.sample()));
    lap("W: transform, commit", &mut timings);

    // h on V_m, limb by limb ([`h_on_v`]).
    let gammas = super::circuit::gamma_powers(gamma, circuit.max_gamma());
    // Q's stack, built in place: sixteen slots of `N` words (`verifier::QUOTIENT_SLOTS`): `H`, `q`'s two digits, the
    // zero slot `G`, for each limb, then limb code 3. `G`'s limb 2 and limb code 3 (slots 11 … 15) are zero: the stack's
    // tail, which is not held (the commitment of its leading `11 N` words, [`QUOTIENT_WORDS`], is the whole stack's, and
    // its leaves hash their 20 zero lanes, a whole SHAKE block, from one precomputed state). Every word held is written
    // below (`h_on_v` writes `h` into `G`'s slots, which are zeroed once `H = x h'` is made from them, `h`'s limb 2 in a
    // buffer of its own; then `quotient_on_extension`), whatever it held. A test's cheat writing the tail holds the
    // whole stack.
    let held = if spec.cubic
        || matches!(
            cheat,
            Cheat::AbsorbInK(_) | Cheat::FillK(..) | Cheat::AbsorbInG | Cheat::FillG(_)
        ) {
        QUOTIENT_SLOTS
    } else {
        QUOTIENT_WORDS
    };
    // With files, `h`'s three limbs in a file of their own, and `Q`'s held words in another, whose `G` slots are never
    // written (holes of the file, told zero to the commitment).
    let (mut stack, mut h2_buffer, mut files_q): (Vec<F64>, Vec<F64>, Option<[SharedWords; 2]>) = match files {
        Some(_) => (
            Vec::new(),
            Vec::new(),
            Some([setup.shared_words(QUOTIENT_WORDS * n), setup.shared_words(3 * n)]),
        ),
        None => {
            let mut stack: Vec<F64> = setup.stack(held * n);
            pcs_claim::zero_words(&mut stack[QUOTIENT_WORDS * n..]);
            let h2_buffer = if held == QUOTIENT_WORDS {
                ntt::zeros(n)
            } else {
                Vec::new()
            };
            (stack, h2_buffer, None)
        }
    };
    let run = n.min(1 << 12);
    let public_side_value = public_side(spec, &public, alpha, &gammas);
    if check {
        let broken = broken_holes(circuit, &w, &public, &gammas);
        assert!(
            broken.is_empty(),
            "a port does not hold at the holes {broken:?}: the witness does not satisfy the circuit"
        );
    }
    {
        // Slots `4 l` (`H`), `4 l + 1, 4 l + 2` (`q`), `4 l + 3` (`G`, holding `h` meanwhile: limb 2's in its own buffer
        // unless the whole stack is held) for each limb; `12 … 15` (limb code 3) zero.
        let (stack, h_file): (&mut [F64], Option<&mut [F64]>) = match &mut files_q {
            Some([q, h]) => (&mut q[..], Some(&mut h[..])),
            None => (&mut stack[..], None),
        };
        let (limb0, rest) = stack.split_at_mut(4 * n);
        let (hh0, limb0) = limb0.split_at_mut(n);
        let (q0, g0) = limb0.split_at_mut(2 * n);
        let (limb1, rest) = rest.split_at_mut(4 * n);
        let (hh1, limb1) = limb1.split_at_mut(n);
        let (q1, g1) = limb1.split_at_mut(2 * n);
        let (limb2, rest) = rest.split_at_mut(3 * n);
        let (hh2, q2) = limb2.split_at_mut(n);
        let (h0, h1, h2, k_words): (&mut [F64], &mut [F64], &mut [F64], &mut [F64]) = match h_file {
            Some(h) => {
                let (h0, h) = h.split_at_mut(n);
                let (h1, h2) = h.split_at_mut(n);
                (h0, h1, h2, &mut [])
            }
            None if held == QUOTIENT_WORDS => (g0, g1, &mut h2_buffer[..], &mut []),
            None => {
                let (h2, k_words) = rest.split_at_mut(n);
                (g0, g1, h2, k_words)
            }
        };
        debug_assert_eq!((h_slot(1), q_slot(1), EMPTY_SLOTS), (4, 5, [3, 7, 11, 12, 13, 14, 15]));
        // `κ` read only if nonzero (none in D8t's circuits).
        let kappa_zero = setup.kappa_on_d.is_empty() && setup.kappa_novel.is_empty();
        // With files, `h` made and transformed on the heap (`3 N` words, before the quotient's buffers), then written
        // to its file once.
        let mut h_heap = if files.is_some() { ntt::zeros(3 * n) } else { Vec::new() };
        // With cubic formulas, `1 / D` on `V` kept for the slots (`cubic_slots`).
        let mut cubic_dinv: Vec<F64> = if spec.cubic { ntt::zeros(3 * n) } else { Vec::new() };
        {
            let [a, b, c] = if files.is_some() {
                let (a, rest) = h_heap.split_at_mut(n);
                let (b, c) = rest.split_at_mut(n);
                [a, b, c]
            } else {
                [&mut *h0, &mut *h1, &mut *h2]
            };
            h_on_v(
                circuit,
                &setup.sigma_on_v,
                (!kappa_zero).then_some(&circuit.kappa[..]),
                &w,
                alpha,
                &gammas,
                run,
                [&mut *a, &mut *b, &mut *c],
                spec.cubic.then_some(&mut cubic_dinv[..]),
            );
            // Not read again (freed here if taken).
            drop(w);
            // The three columns' transforms in the same dispatches.
            ntt::coefficients_cols(&mut [a, b, c], F64::ZERO);
        }
        if files.is_some() {
            for (k, h) in [&mut *h0, &mut *h1, &mut *h2].into_iter().enumerate() {
                copy_into(h, &h_heap[k * n..(k + 1) * n]);
            }
            drop(h_heap);
        }
        // `Σ_V h` is `h`'s top novel coefficient (`Σ_V X_(N-1) = 1`): `H = x h'` fits its slot, and the claim on `Q`
        // holds, exactly when it is the public side's `c(α)`.
        let top = F192::new(h0[n - 1].0, h1[n - 1].0, h2[n - 1].0);
        assert!(
            !check || top == public_side_value,
            "the copy argument's sum is not the public side's: the witness does not satisfy the circuit"
        );
        let delta = top + public_side_value;
        lap("h on V_m, its coefficients", &mut timings);
        // With cubic formulas: `q` below `3N` on the heap, then its slots `A`, `C` (the `q` slots) and `B` (`G`'s,
        // written once `H` is made from the `h` they hold).
        let mut cubic_b: Vec<F64> = Vec::new();
        if spec.cubic {
            assert!(files.is_none(), "cubic formulas: no file mode");
            let mut q_heap = ntt::zeros(9 * n);
            {
                let (a, rest) = q_heap.split_at_mut(3 * n);
                let (b, c) = rest.split_at_mut(3 * n);
                let (hd, ab) = ([&*h0, &*h1, &*h2], [alpha, gamma]);
                quotient_on_extension(
                    circuit,
                    spec,
                    setup,
                    &w_novel,
                    hd,
                    ab,
                    [&mut *a, &mut *b, &mut *c],
                    false,
                );
                lap("q on three cosets, its digits", &mut timings);
                let dinv = [&cubic_dinv[..n], &cubic_dinv[n..2 * n], &cubic_dinv[2 * n..]];
                cubic_slots(circuit, setup, alpha, [a, b, c], dinv, check);
            }
            cubic_b = ntt::zeros(3 * n);
            for (k, q) in [&mut *q0, &mut *q1, &mut *q2].into_iter().enumerate() {
                copy_into(q, &q_heap[3 * n * k..3 * n * k + 2 * n]);
                copy_into(
                    &mut cubic_b[k * n..(k + 1) * n],
                    &q_heap[3 * n * k + 2 * n..3 * n * k + 3 * n],
                );
            }
            lap("q's slots A, C, B (cubic)", &mut timings);
        } else if files.is_some() && Q_ON_HEAP {
            let mut q_heap = ntt::zeros(6 * n);
            {
                let (a, rest) = q_heap.split_at_mut(2 * n);
                let (b, c) = rest.split_at_mut(2 * n);
                let (hd, ab) = ([&*h0, &*h1, &*h2], [alpha, gamma]);
                quotient_on_extension(circuit, spec, setup, &w_novel, hd, ab, [a, b, c], false);
            }
            for (k, q) in [&mut *q0, &mut *q1, &mut *q2].into_iter().enumerate() {
                copy_into(q, &q_heap[2 * n * k..2 * n * (k + 1)]);
            }
        } else {
            quotient_on_extension(
                circuit,
                spec,
                setup,
                &w_novel,
                [&*h0, &*h1, &*h2],
                [alpha, gamma],
                [&mut *q0, &mut *q1, &mut *q2],
                files.is_some(),
            );
        }
        // `H = x h'` (`quotient::poly::mul_x`: `x h` without its coefficient `N`, which is `x (h + Σ_V h · L_0)`, `h'`
        // for a witness), then `G`'s slots, which held `h`, zeroed.
        for (h, hh) in [(&mut *h0, &mut *hh0), (&mut *h1, &mut *hh1), (&mut *h2, &mut *hh2)] {
            quotient::poly::mul_x(h, hh);
            // Zero, its pages returned to the system until the next proof's `h` (0.4 GB less resident at `2^24`); with
            // files, `h`'s file is dropped below.
            if files.is_none() {
                pcs_claim::zero_words(h);
            }
        }
        if spec.cubic {
            for (k, h) in [&mut *h0, &mut *h1, &mut *h2].into_iter().enumerate() {
                copy_into(h, &cubic_b[k * n..(k + 1) * n]);
            }
            drop(cubic_b);
        }
        match cheat {
            Cheat::None | Cheat::ShiftSigma(_) | Cheat::ShiftTheta(_) => {}
            Cheat::AbsorbInG => (h0[0], h1[0], h2[0]) = (F64(delta.c0), F64(delta.c1), F64(delta.c2)),
            Cheat::AbsorbInK(slot) => k_words[(slot - 12) * n] = F64(delta.c0),
            Cheat::OverflowInQ => {
                for (q, c) in [(&mut *q0, delta.c0), (&mut *q1, delta.c1), (&mut *q2, delta.c2)] {
                    q[n] += F64(c);
                }
            }
            Cheat::FillG(x) => (h0[0], h1[0], h2[0]) = (F64(x.c0), F64(x.c1), F64(x.c2)),
            Cheat::FillK(slot, x) => k_words[(slot - 12) * n] = x,
            Cheat::ConstH(c) => {
                for (hh, x) in [(&mut *hh0, c.c0), (&mut *hh1, c.c1), (&mut *hh2, c.c2)] {
                    hh[0] += F64(x);
                }
            }
        }
    }
    // `w`'s coefficients and `h`'s limb 2 are not read again: freed before `Q`'s commitment, the proof's peak (134 MB
    // each at `2^24`).
    drop(w_novel);
    drop(h2_buffer);
    lap("q on the extension coset, its coefficients", &mut timings);

    // With `Memory::Fast`, kept with its codeword (its nonzero lanes twice) until its opening, which reads the rows its
    // first queries open from it rather than encode them again.
    // With cubic formulas the stack's twelve leading slots (`B` in `G`'s).
    if spec.cubic {
        stack.truncate(12 * n);
    }
    let quotient_committed = match files_q {
        None => Stack::Heap(commit_quotient(stack, qv, setup.memory)),
        Some([q, h]) => {
            setup.keep_words(Words::Shared(h));
            // The allocators' freed pages returned before `Q`'s commitment sweeps its file: a system short of memory
            // then keeps `Q`'s pages rather than swapping those.
            prover_alloc::release();
            // The lanes inside `G`'s slots (3 and 7) zero.
            let lane = 1usize << (qv - pcs_claim::LANE_FOLD);
            let shapes: Vec<LaneShape> = (0..q.len() / lane)
                .map(|l| {
                    let slots = (l * lane / n)..((l + 1) * lane).div_ceil(n);
                    if slots.clone().all(|s| s == 3 || s == 7) {
                        LaneShape::Zero
                    } else {
                        LaneShape::Dense
                    }
                })
                .collect();
            let options = pcs_claim::lean_pcs::Options {
                shapes: &shapes,
                keep_codeword: false,
                parts: FILES_QUOTIENT_PARTS,
            };
            Stack::Lent(
                pcs_claim::lean_pcs::commit_leading_lent(&q, qv, &options),
                Words::Shared(q),
            )
        }
    };
    writer.send_root(&quotient_committed.root());
    writer.send(E::from(quotient_committed.ood()));
    let t = F192::from(writer.sample());
    lap("Q: table, commit", &mut timings);

    let digits: Vec<F192> = std::iter::successors(Some(t), |&x| Some(x * x + x))
        .take(m + 1)
        .collect();
    let eq = primitives::multilinear::eq_table(&digits[r..m]);
    let width = 1usize << r;
    let folds = parallel::map_reduce(
        eq.len() >> 6.min(m - r),
        || vec![F192::ZERO; width],
        |c| {
            let run = 1usize << 6.min(m - r);
            let mut acc = vec![F192::ZERO; width];
            for j in c * run..(c + 1) * run {
                for k in 0..width {
                    acc[k] += eq[j].mul_base(w_b[(j << r) + k]);
                }
            }
            acc
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
            a
        },
    );
    // `σ(t)`, from the setup's words (`κ(t)` is the verifier's).
    let mut sigma_t = primitives::multilinear::mle_eval_par(&setup.words()[..n], &digits[..m]);
    if let Cheat::ShiftSigma(e) = cheat {
        sigma_t += e;
    }
    match spec.fold {
        Fold::Values => {
            folds.iter().chain([&sigma_t]).for_each(|&x| writer.send(E::from(x)));
            let _rho = writer.sample();
        }
        Fold::Sumcheck => {
            // `σ(t)` is not sent: the verifier solves the last round's check for it.
            let public: Vec<E> = public.iter().map(|&x| E::from(x)).collect();
            let at = [alpha, gamma, t].map(E::from);
            sumcheck_fold(spec, &public, at, E::from(sigma_t), &folds, &mut writer, cheat);
        }
    }
    lap("t: the values", &mut timings);

    let stream = writer.stream;
    let (reduced, _) = super::verifier::verify(spec, iv, claim, &stream, Checks::Enforce)
        .expect("the verifier accepts its own stream");
    Proved {
        stream,
        roots: [witness_committed.root(), quotient_committed.root()],
        witness: witness_committed,
        quotient: quotient_committed,
        reduced,
        timings,
    }
}

/// The quadratic form `Θ(u) = Θ_0 + Σ_c L_c u_c + Σ_{(a, b)} M_ab u_a u_b` of the row's cells that the identity reads
/// ([`super::verifier::Fold::Sumcheck`]): `X u_0 + Y A(u, u)` (`verifier::theta_coefficients`, `verifier::pushes_bilinear`),
/// its coefficients read off the verifier's own function at unit vectors (`A(p, q)` is a constant, a linear form in `p`
/// and a bilinear form in `(p, q)`, which is how the sumcheck's last round evaluates it).
struct ThetaForm {
    constant: E,
    linear: Vec<E>,
    bilinear: Vec<(usize, usize, E)>,
}

fn theta_form(spec: &Spec, public: &[E], [alpha, gamma, t]: [E; 3], sigma_t: E) -> ThetaForm {
    let width = 1usize << spec.log_row;
    let at = at_t(spec, public, alpha, gamma, t);
    let zero = vec![E::default(); width];
    let unit = |c: usize| {
        let mut v = zero.clone();
        v[c] = E::new(1, 0, 0);
        v
    };
    let (c, den) = pushes_bilinear(spec, &at, &zero, &zero);
    let (x, y) = theta_coefficients(&at, alpha, t, sigma_t, den);
    let linear_at: Vec<E> = (0..width)
        .map(|a| pushes_bilinear(spec, &at, &unit(a), &zero).0)
        .collect();
    // The products the formulas read: the shared atoms' and every other formula's (cells relative to its role).
    let mut pairs = std::collections::BTreeSet::new();
    if let Some(plan) = &spec.sums {
        pairs.extend(plan.products.iter().copied());
    }
    for (gi, g) in spec.groups.iter().enumerate() {
        if spec.sums.as_ref().is_some_and(|plan| plan.groups[gi].is_some()) {
            continue;
        }
        for (_, a, b) in &g.formula.products {
            for (_, ca) in &a.terms {
                for (_, cb) in &b.terms {
                    pairs.insert((*ca as usize ^ g.role, *cb as usize ^ g.role));
                }
            }
        }
    }
    let bilinear = pairs
        .into_iter()
        .map(|(a, b)| {
            let m = pushes_bilinear(spec, &at, &unit(a), &unit(b)).0 + linear_at[a];
            (a, b, y * m)
        })
        .collect();
    let mut linear: Vec<E> = linear_at.iter().map(|&l| y * (l + c)).collect();
    linear[0] += x;
    ThetaForm {
        constant: y * c,
        linear,
        bilinear,
    }
}

/// The sumcheck fold's stream after `σ(t)` ([`super::verifier::Fold::Sumcheck`], `docs/recursion.md`): the
/// degree-2 sumcheck of `F(k_1, k_2) = M(k_1, k_2) a_{k_1} a_{k_2} + L(k_1) a_{k_1} [k_2 = 0] + Θ_0 [k_1 = k_2 = 0]`
/// over `x = k_1 + 2^r k_2`, its top bit first (`M`, `L` the form's coefficients in the fold values' basis: the cell
/// `c` is `Σ_k eq(k, y(c)) a_k`), then `ĝ(r_1) / eq(0, r_1)` and `ĝ(r_2) / eq(0, r_2)`.
fn sumcheck_fold(
    spec: &Spec,
    public: &[E],
    challenges: [E; 3],
    sigma_t: E,
    folds: &[F192],
    writer: &mut KeccakWriter,
    cheat: Cheat,
) {
    let r = spec.log_row;
    let width = 1usize << r;
    let one = E::new(1, 0, 0);
    let form = theta_form(spec, public, challenges, sigma_t);
    let t = challenges[2];
    let mut w = vec![t];
    for l in 0..r {
        let x = w[l];
        w.push(x.square() + x);
    }
    // `A[c][k] = eq(k, y(c))`, `y_l(c) = w_l + ω_{c >> l}`.
    let basis: Vec<Vec<E>> = (0..width)
        .map(|c| {
            let y: Vec<E> = (0..r).map(|l| w[l] + E::from(F192::from(point(c >> l)))).collect();
            (0..width)
                .map(|k| (0..r).fold(one, |acc, l| acc * if k >> l & 1 == 1 { y[l] } else { one + y[l] }))
                .collect()
        })
        .collect();
    let a: Vec<E> = folds.iter().map(|&x| E::from(x)).collect();
    let size = width * width;
    let mut tp = vec![E::default(); size];
    for &(ca, cb, m) in &form.bilinear {
        for k2 in 0..width {
            let mb = m * basis[cb][k2];
            for k1 in 0..width {
                tp[k1 + (k2 << r)] += mb * basis[ca][k1];
            }
        }
    }
    let mut tr = vec![E::default(); size];
    for k in 0..width {
        tr[k] = (0..width).fold(E::default(), |acc, c| acc + form.linear[c] * basis[c][k]);
    }
    let mut ts = vec![E::default(); size];
    ts[0] = form.constant;
    let mut ta: Vec<E> = (0..size).map(|x| a[x & (width - 1)]).collect();
    let mut tb: Vec<E> = (0..size).map(|x| a[x >> r]).collect();
    let mut sum = (0..size).fold(E::default(), |acc, x| {
        acc + tp[x] * ta[x] * tb[x] + tr[x] * ta[x] + ts[x]
    });
    let mut point_x = vec![E::default(); 2 * r];
    for round in 0..2 * r {
        let half = tp.len() / 2;
        let mut c = [E::default(); 4];
        for j in 0..half {
            let lin = |v: &[E]| (v[j], v[j] + v[j + half]);
            let ((p0, p1), (a0, a1), (b0, b1), (r0, r1), (s0, s1)) = (lin(&tp), lin(&ta), lin(&tb), lin(&tr), lin(&ts));
            let (pa0, pa1, pa2) = (p0 * a0, p0 * a1 + p1 * a0, p1 * a1);
            c[0] = c[0] + pa0 * b0 + r0 * a0 + s0;
            c[1] = c[1] + pa0 * b1 + pa1 * b0 + r0 * a1 + r1 * a0 + s1;
            c[2] = c[2] + pa1 * b1 + pa2 * b0 + r1 * a1;
            c[3] += pa2 * b1;
        }
        assert!(c[3].is_zero(), "the rounds are of degree 2");
        if round == 0 {
            if let Cheat::ShiftTheta(e) = cheat {
                c[1] += E::from(e);
            }
            [c[0], c[1], c[2]].into_iter().for_each(|x| writer.send(x));
        } else {
            debug_assert!(
                matches!(cheat, Cheat::ShiftTheta(_)) || c[1] + c[2] == sum,
                "round {round}'s sum"
            );
            // The verifier's `c_1`: the honest one, unless `Θ` was sent off.
            c[1] = sum + c[2];
            [c[0], c[2]].into_iter().for_each(|x| writer.send(x));
        }
        let x = writer.sample();
        point_x[2 * r - 1 - round] = x;
        for v in [&mut tp, &mut ta, &mut tb, &mut tr, &mut ts] {
            for j in 0..half {
                v[j] = v[j] + x * (v[j] + v[j + half]);
            }
            v.truncate(half);
        }
        sum = c[0] + x * (c[1] + x * c[2]);
    }
    debug_assert!(
        matches!(cheat, Cheat::ShiftTheta(_)) || sum == tp[0] * ta[0] * tb[0] + tr[0] * ta[0] + ts[0],
        "the last round"
    );
    // `r_1`'s coordinates are `x`'s low bits, `r_2`'s its high bits.
    let (alpha1, alpha2) = (ta[0], tb[0]);
    let eq0 = |rho: &[E]| rho.iter().fold(one, |acc, &x| acc * (one + x));
    let (r1, r2) = point_x.split_at(r);
    let mut g1 = alpha1 * eq0(r1).inv();
    let g2 = alpha2 * eq0(r2).inv();
    if let Cheat::ShiftTheta(_) = cheat {
        // The verifier's last round, `e_1 e_2 (X p_0 + Y A(p, q))` with `p = g eq(y(·), r_1)`, is affine in `g`: solved
        // for the round's value `sum` (which carries the error).
        let [alpha, gamma, t] = challenges;
        let at = at_t(spec, public, alpha, gamma, t);
        let q = super::verifier::eq_cells(&at.w, r2, g2);
        let last = |g: E| {
            let p = super::verifier::eq_cells(&at.w, r1, g);
            let (num, den) = pushes_bilinear(spec, &at, &p, &q);
            let (x, y) = theta_coefficients(&at, alpha, t, sigma_t, den);
            eq0(r1) * eq0(r2) * (x * p[0] + y * num)
        };
        let (f0, f1) = (last(E::default()), last(one));
        g1 = (sum + f0) * (f1 + f0).inv();
    }
    writer.send(g1);
    writer.send(g2);
}

/// The openings, one a claim: `W`'s, the setup's, `Q`'s, and with the sumcheck fold `W`'s second (the contract's order).
pub struct Openings {
    pub proofs: Vec<pcs_claim::lean_pcs::Proof>,
}

/// π2's claims, in the contract's order (`W`, the setup, `Q`, and with the sumcheck fold `W`'s second): each the EIP draft's PCS claim on its commitment
/// (the roots the proof commits, their out-of-domain answers, the setup's).
pub fn claims(
    log_n: usize,
    reduced: &Reduced<E>,
    roots: &[Hash; 2],
    setup_root: &Hash,
    setup_ood: F192,
) -> Vec<PcsClaim> {
    let [wv, qv, sv] = stack_vars(log_n);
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
    let [w_ood, q_ood] = reduced.oods.map(F192::from);
    reduced
        .claims()
        .into_iter()
        .map(|(stack, c)| match stack {
            Pi2Stack::Witness => pcs(wv, &roots[0], w_ood, c),
            Pi2Stack::Setup => pcs(sv, setup_root, setup_ood, c),
            Pi2Stack::Quotient => pcs(qv, &roots[1], q_ood, c),
        })
        .collect()
}

pub fn open(proved: Proved, setup: &Setup) -> (Reduced<E>, [Hash; 2], Openings) {
    let Proved {
        roots,
        witness,
        quotient,
        reduced,
        ..
    } = proved;
    let m = setup.sigma_on_v.len().trailing_zeros() as usize;
    let profile = std::env::var_os("PI2_PROFILE").is_some();
    let timed = |name: &str, f: &mut dyn FnMut() -> pcs_claim::lean_pcs::Proof| {
        let clock = Instant::now();
        let proof = f();
        if profile {
            eprintln!("    open: {:7.3} s  {name}", clock.elapsed().as_secs_f64());
        }
        proof
    };
    let all = claims(m, &reduced, &roots, &setup.root(), setup.ood());
    let (cw, cs, cq) = (&all[0], &all[1], &all[2]);
    // The sumcheck fold's second claim on `W`, opened first: `W` is kept for it.
    let pw2 = all
        .get(3)
        .map(|cw2| timed("W (second claim)", &mut || witness.open_ref(cw2)));
    let mut witness = Some(witness);
    let pw = timed("W", &mut || witness.take().expect("W opened once").open_once(cw, setup));
    let ps = timed("setup", &mut || setup.open(cs));
    let pq = match quotient {
        Stack::Heap(quotient) if setup.memory == Memory::Fast => {
            let pq = timed("Q", &mut || pcs_claim::lean_pcs::open(&quotient, cq));
            // Q's stack back to the setup's spare, for the next proof's.
            if let Ok(mut spare) = setup.spare.lock() {
                *spare = quotient.into_words();
            }
            pq
        }
        quotient => {
            let mut quotient = Some(quotient);
            timed("Q", &mut || {
                quotient.take().expect("Q opened once").open_once(cq, setup)
            })
        }
    };
    let mut proofs = vec![pw, ps, pq];
    proofs.extend(pw2);
    (reduced, roots, Openings { proofs })
}

/// What the block's openings prove of π2's claims (three; four with the sumcheck fold): one opening a claim, each with
/// `pcs_claim::verify_claim` (the EIP draft's `pcs_verify`).
pub fn verify_openings(
    log_n: usize,
    reduced: &Reduced<E>,
    roots: &[Hash; 2],
    setup_root: &Hash,
    setup_ood: F192,
    openings: &Openings,
) -> Result<(), ::leanvm_verifier::VerifierError> {
    let claims = claims(log_n, reduced, roots, setup_root, setup_ood);
    match openings.proofs.len().cmp(&claims.len()) {
        std::cmp::Ordering::Less => return Err(::leanvm_verifier::VerifierError::ProofExhausted),
        std::cmp::Ordering::Greater => return Err(::leanvm_verifier::VerifierError::ProofNotConsumed),
        std::cmp::Ordering::Equal => {}
    }
    for (claim, proof) in claims.iter().zip(&openings.proofs) {
        pcs_claim::lean_pcs::verify_claim(claim, proof)?;
    }
    Ok(())
}

/// Whether each claim holds on the stacks (by evaluation), in the contract's order: `W`, the setup, `Q` (then `W`'s
/// second claim with the sumcheck fold).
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
            Pi2Stack::Quotient => holds(proved.quotient.words(), c),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Q`'s slots: `H`, `q` (two digits) of three limbs and seven zero slots, sixteen in all, each where its bits say
    /// (`b_0 + 2 b_1 + 4 limb`): `H` at `(0, 0)`, the two digits at `(1, 0)` and `(0, 1)` (contiguous slots), `G` at
    /// `(1, 1)`, limb code 3 zero (`docs/recursion.md`).
    #[test]
    fn quotient_slots_are_their_bits() {
        let mut used = vec![false; QUOTIENT_SLOTS];
        let mut take = |slot: usize, b0: usize, b1: usize, limb: usize| {
            assert_eq!(slot, b0 + 2 * b1 + 4 * limb);
            assert!(!std::mem::replace(&mut used[slot], true), "slot {slot} once");
        };
        for l in 0..3 {
            take(h_slot(l), 0, 0, l);
            take(q_slot(l), 1, 0, l);
            take(q_slot(l) + 1, 0, 1, l);
            assert_eq!(EMPTY_SLOTS[l], 3 + 4 * l, "G's limb {l} at (1, 1)");
        }
        assert_eq!(EMPTY_SLOTS[3..], [12, 13, 14, 15], "limb code 3 zero");
        for slot in EMPTY_SLOTS {
            assert!(!used[slot], "slot {slot} is zero");
        }
        assert_eq!(used.iter().filter(|&&u| u).count() + EMPTY_SLOTS.len(), QUOTIENT_SLOTS);
    }
}
