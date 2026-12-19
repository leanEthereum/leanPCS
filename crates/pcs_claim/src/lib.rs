// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The commitment and the opening call this repository's
// WHIR prover (crates/whir, derived from leanVM's, https://github.com/leanEthereum/leanVM, commit c445e3d5, with
// leanPCS's trees and leanVM 10e6fd15's transcript), as crates/membership/quotient/src/opening.rs does.
//! The EIP draft's PCS claims (`eip-draft_leanPCS.md`, "PCS claims"; `docs/PCS_CLAIM.md`): leanPCS's
//! ([`lean_pcs`], leanVM `10e6fd15`), that the multilinear polynomial `f` over `K = GF(2^64)` in `n` variables
//! committed to as `commitment` takes the value `value` (in `E = GF(2^192)`) at `point` (in `E^n`).
//!
//! This root holds what the claims' prover is made of: [`Commitment`] (the Merkle tree of the committed lanes'
//! codeword, its root and the out-of-domain answer), [`Committed`] (with its words), the committed words' memory
//! ([`FreshWords`], [`mapped_words`]), [`evaluate`] and [`evaluate_lanes`], and the elements' bytes
//! ([`element_bytes`]). [`lean_pcs`] commits, claims, opens and verifies; [`mask`] is the masked layout that makes a
//! plain opening reveal nothing beyond the claim.
//!
//! **Variables.** `f(x) = Σ_i f_i Π_j (x_j if bit j of i is 1, else 1 - x_j)`, `f_i` the `i`-th committed word,
//! bit 0 the least significant: `x_0 .. x_{n-7}` are the coordinates inside one of WHIR's `64` lanes of `2^(n-6)`
//! words, `x_{n-6} .. x_{n-1}` the lane's index (word `i` is word `i mod 2^(n-6)` of lane `i >> (n-6)`), which is
//! the order WHIR's prover and verifier read a point of the stack in.

use whir::merkle::Shake320;
use std::sync::Mutex;

/// leanPCS, leanVM's 160-bit PCS (leanVM `10e6fd15`): its claims, commitments and openings, by this crate's prover,
/// checked by `lean_pcs_verifier`.
pub mod lean_pcs;

use whir::whir::{KeptCodeword, LaneTensor, Low, eq_bits};
use primitives::field::{F64, F192};
use primitives::multilinear::mle_eval_par;

// The claim's wire format (`evm_link::wire`, which the contracts pack): `ELEMENT_BYTES` an element's bytes,
// `MAX_PCS_VARIABLES` the EIP's bound on `n` (a claim with more variables is not well-formed).
pub use evm_link::wire::{ELEMENT_BYTES, MAX_PCS_VARIABLES};

/// WHIR's rate, `2^-LOG_INV_RATE`.
pub const LOG_INV_RATE: usize = 1;

/// WHIR's first fold: `2^6` lanes.
pub const LANE_FOLD: usize = 6;

/// An element of `E` as a claim encodes it: the 192-bit integer `c0 | c1 << 64 | c2 << 128` (`c_k` the coefficient
/// of `X^k`), big-endian, 24 bytes: the low 24 bytes of the EVM word `MULFIELD` takes (`lean_pcs_verifier`'s).
pub fn element_bytes(x: F192) -> [u8; ELEMENT_BYTES] {
    lean_pcs_verifier::element_bytes(x.into())
}

/// The element 24 bytes encode ([`element_bytes`]'s inverse; every 24 bytes encode one).
pub fn element_of(bytes: &[u8; ELEMENT_BYTES]) -> F192 {
    lean_pcs_verifier::element_of_bytes(bytes).into()
}

/// `f`'s value at `point`, `f` of the commitments' variable order (`f_i`'s weight `eq(point, bits of i)`, bit 0 first).
pub fn evaluate(words: &[F64], point: &[F192]) -> F192 {
    assert_eq!(words.len(), 1 << point.len());
    mle_eval_par(words, point)
}

/// [`evaluate`] of the `2^n` words (`n = point.len()`) whose leading whole lanes are `words` and the rest zero:
/// `Σ_l eq(point_high, l) · Σ_y lane_l[y] eq(point_low, y)` over the lanes `words` holds.
pub fn evaluate_lanes(words: &[F64], point: &[F192]) -> F192 {
    let log_lane = point.len() - LANE_FOLD;
    combine_lanes(&lane_products(words, point, None), &point[log_lane..])
}

/// `Σ_y lane_l[y] eq(point_low, y)` for each lane `l` of `words` (its leading whole lanes of the `2^n` words, `n =
/// point.len()`), in one pass over them: what an opening's lane rounds start from, at a tensor of `eq(point, ·)`.
fn lane_products(words: &[F64], point: &[F192], zero: Option<&[bool]>) -> Vec<F192> {
    let n = point.len();
    let log_lane = n - LANE_FOLD;
    let lane = 1usize << log_lane;
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && words.len() <= 1 << n,
        "whole lanes of the 2^n words"
    );
    whir::whir::dense_lane_inner_products_skipping(words, lane, &[&Low(point[..log_lane].to_vec())], zero)
        .pop()
        .expect("one low weight")
}

/// `Σ_l eq(high, l) · products[l]`.
fn combine_lanes(products: &[F192], high: &[F192]) -> F192 {
    products
        .iter()
        .enumerate()
        .fold(F192::ZERO, |acc, (l, &p)| acc + eq_bits(high, l) * p)
}

/// A commitment, and what its openings need but the words: the Merkle tree of the committed lanes' codeword, the
/// codeword itself if it was kept (which the first opening reads its queried rows from, and frees), and the committed
/// lanes' products with the out-of-domain point's low weight, which every opening's lane rounds start from. The words
/// are the caller's ([`lean_pcs::commit_words`], [`lean_pcs::open`]); [`Committed`] keeps them too. Its trees are
/// leanPCS's, of SHAKE256-320.
pub struct Commitment {
    pub n: usize,
    pub root: lean_pcs::Root,
    /// `f(ood_point(n, root))`.
    pub ood: F192,
    tree: Vec<lean_pcs::Root>,
    codeword: Mutex<Option<KeptCodeword>>,
    /// `Σ_y lane_l[y] eq(z_low, y)` for each committed lane `l`, `z = ood_point(n, root)`.
    ood_lanes: Vec<F192>,
    /// Which committed lanes are all zero ([`zero_lanes`]): not encoded, at the commitment nor at an opening's queried
    /// rows, and left out of the openings' lane passes. A kept codeword says itself which lanes it holds.
    zero_lanes: Vec<bool>,
    /// Whether `tree` holds its leaf digests: else ([`release_leaves`]) their memory is returned, and an opening
    /// hashes the rows of the leaves it sends again.
    leaves: bool,
}

/// Zero `words`, returning the memory of their whole pages to the system (Linux: `MADV_DONTNEED`, the pages read as
/// zeros and cost nothing until written again; elsewhere, and the partial pages at the ends, written with zeros): for a
/// buffer kept between proofs whose zero region is large (π2's `Q`, its four zero slots, 0.5 GB at `2^24` positions).
pub fn zero_words(words: &mut [F64]) {
    #[cfg(target_os = "linux")]
    {
        const PAGE: usize = 4096;
        let base = words.as_mut_ptr() as usize;
        let end = base + std::mem::size_of_val(words);
        let (start, stop) = (base.next_multiple_of(PAGE), end / PAGE * PAGE);
        if start < stop {
            // SAFETY: whole pages inside `words`, which this borrows mutably; a private anonymous mapping's pages read
            // as zeros after `MADV_DONTNEED`. The ends, and the whole slice if the call fails, are written below.
            let done = unsafe { libc::madvise(start as *mut libc::c_void, stop - start, libc::MADV_DONTNEED) } == 0;
            if done {
                let (head, rest) = words.split_at_mut((start - base) / size_of::<F64>());
                let tail = (end - stop) / size_of::<F64>();
                let at = rest.len() - tail;
                head.fill(F64::ZERO);
                rest[at..].fill(F64::ZERO);
                return;
            }
        }
    }
    parallel::chunks_mut(words, 1 << 12, |_, c| c.fill(F64::ZERO));
}

/// Return the memory of `commitment`'s leaf digests (half its tree) to the system: an opening encodes and hashes the
/// rows of the leaves whose digests it sends instead (`whir::whir`'s `l0_leaves`). The same proofs. On Linux; elsewhere
/// only the flag changes.
pub fn release_leaves(commitment: &mut Commitment) {
    commitment.leaves = false;
    // A trimmed tree (`whir::merkle::set_trim_levels`) holds no leaf digest. [Added: night `rmem2`.]
    let num_leaves = 1usize << (commitment.n - LANE_FOLD + LOG_INV_RATE);
    if commitment.tree.len() != 2 * num_leaves - 1 {
        return;
    }
    let leaves = commitment.tree.len().div_ceil(2);
    #[cfg(target_os = "linux")]
    {
        const PAGE: usize = 4096;
        let base = commitment.tree.as_ptr() as usize;
        let (start, end) = (base.next_multiple_of(PAGE), (base + leaves * size_of::<lean_pcs::Root>()) / PAGE * PAGE);
        if start < end {
            // SAFETY: whole pages inside the tree's level 0, which nothing reads again (`leaves` false); they read as
            // zeros if touched. A hint whose failure changes nothing.
            unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_DONTNEED) };
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = leaves;
}

/// Commit to the `2^n` words whose leading whole lanes (of `2^(n-6)` words) are `words` and the rest zero, without
/// encoding the zero lanes: leanVM's commitment of the leading lanes is the whole stack's (its root and its proofs are
/// those of the `2^n` words: the zero lanes' codeword is zero, and a Merkle leaf hashes them first). The all-zero lanes
/// `zero` (a flag a lane of `words`) already found, the encoding buffer in `scratch`'s allocation when that holds it
/// (else in fresh memory, left in `scratch`). With `keep_codeword`, the codeword (`2^LOG_INV_RATE` words a word of the
/// lanes not all zero) is kept for the openings; the root and the proofs are the same.
fn commit_flagged(
    words: &[F64],
    n: usize,
    keep_codeword: bool,
    zero: Vec<bool>,
    scratch: &mut Vec<F64>,
    parts: usize,
) -> Commitment {
    let (root, tree, codeword) = if keep_codeword {
        let (commitment, codeword, tree) =
            whir::whir::commit_skipping::<Shake320>(words, n, LANE_FOLD, LOG_INV_RATE, &zero);
        (commitment.root, tree, Some(codeword))
    } else {
        // The encoding buffer, one replica of the codeword with its compact lanes compact: `scratch`, or memory
        // mapped by the workers (`commit_tree_skipping_in`).
        let (commitment, tree) = whir::whir::commit_tree_skipping_into_parts::<Shake320>(
            words,
            n,
            LANE_FOLD,
            LOG_INV_RATE,
            &zero,
            scratch,
            parts,
        );
        (commitment.root, tree, None)
    };
    // The answer from the committed lanes' products with the point's low weight, which the openings reuse.
    let z = lean_pcs::ood_point(n, &root);
    let ood_lanes = lane_products(words, &z, Some(&zero));
    let ood = combine_lanes(&ood_lanes, &z[n - LANE_FOLD..]);
    Commitment {
        n,
        root,
        ood,
        tree,
        codeword: Mutex::new(codeword),
        ood_lanes,
        zero_lanes: zero,
        leaves: true,
    }
}

/// Which lanes (of `lane` words) of `words` are all zero, read in parallel: first each lane's first run, which
/// settles a lane with a nonzero word there (every lane of the membership proof's `T`, whose sparse partner lanes
/// have their masks at their first in-lane positions), then the other runs of the lanes it did not settle, each read
/// up to its first nonzero word. [The two passes added here: one pass read every run of `T`'s sparse lanes.]
pub fn zero_lanes(words: &[F64], lane: usize) -> Vec<bool> {
    const RUN: usize = 1 << 16;
    let run = RUN.min(lane);
    let n_lanes = words.len() / lane;
    // Whether a run is zero: or-ed 64 words at a time (vectored), up to the first nonzero group.
    let zero = |at: usize| {
        words[at..at + run]
            .chunks(64)
            .all(|c| c.iter().fold(0u64, |a, w| a | w.0) == 0)
    };
    let mut zero_lanes = parallel::map_collect(n_lanes, |l| zero(l * lane));
    let open: Vec<usize> = (0..n_lanes).filter(|&l| zero_lanes[l]).collect();
    let rest = lane / run - 1;
    if rest > 0 && !open.is_empty() {
        let zero_runs = parallel::map_collect(open.len() * rest, |i| {
            zero(open[i / rest] * lane + (1 + i % rest) * run)
        });
        for (&l, runs) in open.iter().zip(zero_runs.chunks(rest)) {
            zero_lanes[l] = runs.iter().all(|&z| z);
        }
    }
    zero_lanes
}

/// `len` words, unwritten, their memory mapped by the workers: each touches its own run of pages once, so that the
/// kernel maps (and clears) them in parallel, before a pass whose first touches are strided and would fault the same
/// pages from every thread at once.
///
/// # Safety
/// The words are uninitialised: the caller must write every word before reading it.
pub unsafe fn mapped_words(len: usize) -> Vec<F64> {
    // SAFETY: forwarded.
    unsafe { mapped_words_reserving(len, len) }
}

/// [`mapped_words`] in an allocation of `capacity >= len` words, the words past `len` not touched: for a buffer whose
/// memory, once freed, is to serve a larger allocation (the allocator reuses a freed extent of the size asked).
///
/// # Safety
/// As [`mapped_words`].
pub unsafe fn mapped_words_reserving(len: usize, capacity: usize) -> Vec<F64> {
    /// A run of pages one task touches: a transparent huge page.
    const RUN: usize = (2 << 20) / size_of::<F64>();
    /// The words of the smallest page, one touched in each.
    const PAGE: usize = 4096 / size_of::<F64>();
    let mut v: Vec<F64> = Vec::with_capacity(capacity.max(len));
    let base = parallel::SendPtr(v.as_mut_ptr());
    parallel::for_each(len.div_ceil(RUN), |r| {
        for i in (r * RUN..len.min((r + 1) * RUN)).step_by(PAGE) {
            // SAFETY: inside the allocation; a word the caller writes before reading, written here only to map its
            // page (volatile, so that the store is not elided).
            unsafe { base.add(i).write_volatile(F64::ZERO) };
        }
    });
    // SAFETY: the capacity holds `len` plain words, which the caller writes before reading.
    unsafe { v.set_len(len) };
    v
}

/// `len` words in fresh anonymous memory, zero until written, on transparent huge pages where the system has them:
/// a table whose zero runs are never written (`crates/membership/quotient`'s `T`, mostly zero partner lanes), so
/// that they are neither cleared nor mapped before the commitment reads them (as the zero page). Committed by
/// [`lean_pcs::commit_fresh`].
pub struct FreshWords {
    words: *mut F64,
    len: usize,
    #[cfg(unix)]
    map: (*mut libc::c_void, usize),
    #[cfg(not(unix))]
    vec: Vec<F64>,
}

// SAFETY: the mapping is owned, as a `Vec`'s buffer is.
unsafe impl Send for FreshWords {}
// SAFETY: shared access reads only.
unsafe impl Sync for FreshWords {}

impl FreshWords {
    /// `len` zero words.
    #[cfg(unix)]
    pub fn new(len: usize) -> Self {
        const HUGE: usize = 2 << 20;
        let bytes = len * size_of::<F64>() + HUGE;
        // SAFETY: a new private anonymous mapping, its pages zero.
        let map = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                bytes,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        assert_ne!(map, libc::MAP_FAILED, "mmap of {bytes} bytes");
        let words = (map as usize).next_multiple_of(HUGE) as *mut F64;
        #[cfg(target_os = "linux")]
        // SAFETY: inside the mapping; a hint, whose failure changes no word.
        unsafe {
            libc::madvise(words.cast(), len * size_of::<F64>(), libc::MADV_HUGEPAGE)
        };
        Self {
            words,
            len,
            map: (map, bytes),
        }
    }

    /// `len` zero words.
    #[cfg(not(unix))]
    pub fn new(len: usize) -> Self {
        let mut vec = vec![F64::ZERO; len];
        Self {
            words: vec.as_mut_ptr(),
            len,
            vec,
        }
    }

    /// Leave the words `range` on the system's small pages: a run of which only a few words are written (the rest
    /// zero, never touched), which a transparent huge page would map whole for them. A hint: no word changes.
    pub fn small_pages(&mut self, range: std::ops::Range<usize>) {
        assert!(range.start <= range.end && range.end <= self.len);
        #[cfg(target_os = "linux")]
        {
            const PAGE: usize = 4096;
            // The whole small pages inside the range.
            let start = (self.words as usize + range.start * size_of::<F64>()).next_multiple_of(PAGE);
            let end = (self.words as usize + range.end * size_of::<F64>()) / PAGE * PAGE;
            if start < end {
                // SAFETY: inside the mapping; a hint, whose failure changes no word.
                unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_NOHUGEPAGE) };
            }
        }
    }

    /// The words' base pointer, not derived from a borrow of the whole table (for writers that split it, such as
    /// `crates/membership/quotient`'s `T` columns: no `&mut` of the table may be made while they write).
    pub fn as_mut_ptr(&mut self) -> *mut F64 {
        self.words
    }
}

impl std::ops::Deref for FreshWords {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        // SAFETY: `len` words of the mapping, zero or written.
        unsafe { std::slice::from_raw_parts(self.words, self.len) }
    }
}

impl std::ops::DerefMut for FreshWords {
    fn deref_mut(&mut self) -> &mut [F64] {
        // SAFETY: as `deref`, borrowed mutably through `self`.
        unsafe { std::slice::from_raw_parts_mut(self.words, self.len) }
    }
}

#[cfg(unix)]
impl Drop for FreshWords {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made, unmapped once.
        unsafe { libc::munmap(self.map.0, self.map.1) };
    }
}

/// A committed table's words: moved in ([`lean_pcs::commit`]), or fresh memory ([`lean_pcs::commit_fresh`]).
pub enum Words {
    Vec(Vec<F64>),
    Fresh(FreshWords),
}

impl AsRef<[F64]> for Words {
    fn as_ref(&self) -> &[F64] {
        self
    }
}

impl std::ops::Deref for Words {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        match self {
            Words::Vec(v) => v,
            Words::Fresh(f) => f,
        }
    }
}

/// A commitment with its words ([`lean_pcs::commit`]); it reads as its [`Commitment`].
pub struct Committed {
    pub commitment: Commitment,
    words: Words,
}

impl std::ops::Deref for Committed {
    type Target = Commitment;

    fn deref(&self) -> &Commitment {
        &self.commitment
    }
}

impl Committed {
    /// The committed words: the leading whole lanes of `f`'s `2^n` (the rest zero).
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    /// The commitment alone, its words freed: for a caller that can make them again for the openings
    /// ([`lean_pcs::open`] takes them apart from the commitment).
    pub fn into_commitment(self) -> Commitment {
        self.commitment
    }

    /// The commitment and its words, apart.
    pub fn into_parts(self) -> (Commitment, Words) {
        (self.commitment, self.words)
    }
}

/// Commit to `f`, given by its `2^n` words (`n` checked by the caller): leanVM's commitment ([`whir::whir::commit`]'s
/// root and tree) of the `64` lanes of `2^(n-6)` words, and the out-of-domain answer, its trailing all-zero lanes left
/// out of the words kept ([`commit_flagged`]: the commitment and every opening are the whole table's). The words are
/// moved in: an opening reads them. The encoding buffer in `scratch`'s allocation when that holds it (a buffer the
/// caller is done with, its pages mapped), else in fresh memory; the buffer is left in `scratch` for the caller's next
/// use.
fn commit_trimmed(mut words: Vec<F64>, keep_codeword: bool, scratch: &mut Vec<F64>, parts: usize) -> Committed {
    let n = words.len().trailing_zeros() as usize;
    let lane = 1usize << (n - LANE_FOLD);
    let mut zero = zero_lanes(&words, lane);
    let lanes = zero.iter().rposition(|&z| !z).map_or(1, |last| last + 1);
    zero.truncate(lanes);
    words.truncate(lanes * lane);
    // The allocation past them returned (the allocator shrinks a large one in place), for the memory to come.
    words.shrink_to_fit();
    Committed {
        commitment: commit_flagged(&words, n, keep_codeword, zero, scratch, parts),
        words: Words::Vec(words),
    }
}

/// [`commit_trimmed`] of fresh words ([`FreshWords`], `2^n` of them, `n` checked by the caller), every lane kept (the
/// zero lanes are not encoded).
fn commit_fresh_with(words: FreshWords, keep_codeword: bool, scratch: &mut Vec<F64>, parts: usize) -> Committed {
    let n = words.len().trailing_zeros() as usize;
    let zero = zero_lanes(&words, 1usize << (n - LANE_FOLD));
    Committed {
        commitment: commit_flagged(&words, n, keep_codeword, zero, scratch, parts),
        words: Words::Fresh(words),
    }
}

/// `scale · eq(point, ·)` on the stack, as a lane tensor: word `y` of lane `l` weighs `scale · eq(point_high, l) ·
/// eq(point_low, y)`.
fn eq_tensor(point: &[F192], scale: F192) -> LaneTensor {
    let log_lane = point.len() - LANE_FOLD;
    LaneTensor {
        scales: (0..1usize << LANE_FOLD)
            .map(|l| scale * eq_bits(&point[log_lane..], l))
            .collect(),
        low: Low(point[..log_lane].to_vec()),
    }
}

/// What an opening does with a commitment's kept codeword, which serves it: frees it, or keeps it for another opening
/// (a claim at each of several points, a setup every proof opens).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Codeword {
    Free,
    Keep,
}

/// The masked layout that makes a plain opening reveal nothing beyond the claim (`docs/ZK_PLAIN_WHIR.md`).
pub mod mask;

mod threads;
pub use threads::threads_from_env;
