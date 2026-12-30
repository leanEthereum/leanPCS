// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The commitment and the opening are leanPCS's own prover
// (`lean_pcs_prover`, leanVM 10a632c8, https://github.com/leanEthereum/leanVM, vendored in `crates/upstream`), as
// crates/membership/quotient/src/opening.rs calls it.
//! The EIP draft's PCS claims (`eip-draft_leanPCS.md`, "PCS claims"; `docs/pcs.md`): leanPCS's
//! ([`lean_pcs`], leanVM `10a632c8`), that the multilinear polynomial `f` over `K = GF(2^64)` in `n` variables
//! committed to as `commitment` takes the value `value` (in `E = GF(2^192)`) at `point` (in `E^n`).
//!
//! This root holds what the claims' prover is made of: [`Committed`] (`lean_pcs_prover`'s commitment, which holds the
//! committed words, with its root), the committed words' memory ([`FreshWords`],
//! [`mapped_words`]), [`evaluate`] and [`evaluate_lanes`], and the elements' bytes ([`element_bytes`]). [`lean_pcs`] commits, claims, opens and verifies; [`mask`] is the masked layout that makes a
//! plain opening reveal nothing beyond the claim.
//!
//! **Variables.** `f(x) = Σ_i f_i Π_j (x_j if bit j of i is 1, else 1 - x_j)`, `f_i` the `i`-th committed word,
//! bit 0 the least significant: `x_0 .. x_{n-7}` are the coordinates inside one of WHIR's `64` lanes of `2^(n-6)`
//! words, `x_{n-6} .. x_{n-1}` the lane's index (word `i` is word `i mod 2^(n-6)` of lane `i >> (n-6)`), which is
//! the order WHIR's prover and verifier read a point of the stack in.

/// leanPCS, leanVM's 160-bit PCS (leanVM `10a632c8`): its claims, commitments and openings, by `lean_pcs_prover`,
/// checked by `lean_pcs_verifier`.
pub mod lean_pcs;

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

/// [`evaluate`] of the `2^n` words (`n = point.len()`) whose leading whole lanes are `words` and the rest zero.
pub fn evaluate_lanes(words: &[F64], point: &[F192]) -> F192 {
    let lane = 1usize << (point.len() - LANE_FOLD);
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && words.len() <= 1 << point.len(),
        "whole lanes of the 2^n words"
    );
    mle_eval_par(words, point)
}

/// [`evaluate`] of the `2^n` words (`n = point.len()`) whose whole lanes from lane `first_lane` on are `words` and the
/// rest zero.
pub fn evaluate_lanes_from(words: &[F64], first_lane: usize, point: &[F192]) -> F192 {
    if first_lane == 0 {
        return evaluate_lanes(words, point);
    }
    let d = point.len() - LANE_FOLD;
    let lane = 1usize << d;
    assert!(
        !words.is_empty() && words.len().is_multiple_of(lane) && first_lane * lane + words.len() <= 1 << point.len(),
        "whole lanes of the 2^n words"
    );
    let weights = primitives::multilinear::eq_table(&point[d..]);
    // Lane by lane (each evaluated by the workers), weighted by the point's lane coordinates.
    let lanes = words.chunks_exact(lane).map(|words| mle_eval_par(words, &point[..d]));
    lanes.zip(&weights[first_lane..]).map(|(v, &w)| v * w).sum()
}

/// A commitment with its words: `lean_pcs_prover`'s, which holds the committed words (the whole lanes of the `2^n`
/// from the commitment's first lane on, the rest zero) and what its openings need, with its `n` and root.
pub struct Committed {
    pub n: usize,
    pub root: lean_pcs::Root,
    inner: lean_pcs_prover::Committed,
}

impl Committed {
    fn new(inner: lean_pcs_prover::Committed, n: usize) -> Self {
        let root = inner.commitment().root.0;
        Self { n, root, inner }
    }

    /// The committed words: the whole lanes of `f`'s `2^n` from lane [`Self::first_lane`] on (the rest zero).
    pub fn words(&self) -> &[F64] {
        self.inner.words()
    }

    /// The lane of `f`'s `2^n` words the committed words start at (`lean_pcs::Options::first_lane`).
    pub fn first_lane(&self) -> usize {
        self.inner.first_lane()
    }

    /// The committed words, the commitment dropped: for a buffer reused by the next proof.
    pub fn into_words(self) -> Vec<F64> {
        self.inner.into_words()
    }

    /// The commitment's prover's state apart from its words (`lean_pcs_prover::Committed::into_parts`): the words may
    /// be dropped and made again for the opening ([`Oracle::with_words`]).
    pub fn into_parts(self) -> (Oracle, Vec<F64>) {
        let (inner, words) = self.inner.into_parts();
        (
            Oracle {
                n: self.n,
                root: self.root,
                inner,
            },
            words,
        )
    }
}

/// A commitment without its words ([`Committed::into_parts`]): its tree and its codeword if kept, with its `n` and
/// root.
pub struct Oracle {
    pub n: usize,
    pub root: lean_pcs::Root,
    inner: lean_pcs_prover::CommittedOracle,
}

impl Oracle {
    fn new(inner: lean_pcs_prover::CommittedOracle, n: usize) -> Self {
        let root = inner.commitment().root.0;
        Self { n, root, inner }
    }

    /// The lane of `f`'s `2^n` words the committed words start at (`lean_pcs::Options::first_lane`).
    pub fn first_lane(&self) -> usize {
        self.inner.first_lane()
    }

    /// The commitment, its words given back: `words` must be the committed words (`lean_pcs_prover::Committed::
    /// from_parts`: other words of the same length give openings that do not verify).
    ///
    /// # Panics
    ///
    /// If `words` is not as long as the committed words.
    pub fn with_words(self, words: Vec<F64>) -> Committed {
        Committed {
            n: self.n,
            root: self.root,
            inner: lean_pcs_prover::Committed::from_parts(self.inner, words),
        }
    }

    /// The opening of `claim` on this commitment, its words lent back (`lean_pcs_prover::open_claim_parts`): the proof
    /// [`lean_pcs::open`] gives on the whole commitment. `words` must be the committed words.
    ///
    /// # Panics
    ///
    /// If `claim` is on another commitment or `words` is not as long as the committed words.
    pub fn open(&self, words: &[F64], claim: &lean_pcs::PcsClaim) -> lean_pcs::Proof {
        assert!(
            claim.n as usize == self.n && claim.root == self.root,
            "a claim on this commitment"
        );
        assert!(claim.is_consistent(), "a claim's point of n = {} coordinates", claim.n);
        lean_pcs_prover::open_claim_parts(&self.inner, words, &claim.reference())
    }
}

/// Zero `words`, returning the memory of their whole pages to the system (Linux, Android: `MADV_DONTNEED`, the pages
/// read as zeros and cost nothing until written again; elsewhere, and the partial pages at the ends, written with
/// zeros): for a buffer kept between proofs whose zero region is large (π2's `Q`, its four zero slots, 0.5 GB at
/// `2^24` positions).
pub fn zero_words(words: &mut [F64]) {
    #[cfg(any(target_os = "linux", target_os = "android"))]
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

/// `len` words, zero until written, in fresh memory where the allocator maps it fresh (a large allocation): a table
/// whose zero runs are never written (`crates/membership/quotient`'s `T`, mostly zero partner lanes), so that they are
/// neither cleared nor mapped before the commitment reads them. On transparent huge pages where the system has them.
/// Committed by [`lean_pcs::commit_fresh`], which takes it as a `Vec`.
pub struct FreshWords {
    words: Vec<F64>,
}

impl FreshWords {
    /// `len` zero words.
    pub fn new(len: usize) -> Self {
        let layout = std::alloc::Layout::array::<F64>(len).expect("a layout of len words");
        assert!(layout.size() > 0, "at least one word");
        // SAFETY: a nonzero size; zero bytes are zero words. The `Vec` frees it with the same layout.
        let words = unsafe {
            let ptr = std::alloc::alloc_zeroed(layout).cast::<F64>();
            if ptr.is_null() {
                std::alloc::handle_alloc_error(layout);
            }
            Vec::from_raw_parts(ptr, len, len)
        };
        #[cfg(target_os = "linux")]
        {
            const HUGE: usize = 2 << 20;
            let (start, end) = (words.as_ptr() as usize, words.as_ptr() as usize + len * size_of::<F64>());
            let (start, end) = (start.next_multiple_of(HUGE), end / HUGE * HUGE);
            if start < end {
                // SAFETY: inside the allocation; a hint, whose failure changes no word.
                unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_HUGEPAGE) };
            }
        }
        Self { words }
    }

    /// Leave the words `range` on the system's small pages: a run of which only a few words are written (the rest
    /// zero, never touched), which a transparent huge page would map whole for them. A hint: no word changes.
    pub fn small_pages(&mut self, range: std::ops::Range<usize>) {
        assert!(range.start <= range.end && range.end <= self.words.len());
        #[cfg(target_os = "linux")]
        {
            const PAGE: usize = 4096;
            let base = self.words.as_ptr() as usize;
            // The whole small pages inside the range.
            let start = (base + range.start * size_of::<F64>()).next_multiple_of(PAGE);
            let end = (base + range.end * size_of::<F64>()) / PAGE * PAGE;
            if start < end {
                // SAFETY: inside the allocation; a hint, whose failure changes no word.
                unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_NOHUGEPAGE) };
            }
        }
    }

    /// The words' base pointer, not derived from a borrow of the whole table (for writers that split it, such as
    /// `crates/membership/quotient`'s `T` columns: no `&mut` of the table may be made while they write).
    pub fn as_mut_ptr(&mut self) -> *mut F64 {
        self.words.as_mut_ptr()
    }

    /// The words, as the commitment takes them.
    pub fn into_vec(self) -> Vec<F64> {
        self.words
    }
}

impl std::ops::Deref for FreshWords {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        &self.words
    }
}

impl std::ops::DerefMut for FreshWords {
    fn deref_mut(&mut self) -> &mut [F64] {
        &mut self.words
    }
}

/// Read-only words in a private mapping of a file of their own, which is unlinked once mapped: for tables made once and
/// only read after (`crates/membership/quotient`'s index). Their pages are the file's, clean: on iOS they do not count
/// in the app's memory footprint, and every system can drop them under pressure and read them back.
pub struct FileWords {
    ptr: *const F64,
    len: usize,
}

// SAFETY: a read-only mapping, never written while it lives.
unsafe impl Send for FileWords {}
// SAFETY: as above.
unsafe impl Sync for FileWords {}

impl FileWords {
    /// `words` written to a new file in `dir`, then mapped.
    ///
    /// # Errors
    ///
    /// If the file cannot be made, written or mapped.
    pub fn new(words: &[F64], dir: &std::path::Path) -> std::io::Result<Self> {
        use std::io::Write as _;
        use std::os::fd::AsRawFd as _;
        assert!(!words.is_empty(), "at least one word");
        let path = dir.join(format!(
            "file-words-{}-{:x}.bin",
            std::process::id(),
            words.as_ptr() as usize
        ));
        let mut file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)?;
        let bytes = std::mem::size_of_val(words);
        // SAFETY: `F64` is a transparent `u64`: its words' bytes.
        let written = file.write_all(unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), bytes) });
        let mapped = written.and_then(|()| {
            // SAFETY: a read-only private mapping of the whole file, which `written` filled.
            let p = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    bytes,
                    libc::PROT_READ,
                    libc::MAP_PRIVATE,
                    file.as_raw_fd(),
                    0,
                )
            };
            if p == libc::MAP_FAILED {
                Err(std::io::Error::last_os_error())
            } else {
                Ok(p)
            }
        });
        // The mapping keeps the file's pages: the name and the descriptor go.
        let _ = std::fs::remove_file(&path);
        let ptr = mapped?;
        Ok(Self {
            ptr: ptr.cast(),
            len: words.len(),
        })
    }
}

impl std::ops::Deref for FileWords {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        // SAFETY: `len` words mapped readable at `ptr` while `self` lives.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl Drop for FileWords {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made, unmapped once.
        unsafe { libc::munmap(self.ptr as *mut libc::c_void, self.len * size_of::<F64>()) };
    }
}

/// Words in a shared, writable mapping of a file of their own, unlinked once mapped, zero until written: for the big
/// tables a proof writes once and then reads (π2's `Q` in the low-memory pipeline on phones). Their pages are the
/// file's: iOS does not count them in the app's memory footprint, and Linux and Android can write them back and drop
/// them under pressure. The pages never written stay holes of the file.
pub struct SharedWords {
    ptr: *mut F64,
    len: usize,
}

// SAFETY: the mapping is the struct's alone; `&self` reads it, `&mut self` writes it.
unsafe impl Send for SharedWords {}
// SAFETY: as above.
unsafe impl Sync for SharedWords {}

impl SharedWords {
    /// `len` zero words in a new file in `dir`.
    ///
    /// # Errors
    ///
    /// If the file cannot be made, sized or mapped.
    pub fn new(len: usize, dir: &std::path::Path) -> std::io::Result<Self> {
        use std::os::fd::AsRawFd as _;
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        assert!(len > 0, "at least one word");
        let path = dir.join(format!(
            "shared-words-{}-{}.bin",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)?;
        let bytes = len * size_of::<F64>();
        let mapped = file.set_len(bytes as u64).and_then(|()| {
            // SAFETY: a shared mapping of the whole file, which `set_len` sized.
            let p = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    bytes,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED,
                    file.as_raw_fd(),
                    0,
                )
            };
            if p == libc::MAP_FAILED {
                Err(std::io::Error::last_os_error())
            } else {
                Ok(p)
            }
        });
        // The mapping keeps the file's pages: the name and the descriptor go.
        let _ = std::fs::remove_file(&path);
        let ptr = mapped?;
        Ok(Self { ptr: ptr.cast(), len })
    }
}

impl std::ops::Deref for SharedWords {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        // SAFETY: `len` words mapped readable at `ptr` while `self` lives.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl std::ops::DerefMut for SharedWords {
    fn deref_mut(&mut self) -> &mut [F64] {
        // SAFETY: `len` words mapped writable at `ptr` while `self` lives, borrowed mutably.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

impl Drop for SharedWords {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made, unmapped once; the file, unlinked, goes with it.
        unsafe { libc::munmap(self.ptr.cast(), self.len * size_of::<F64>()) };
    }
}

/// A table's words: on the heap, or in a file mapping ([`FileWords`], read-only; [`SharedWords`]).
pub enum Words {
    Heap(Vec<F64>),
    File(FileWords),
    Shared(SharedWords),
}

impl std::ops::Deref for Words {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        match self {
            Self::Heap(words) => words,
            Self::File(words) => words,
            Self::Shared(words) => words,
        }
    }
}

/// The masked layout that makes a plain opening reveal nothing beyond the claim (`docs/membership.md`).
pub mod mask;

mod threads;
pub use threads::threads_from_env;

#[cfg(test)]
mod test_whir;
