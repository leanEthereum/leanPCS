// Part of this repository (added to the vendored crate). MIT OR Apache-2.0; see AGENTS.md. It follows leanVM's
// (https://github.com/leanEthereum/leanVM) commit acec140949f5091c351501073caaa62d213a7ba6, files
// crates/fiat_shamir_prover/src/{lib.rs,transcript.rs,merkle.rs}: the duplex sponge, its grind and the proof's bytes
// that leanPCS's verifier (`lean_pcs_verifier`, on that commit's `verifier::Transcript`) reads.
//! leanPCS's transcript, prover side: the Fiat-Shamir state of leanVM `acec1409` and the proof's bytes.
//!
//! The state is leanVM `c445e3d5`'s duplex sponge (lanes `0..16` the rate, four scalars of four lanes, a domain tag
//! in each fourth lane), with two changes:
//!
//! - a challenge is its permutation's first two cells read as words, `cell_0 + y^2 cell_1 = Σ_{i<4} lane_i y^i`: the
//!   limbs `lane_0 ⊕ lane_3`, `lane_1 ⊕ lane_3`, `lane_2`;
//! - a grind absorbs its nonce (tag `4`) and permutes: the proof of work is that permutation's fourth lane, whose low
//!   `bits` bits are zero, and its output is the next challenge. A grind of zero bits is nothing.
//!
//! The proof is bytes, read by two cursors: the front one reads each scalar (three little-endian words) in transcript
//! order, the back one the Merkle openings, a row or a sibling at a time from the end
//! ([`crate::merkle::opening_bytes`]). So the openings follow the scalars, the last one first.

use primitives::field::{F64, F192};
use primitives::hash::STATE_LANES;

use crate::merkle::{Hash40, TreeHash, opening_bytes_of};

/// Scalars a permutation absorbs.
const RATE_SCALARS: usize = 4;
/// The rate's lanes, four per scalar.
const RATE_LANES: usize = 4 * RATE_SCALARS;
const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;

/// leanVM `acec1409`'s Fiat-Shamir state (the module's doc).
#[derive(Clone)]
pub struct FiatShamirState {
    /// The next permutation's input: the capacity the last one left, and in the rate the `n_pending` scalars absorbed
    /// since, then zeros.
    state: [u64; STATE_LANES],
    n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    ground: Option<F192>,
}

impl FiatShamirState {
    /// One permutation of `iv` (lanes `0..4`) and `public_input` (lanes `4..8`) from the zero state.
    pub fn new(iv: [u64; 4], public_input: [u64; 4]) -> Self {
        let mut fs = Self {
            state: [0; STATE_LANES],
            n_pending: 0,
            ground: None,
        };
        fs.state[..8].copy_from_slice([iv, public_input].as_flattened());
        fs.duplex();
        fs
    }

    /// Permute, taking the waiting scalars, and return the challenge the output gives.
    fn duplex(&mut self) -> F192 {
        primitives::hash::keccak_f(&mut self.state);
        let s = &self.state;
        let out = F192::new(s[0] ^ s[3], s[1] ^ s[3], s[2]);
        self.state[..RATE_LANES].fill(0);
        self.n_pending = 0;
        out
    }

    fn absorb(&mut self, x: F192, tag: u64) {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        let i = 4 * self.n_pending;
        self.state[i..i + 4].copy_from_slice(&[x.c0, x.c1, x.c2, tag]);
        self.n_pending += 1;
    }

    /// Absorb one scalar.
    pub fn observe(&mut self, x: F192) {
        self.absorb(x, DS_OBSERVE);
    }

    /// A challenge: the one a grind drew, else a permutation of its own.
    pub fn sample(&mut self) -> F192 {
        self.ground.take().unwrap_or_else(|| self.duplex())
    }

    /// The smallest nonce whose permutation leaves the low `bits` bits of its fourth lane zero, bound, its
    /// permutation's challenge kept for the next [`Self::sample`]; `None` for `bits = 0`, no grind at all. A long
    /// search runs on the pool, in batches of the batched permutation.
    pub fn grind(&mut self, bits: u32) -> Option<u64> {
        assert!(bits < 64, "the grinding window fits a lane");
        if bits == 0 {
            return None;
        }
        let mask = (1u64 << bits) - 1;
        let mut base = self.clone();
        base.absorb(F192::ZERO, DS_POW_NONCE);
        let lane = 4 * (base.n_pending - 1);
        let base = base.state;
        const BATCH: usize = 2 * primitives::hash::LANES;
        // The first nonce of `first .. first + BATCH` that passes.
        let batch = |first: u64| {
            let mut states = [base; BATCH];
            for (i, state) in states.iter_mut().enumerate() {
                state[lane] = first + i as u64;
            }
            primitives::hash::keccak_f_many(&mut states);
            states.iter().position(|s| s[3] & mask == 0).map(|i| first + i as u64)
        };
        let nonce = if bits < 10 {
            (0..).step_by(BATCH).find_map(batch)
        } else {
            // Blocks of twice the expected search; the first block holding a hit holds the smallest.
            let block: u64 = 1 << (bits.min(24) + 1);
            (0u64..).step_by(block as usize).find_map(|start| {
                parallel::find_first(block as usize / BATCH, |i| batch(start + (i * BATCH) as u64).is_some())
                    .and_then(|i| batch(start + (i * BATCH) as u64))
            })
        };
        let nonce = nonce.expect("a nonce exists");
        self.absorb(F192::new(nonce, 0, 0), DS_POW_NONCE);
        self.ground = Some(self.duplex());
        Some(nonce)
    }
}

/// A scalar's bytes on the wire: its three limbs, little-endian (`verifier::E::to_bytes`).
fn scalar_bytes(x: F192) -> [u8; 24] {
    let mut out = [0u8; 24];
    for (chunk, limb) in out.as_chunks_mut::<8>().0.iter_mut().zip([x.c0, x.c1, x.c2]) {
        *chunk = limb.to_le_bytes();
    }
    out
}

/// leanPCS's prover transcript: the state, the scalars sent (bound and written), and the openings, which
/// [`Self::into_proof`] puts after them, the last first.
pub struct ProverState {
    fs: FiatShamirState,
    proof: Vec<u8>,
    openings: Vec<Vec<u8>>,
}

impl ProverState {
    /// `iv` and `public_input` seed the state ([`FiatShamirState::new`]).
    pub fn new(iv: [u64; 4], public_input: [u64; 4]) -> Self {
        Self {
            fs: FiatShamirState::new(iv, public_input),
            proof: Vec::new(),
            openings: Vec::new(),
        }
    }

    /// The proof's bytes: the scalars, then the openings, the last one first.
    pub fn into_proof(mut self) -> Vec<u8> {
        self.proof.extend(self.openings.iter().rev().flatten());
        self.proof
    }

    pub fn sample(&mut self) -> F192 {
        self.fs.sample()
    }

    pub fn sample_vec(&mut self, n: usize) -> Vec<F192> {
        (0..n).map(|_| self.sample()).collect()
    }

    /// Send a scalar: bind it and write it.
    pub fn add_scalar(&mut self, x: F192) {
        self.fs.observe(x);
        self.proof.extend(scalar_bytes(x));
    }

    pub fn add_scalars(&mut self, xs: &[F192]) {
        for &x in xs {
            self.add_scalar(x);
        }
    }

    /// Send a root as two scalars: its first three words, then its last two and a zero word (`ShakeTree::next_root`).
    pub fn add_root(&mut self, root: &Hash40) {
        let w: [u64; 5] = std::array::from_fn(|i| u64::from_le_bytes(root[8 * i..8 * i + 8].try_into().unwrap()));
        self.add_scalars(&[F192::new(w[0], w[1], w[2]), F192::new(w[3], w[4], 0)]);
    }

    /// A grind of `bits` before the next challenge; its nonce written (bound by the grind, not absorbed again).
    pub fn grind(&mut self, bits: u32) {
        if let Some(nonce) = self.fs.grind(bits) {
            self.proof.extend(scalar_bytes(F192::new(nonce, 0, 0)));
        }
    }

    /// Send a Merkle opening ([`opening_bytes`]): not absorbed, its tree binds it.
    pub fn add_opening(&mut self, opening: Vec<u8>) {
        self.openings.push(opening);
    }
}

/// What a WHIR prover reads and writes of its transcript: leanPCS's ([`ProverState`]: SHAKE256-320 trees, bytes):
/// each fold round's message before its challenge, a grind before a fold challenge, no introduction messages, the
/// last level's queries checked against its polynomial in the clear (leanVM `acec1409`'s `verify_whir`). [Added
/// here.]
pub trait WhirTranscript {
    /// The hash of the oracles' trees.
    type Tree: TreeHash;
    fn sample(&mut self) -> F192;
    fn sample_vec(&mut self, n: usize) -> Vec<F192> {
        (0..n).map(|_| self.sample()).collect()
    }
    fn add_scalar(&mut self, x: F192);
    fn add_scalars(&mut self, xs: &[F192]) {
        for &x in xs {
            self.add_scalar(x);
        }
    }
    fn add_root(&mut self, root: &<Self::Tree as TreeHash>::Digest);
    fn grind(&mut self, bits: u32);
    /// Open `positions` of a tree of `num_leaves` leaves, `node(level, i)` its node `i` of `level` (the leaf digests
    /// level 0; [`crate::merkle::tree_nodes`] of a tree laid out level by level), `row(q)` the row at `q`.
    fn open(
        &mut self,
        num_leaves: usize,
        positions: &[usize],
        node: impl Fn(usize, usize) -> <Self::Tree as TreeHash>::Digest,
        row: impl Fn(usize) -> Vec<F64>,
    );
}

impl WhirTranscript for ProverState {
    type Tree = crate::merkle::Shake320;

    fn sample(&mut self) -> F192 {
        ProverState::sample(self)
    }
    fn add_scalar(&mut self, x: F192) {
        ProverState::add_scalar(self, x);
    }
    fn add_root(&mut self, root: &Hash40) {
        ProverState::add_root(self, root);
    }
    fn grind(&mut self, bits: u32) {
        ProverState::grind(self, bits);
    }
    fn open(
        &mut self,
        num_leaves: usize,
        positions: &[usize],
        node: impl Fn(usize, usize) -> Hash40,
        row: impl Fn(usize) -> Vec<F64>,
    ) {
        self.add_opening(opening_bytes_of(num_leaves, positions, node, row));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(k: u64) -> F192 {
        F192::new(k, k ^ 0x1234, k.rotate_left(17))
    }

    // leanVM `c445e3d5`'s tests of its duplex (`fs_binds_*`), on leanPCS's state. [Moved here.]
    #[test]
    fn fs_binds_the_public_input_and_the_iv() {
        let mut a = FiatShamirState::new([1, 2, 3, 4], [5, 6, 7, 8]);
        let mut b = FiatShamirState::new([1, 2, 3, 4], [5, 6, 7, 9]);
        let mut c = FiatShamirState::new([0, 2, 3, 4], [5, 6, 7, 8]);
        let (a, b, c) = (a.sample(), b.sample(), c.sample());
        assert!(a != b && a != c);
    }

    #[test]
    fn fs_binds_order() {
        let mut a = FiatShamirState::new([1; 4], [0; 4]);
        a.observe(f(1));
        a.observe(f(2));
        let mut b = FiatShamirState::new([1; 4], [0; 4]);
        b.observe(f(2));
        b.observe(f(1));
        assert_ne!(a.sample(), b.sample());
    }

    /// The tags keep a sent zero apart from the zeroed rate, at every fill.
    #[test]
    fn fs_binds_length() {
        for n in 0..9u64 {
            let mut a = FiatShamirState::new([1; 4], [0; 4]);
            let mut b = FiatShamirState::new([1; 4], [0; 4]);
            for k in 0..n {
                a.observe(f(k + 1));
                b.observe(f(k + 1));
            }
            b.observe(F192::ZERO);
            assert_ne!(a.sample(), b.sample(), "{n} scalars");
        }
    }

    /// A grind's nonce is the smallest that passes, checked one permutation at a time, and its permutation's output
    /// is the next challenge.
    #[test]
    fn grind_finds_the_smallest_nonce() {
        let mut fs = FiatShamirState::new([1, 2, 3, 4], [5, 6, 7, 8]);
        fs.observe(F192::new(9, 10, 11));
        for bits in [1, 5, 9, 12] {
            let mut ground = fs.clone();
            let nonce = ground.grind(bits).expect("a grind");
            let passes = |n: u64| {
                let mut probe = fs.clone();
                probe.absorb(F192::new(n, 0, 0), DS_POW_NONCE);
                primitives::hash::keccak_f(&mut probe.state);
                probe.state[3] & ((1 << bits) - 1) == 0
            };
            assert_eq!((0..=nonce).find(|&n| passes(n)), Some(nonce), "{bits} bits");
            let mut expected = fs.clone();
            expected.absorb(F192::new(nonce, 0, 0), DS_POW_NONCE);
            assert_eq!(
                ground.sample(),
                expected.duplex(),
                "the grind's permutation draws the next challenge"
            );
        }
        assert_eq!(fs.clone().grind(0), None);
    }
}
