// Part of this repository (added to the crate derived from leanVM c445e3d5's `pcs`). MIT OR Apache-2.0; see
// AGENTS.md. leanPCS's trees and transcript as the WHIR prover reads them (leanVM `5b22238c`): the transcript is
// `fiat_shamir_prover`'s (a git dependency, `fiat_shamir_prover::ProverState`), its Merkle openings that crate's
// `merkle::open`, the trees' hash `keccak256`'s batched SHAKE256 from a state (`primitives::hash`). Formerly in
// c445e3d5's `fiat_shamir` (its `merkle` and `lean_pcs`), removed.
//! The hash of the prover's Merkle trees ([`TreeHash`], leanPCS's SHAKE256-320: [`Shake320`]) and the transcript the
//! WHIR prover writes ([`WhirTranscript`]).

use primitives::field::{F64, F192};
use primitives::hash::STATE_LANES;
use fiat_shamir_prover::ProverState;

/// The hash of a Merkle tree: its digest, a leaf's (the hash of its words' bytes, little-endian) and a node's (the
/// hash of its two children's digests, left then right).
pub trait TreeHash: Send + Sync + 'static {
    type Digest: Copy + Send + Sync + Eq + core::fmt::Debug + AsRef<[u8]> + AsMut<[u8]> + 'static;
    /// The bytes of a digest.
    const BYTES: usize;
    /// The digest of zeros, a placeholder.
    const ZERO: Self::Digest;
    /// The hash of `data`.
    fn hash(data: &[u8]) -> Self::Digest;
    /// The hash of each `len`-byte input of `data`, continued from `state` (a zero prefix's sponge state,
    /// [`primitives::hash::zero_prefix_state`]), into `out`, [`Self::BYTES`] bytes each.
    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]);
    /// The hash of two children.
    fn pair(left: &Self::Digest, right: &Self::Digest) -> Self::Digest {
        Self::hash(&[left.as_ref(), right.as_ref()].concat())
    }
}

/// A SHAKE256-320 digest.
pub type Hash40 = [u8; 40];

/// leanPCS's trees (leanVM `5b22238c`, `lean_pcs_verifier`'s `hash.rs`): SHAKE256 read to 320 bits, 40-byte digests.
pub struct Shake320;

impl TreeHash for Shake320 {
    type Digest = Hash40;
    const BYTES: usize = 40;
    const ZERO: Hash40 = [0; 40];

    fn hash(data: &[u8]) -> Hash40 {
        let mut out = [0; 40];
        primitives::hash::shake256_hash_many(data, data.len(), &mut out, 40);
        out
    }

    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]) {
        primitives::hash::shake256_hash_many_from_state(data, len, state, out, 40);
    }
}

/// Node `i` of level `level` (the leaves level 0) of a tree laid out level by level: its `num_leaves` leaf digests,
/// then each level up to the root.
pub fn tree_nodes<D: Copy>(tree: &[D], num_leaves: usize) -> impl Fn(usize, usize) -> D + '_ {
    move |level, i| tree[2 * num_leaves - ((2 * num_leaves) >> level) + i]
}

/// The sibling positions of the leaves an opening of `positions` sends: those of the distinct positions whose
/// sibling is not opened too, ascending.
pub fn leaf_siblings(positions: &[usize]) -> Vec<usize> {
    let mut sorted = positions.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    sorted
        .iter()
        .map(|&p| p ^ 1)
        .filter(|s| sorted.binary_search(s).is_err())
        .collect()
}

/// What a WHIR prover reads and writes of its transcript: leanPCS's ([`ProverState`]: SHAKE256-320 trees, bytes):
/// each fold round's message before its challenge, a grind before a fold challenge, no introduction messages, the
/// last level's queries checked against its polynomial in the clear (leanVM `5b22238c`'s `verify_whir`).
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
    /// level 0; [`tree_nodes`] of a tree laid out level by level), `row(q)` the row at `q`.
    fn open(
        &mut self,
        num_leaves: usize,
        positions: &[usize],
        node: impl Fn(usize, usize) -> <Self::Tree as TreeHash>::Digest,
        row: impl Fn(usize) -> Vec<F64>,
    );
}

impl WhirTranscript for ProverState {
    type Tree = Shake320;

    fn sample(&mut self) -> F192 {
        ProverState::sample(self)
    }
    fn add_scalar(&mut self, x: F192) {
        ProverState::add_scalar(self, x);
    }
    /// A root travels as two scalars: its first three words, then its last two and a zero word (`lean_pcs_prover`'s
    /// `ShakeTree::add_root`).
    fn add_root(&mut self, root: &Hash40) {
        let w: [u64; 5] = std::array::from_fn(|i| u64::from_le_bytes(root[8 * i..8 * i + 8].try_into().unwrap()));
        self.add_scalars(&[F192::new(w[0], w[1], w[2]), F192::new(w[3], w[4], 0)]);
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
        let opening = fiat_shamir_prover::merkle::open(num_leaves, positions, node, |q| row(q).into_iter().map(|w| w.0));
        self.add_merkle_opening(opening);
    }
}
