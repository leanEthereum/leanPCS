// Part of this repository (added to the crate derived from leanVM c445e3d5's `pcs`). MIT OR Apache-2.0; see
// AGENTS.md. leanPCS's trees and transcript as the WHIR prover reads them (leanVM `10a632c8`): the transcript is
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

/// leanPCS's trees (leanVM `10a632c8`, `lean_pcs_verifier`'s `hash.rs`): SHAKE256 read to 320 bits, 40-byte digests.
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
/// then each level up to the root. A trimmed tree (`crate::merkle::set_trim_levels`: its levels `k ..` alone, read
/// off its length) has no node below level `k`. [Trimmed trees added here.]
pub fn tree_nodes<D: Copy>(tree: &[D], num_leaves: usize) -> impl Fn(usize, usize) -> D + '_ {
    let k = crate::merkle::trimmed_levels(tree.len(), num_leaves);
    let w = num_leaves >> k;
    move |level, i| {
        assert!(level >= k, "level {level} of a tree trimmed below level {k}");
        tree[2 * w - ((2 * w) >> (level - k)) + i]
    }
}

/// The nodes below level `k` of the blocks of `2^k` leaves an opening of a trimmed tree reads, climbed from their
/// leaf digests. [Added here.]
pub struct LowNodes<D> {
    k: usize,
    /// The blocks, ascending.
    blocks: Vec<usize>,
    /// Each block's levels `0 .. k`, `2^(k+1) - 2` nodes: its `2^k` leaf digests, then each level up.
    nodes: Vec<D>,
}

impl<D: Copy> LowNodes<D> {
    /// The positions of every leaf of the blocks of `2^k` leaves holding `positions`, ascending.
    pub fn leaves_of(positions: &[usize], k: usize) -> Vec<usize> {
        let mut blocks: Vec<usize> = positions.iter().map(|&q| q >> k).collect();
        blocks.sort_unstable();
        blocks.dedup();
        blocks.iter().flat_map(|&b| (b << k)..((b + 1) << k)).collect()
    }

    /// From the leaf digests of [`Self::leaves_of`]'s positions, in that order, and the hash of two children.
    pub fn new(k: usize, leaves: &[usize], digests: &[D], pair: impl Fn(&D, &D) -> D) -> Self {
        assert!(k >= 1 && leaves.len() == digests.len() && leaves.len().is_multiple_of(1 << k));
        let per = (2usize << k) - 2;
        let blocks: Vec<usize> = leaves.iter().step_by(1 << k).map(|&q| q >> k).collect();
        let mut nodes = Vec::with_capacity(blocks.len() * per);
        for (b, leaf) in digests.chunks_exact(1 << k).enumerate() {
            debug_assert!((0..1 << k).all(|j| leaves[(b << k) + j] == (blocks[b] << k) + j), "whole blocks");
            let at = nodes.len();
            nodes.extend_from_slice(leaf);
            let (mut start, mut width) = (at, 1usize << k);
            while width > 2 {
                for j in 0..width / 2 {
                    let parent = pair(&nodes[start + 2 * j], &nodes[start + 2 * j + 1]);
                    nodes.push(parent);
                }
                (start, width) = (start + width, width / 2);
            }
        }
        Self { k, blocks, nodes }
    }

    /// Node `i` of `level < k`.
    pub fn node(&self, level: usize, i: usize) -> D {
        assert!(level < self.k);
        let b = self.blocks.binary_search(&(i >> (self.k - level))).expect("a node of an opened block");
        let start = (2usize << self.k) - ((2usize << self.k) >> level);
        self.nodes[b * ((2usize << self.k) - 2) + start + (i & ((1 << (self.k - level)) - 1))]
    }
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
/// last level's queries checked against its polynomial in the clear (leanVM `10a632c8`'s `verify_whir`).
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
    /// leanPCS's grind tries the nonces below `fiat_shamir_prover::GRIND_TRIES` (2^25): at our windows (at most 17
    /// bits) all of them miss with negligible probability.
    fn grind(&mut self, bits: u32) {
        ProverState::grind(self, bits).expect("a nonce below GRIND_TRIES passes the grind");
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
