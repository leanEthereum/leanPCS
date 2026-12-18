// Vendored from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/fiat_shamir/src/merkle.rs.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Added here: the hash of a tree as a trait ([`TreeHash`]: leanPCS's SHAKE256-320 and 40-byte digests, [`Shake320`]),
// and an opening in leanPCS's bytes ([`opening_bytes`]: the rows and the siblings of leanVM `c445e3d5`'s pruned paths,
// in the order leanVM `acec1409`'s transcript reads them from the back).
// Removed here: leanVM `c445e3d5`'s Keccak-256 trees and their proof format (`Hash`, `hash_leaf`, `hash_pair`,
// `hash_to_scalars`, `PrunedMerklePaths`).
//! Merkle openings carried by proofs.

use primitives::field::F64;
use primitives::hash::STATE_LANES;

/// The hash of a Merkle tree: its digest, a leaf's (the hash of its words' bytes, little-endian) and a node's (the
/// hash of its two children's digests, left then right). [Added here.]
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

/// leanPCS's trees (leanVM `acec1409`, `lean_pcs_verifier`'s `hash.rs`): SHAKE256 read to 320 bits, 40-byte digests.
pub struct Shake320;

impl TreeHash for Shake320 {
    type Digest = Hash40;
    const BYTES: usize = 40;
    const ZERO: Hash40 = [0; 40];

    fn hash(data: &[u8]) -> Hash40 {
        primitives::hash::shake256_320(data)
    }

    fn hash_many_from_state(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [u8]) {
        primitives::hash::shake256_320_many_from_state(data, len, state, out);
    }
}

/// The opening of `positions` (any order, repeats allowed) of `tree` (its `num_leaves` leaf digests, then each level
/// up to the root, [`tree_nodes`]), `row(q)` the row at `q`, in leanVM `acec1409`'s bytes:
/// the tokens a verifier reads from the back of the proof, a row (its words little-endian) at each distinct position
/// ascending, then each sibling no path gives, bottom level first, left to right, the last token first. [Added here.]
pub fn opening_bytes<D: Copy + AsRef<[u8]>>(
    tree: &[D],
    num_leaves: usize,
    positions: &[usize],
    row: impl Fn(usize) -> Vec<F64>,
) -> Vec<u8> {
    assert_eq!(tree.len(), 2 * num_leaves - 1);
    opening_bytes_of(num_leaves, positions, tree_nodes(tree, num_leaves), row)
}

/// Node `i` of level `level` (the leaves level 0) of a tree laid out level by level: its `num_leaves` leaf digests,
/// then each level up to the root.
pub fn tree_nodes<D: Copy>(tree: &[D], num_leaves: usize) -> impl Fn(usize, usize) -> D + '_ {
    move |level, i| tree[2 * num_leaves - ((2 * num_leaves) >> level) + i]
}

/// [`opening_bytes`] of a tree given by its nodes, `node(level, i)`. [Added here.]
pub fn opening_bytes_of<D: Copy + AsRef<[u8]>>(
    num_leaves: usize,
    positions: &[usize],
    node: impl Fn(usize, usize) -> D,
    row: impl Fn(usize) -> Vec<F64>,
) -> Vec<u8> {
    let (rows, siblings) = prune_nodes(num_leaves, positions, node, row);
    let mut tokens: Vec<Vec<u8>> = rows
        .iter()
        .map(|row| row.iter().flat_map(|w| w.0.to_le_bytes()).collect())
        .collect();
    tokens.extend(siblings.iter().map(|d| d.as_ref().to_vec()));
    tokens.into_iter().rev().flatten().collect()
}

/// The sibling positions of the leaves an opening of `positions` sends: those of the distinct positions whose
/// sibling is not opened too, ascending. [Added here.]
pub fn leaf_siblings(positions: &[usize]) -> Vec<usize> {
    let sorted = sorted_unique(positions);
    sorted
        .iter()
        .map(|&p| p ^ 1)
        .filter(|s| sorted.binary_search(s).is_err())
        .collect()
}

/// The rows at the distinct `positions`, ascending, and the siblings no path gives, bottom level first, left to right,
/// of a tree given by its nodes, `node(level, i)`.
fn prune_nodes<D: Copy>(
    num_leaves: usize,
    positions: &[usize],
    node: impl Fn(usize, usize) -> D,
    row: impl Fn(usize) -> Vec<F64>,
) -> (Vec<Vec<F64>>, Vec<D>) {
    assert!(num_leaves.is_power_of_two() && num_leaves > 0);
    let sorted = sorted_unique(positions);
    assert!(sorted.iter().all(|&p| p < num_leaves), "positions inside the tree");

    let mut sibling_hashes = Vec::new();
    let mut active = sorted.clone();
    let (mut level, mut level_len) = (0usize, num_leaves);
    while level_len > 1 {
        let mut next = Vec::with_capacity(active.len());
        let mut i = 0;
        while i < active.len() {
            let p = active[i];
            // Both children active: they fold into the same parent, so no
            // sibling is needed. Otherwise the sibling has to be sent.
            if i + 1 < active.len() && active[i + 1] == (p ^ 1) {
                i += 2;
            } else {
                sibling_hashes.push(node(level, p ^ 1));
                i += 1;
            }
            next.push(p >> 1);
        }
        // `next` stays sorted-unique: sibling pairs collapse to one parent,
        // and `p >> 1` is otherwise strictly increasing.
        active = next;
        level += 1;
        level_len >>= 1;
    }
    (sorted.iter().map(|&q| row(q)).collect(), sibling_hashes)
}

/// Query positions with duplicates removed, ascending: the order a phase stores
/// its rows in, and the order the octopus is built and checked against.
fn sorted_unique(queries: &[usize]) -> Vec<usize> {
    let mut unique = queries.to_vec();
    unique.sort_unstable();
    unique.dedup();
    unique
}
