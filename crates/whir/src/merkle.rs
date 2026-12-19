// Derived from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/pcs/src/merkle.rs.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Changed here: the tree's hash is a parameter (`MerkleBuilder<H: TreeHash>`): leanPCS's SHAKE256-320 and 40-byte
// digests (leanVM `5544ac75`), built as leanVM `c445e3d5` builds its Keccak-256 trees, which are removed with
// `merkle_tree` (a tree of byte leaves); the tests build SHAKE256-320 trees.
//! Binary Merkle tree of SHAKE256-320 ([`TreeHash`]), built in cache-resident subtree blocks.
//!
//! The committer's half. What a proof carries is `fiat_shamir_prover::merkle::open`'s ([`crate::transcript`]).
//!
//! Layout for `n = 2^k` leaves, level `j` counted from the leaves:
//!
//! ```text
//!     tree[0 .. n]                  level 0, the leaf digests
//!     tree[n .. 3n/2]               level 1
//!     ...
//!     tree[2n - 2]                  the root
//! ```
//!
//! A node depends only on the aligned run of leaves below it.
//!
//! So one task hashes a block of leaves and climbs its subtree while the digests are in L1.
//!
//! The encoder hands blocks over as it finishes them, so leaves are hashed while the rows are in L2.
//!
//! Above the blocks, the last block to finish a unit of nodes climbs it, so no pass waits on a barrier.

use std::mem::MaybeUninit;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub use crate::transcript::{Hash40, Shake320, TreeHash};
use parallel::SendPtr;
use primitives::field::F64;
use primitives::hash::{RATE, STATE_LANES, lanes, zero_prefix_state};

/// Nodes one climb takes at most: 32 KiB of digests, which stay in L1.
const UNIT: usize = 1 << 10;

/// Staging tile for leaves whose zero padding does not end on a block boundary.
const STAGE_TILE_BYTES: usize = 16 << 10;

/// A Merkle tree filled one aligned block of leaves at a time, from any thread.
///
/// Leaf `i` is `zeros(leaf_words - row_words) ‖ row_i`.
///
/// Blocks must all have the same power-of-two size, and together cover every leaf once.
pub struct MerkleBuilder<H: TreeHash = Shake320> {
    nodes: Nodes<H>,
    leaves: LeafHasher<H>,
    progress: Progress,
    /// Whether the leaf digests are written into the tree: not inside [`without_leaves`], whose trees leave their
    /// level 0 zero (and its pages never touched), each block's leaf digests hashed in scratch and climbed from there.
    keep_leaves: bool,
    /// The levels below the stored ones ([`set_trim_levels`]): `0`, or the tree holds its levels `trim ..` alone, each
    /// block's lower levels climbed in scratch.
    trim: usize,
    /// A trimmed tree's blocks of fewer than `2^trim` leaves (an encode's blocks may be as small as one row): each
    /// block's root, until the last of its level-`trim` node's arrives. Made by the first such block. [Added here.]
    small: OnceLock<SmallBlocks<H>>,
}

/// The roots of a trimmed tree's blocks smaller than its stored levels' subtree, and how many of each level-`trim`
/// node have arrived. [Added here.]
struct SmallBlocks<H: TreeHash> {
    /// One digest per block, on the blocks' level `log2(block)`: written once each, at disjoint indices, through
    /// `base` (the vector only owns them).
    _roots: Vec<MaybeUninit<H::Digest>>,
    base: SendPtr<MaybeUninit<H::Digest>>,
    /// Per level-`trim` node, the blocks below it that arrived.
    arrived: Box<[AtomicUsize]>,
}

impl<H: TreeHash> SmallBlocks<H> {
    fn new(blocks: usize, nodes: usize) -> Self {
        let mut roots = Vec::with_capacity(blocks);
        // SAFETY: `MaybeUninit` needs no initialization.
        unsafe { roots.set_len(blocks) };
        let base = SendPtr(roots.as_mut_ptr());
        Self {
            _roots: roots,
            base,
            arrived: (0..nodes).map(|_| AtomicUsize::new(0)).collect(),
        }
    }
}

/// Levels a trimmed tree leaves out ([`set_trim_levels`]), 0 for none. [Added here.]
static TRIM_LEVELS: AtomicUsize = AtomicUsize::new(0);

/// Trees of fewer leaves than this are never trimmed: their memory is small, and their blocks may be smaller than a
/// trimmed subtree.
const TRIM_FROM_LEAVES: usize = 1 << 14;

/// From now on (process-wide), the trees built [`without_leaves`] and the openings' deeper trees
/// ([`MerkleBuilder::trimmed`]) of at least `2^14` leaves store their levels `k ..` alone: a tree's levels below `k`
/// (its leaf digests and `k - 1` levels above) are `1 - 2^-k` of its memory, and an opening makes the `2^k` leaves of
/// each block it opens again (their rows encoded again, or read from a kept codeword) and climbs them
/// (`whir::whir`'s low nodes). The roots, and so every proof, are the same. `0` (the default) for whole trees.
/// [Added here.]
pub fn set_trim_levels(k: usize) {
    TRIM_LEVELS.store(k, Ordering::Relaxed);
}

#[cfg(test)]
thread_local! {
    /// In tests, the trim of the trees this thread starts building, in place of the process-wide knob, so that a test
    /// of trimmed trees does not trim the trees of the tests running beside it.
    static TEST_TRIM: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// The levels a tree of `num_leaves` leaves built now leaves out.
fn trim_for(num_leaves: usize) -> usize {
    #[cfg(test)]
    let k = TEST_TRIM.get().unwrap_or_else(|| TRIM_LEVELS.load(Ordering::Relaxed));
    #[cfg(not(test))]
    let k = TRIM_LEVELS.load(Ordering::Relaxed);
    if k == 0 || num_leaves < TRIM_FROM_LEAVES {
        0
    } else {
        k.min(num_leaves.ilog2() as usize)
    }
}

/// The levels a tree of `num_leaves` leaves stored as `len` nodes leaves out: `0` for a whole tree (`2 num_leaves -
/// 1` nodes), `k` for a tree of its levels `k ..` alone (`2 (num_leaves >> k) - 1`). [Added here.]
pub fn trimmed_levels(len: usize, num_leaves: usize) -> usize {
    let stored = len.div_ceil(2);
    assert!(
        stored >= 1 && num_leaves.is_multiple_of(stored) && (num_leaves / stored).is_power_of_two(),
        "a tree of {num_leaves} leaves, whole or trimmed, not {len} nodes"
    );
    (num_leaves / stored).ilog2() as usize
}

thread_local! {
    /// Set by [`without_leaves`] on the thread that makes the builders. [Added here.]
    static WITHOUT_LEAVES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with the trees this thread starts building (by [`MerkleBuilder::new`]) leaving their leaf digests out:
/// their level 0 zero, never written, for a commitment that releases its leaf digests anyway (`pcs_claim`'s,
/// whose openings hash the rows of the leaves they send). The other levels, the root, and so every proof, are the
/// same. A tree's leaf level is a third of its memory (`T`'s: 320 MiB of 960). [Added here.]
pub fn without_leaves<R>(f: impl FnOnce() -> R) -> R {
    /// Restores the flag when `f` returns or unwinds.
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            WITHOUT_LEAVES.set(self.0);
        }
    }
    let _restore = Restore(WITHOUT_LEAVES.replace(true));
    f()
}

impl<H: TreeHash> MerkleBuilder<H> {
    /// An empty tree of `num_leaves` leaves of `leaf_words`, each committing `row_words`.
    pub fn new(num_leaves: usize, row_words: usize, leaf_words: usize) -> Self {
        Self::with_bytes(num_leaves, 8 * row_words, 8 * leaf_words)
    }

    fn with_bytes(num_leaves: usize, row_bytes: usize, leaf_bytes: usize) -> Self {
        assert!(num_leaves.is_power_of_two(), "num_leaves must be power of 2");
        let keep_leaves = num_leaves < 2 || !WITHOUT_LEAVES.get();
        let trim = if keep_leaves { 0 } else { trim_for(num_leaves) };
        Self {
            nodes: Nodes::new(num_leaves, !keep_leaves && trim == 0, trim),
            leaves: LeafHasher::new(row_bytes, leaf_bytes),
            progress: Progress::new(num_leaves),
            keep_leaves: keep_leaves && trim == 0,
            trim,
            small: OnceLock::new(),
        }
    }

    /// [`Self::new`], its levels below [`set_trim_levels`]'s left out (a tree of at least `2^14` leaves): for a tree
    /// whose openings make the leaves of the blocks they open again. [Added here.]
    pub fn trimmed(num_leaves: usize, row_words: usize, leaf_words: usize) -> Self {
        let trim = trim_for(num_leaves);
        if trim == 0 {
            return Self::new(num_leaves, row_words, leaf_words);
        }
        assert!(num_leaves.is_power_of_two(), "num_leaves must be power of 2");
        Self {
            nodes: Nodes::new(num_leaves, false, trim),
            leaves: LeafHasher::new(8 * row_words, 8 * leaf_words),
            progress: Progress::new(num_leaves),
            keep_leaves: false,
            trim,
            small: OnceLock::new(),
        }
    }

    /// Hash the leaves `first_leaf ..` of the rows in `rows`, and climb their subtree.
    ///
    /// # Panics
    ///
    /// Panics unless the block is aligned, sized like every other, and new.
    pub fn absorb(&self, first_leaf: usize, rows: &[F64]) {
        self.absorb_bytes(first_leaf, words_as_bytes(rows));
    }

    fn absorb_bytes(&self, first_leaf: usize, rows: &[u8]) {
        let n = rows.len() / self.leaves.row_bytes();
        assert_eq!(rows.len(), n * self.leaves.row_bytes(), "whole rows");
        self.progress.claim(first_leaf, n);
        if self.trim > 0 {
            let t = self.trim;
            // The leaf digests and the levels below `t` in scratch, level `t` in the tree, and the climb from there.
            let mut leaves: Vec<MaybeUninit<H::Digest>> = Vec::with_capacity(n);
            // SAFETY: plain digests, every one written by the hash before the climb reads it.
            unsafe { leaves.set_len(n) };
            self.leaves.hash(rows, &mut leaves);
            let j = n.ilog2() as usize;
            if j >= t {
                // SAFETY: the claim makes these nodes, and their subtree up to the unit, ours alone.
                let out = unsafe { self.nodes.level_mut(t, first_leaf >> t, n >> t) };
                climb_in_scratch::<H>(leaves, t, out);
                // SAFETY: level `t` of the block is written, and the claim makes it ours alone.
                unsafe { self.complete(t, first_leaf >> t, n >> t) };
                return;
            }
            // A block below one stored node: its root kept until the node's other `2^(t - j) - 1` blocks arrive.
            let small = self
                .small
                .get_or_init(|| SmallBlocks::new(self.nodes.width(j), self.nodes.width(t)));
            let (block, node) = (first_leaf >> j, first_leaf >> t);
            // SAFETY: the claim makes this block's root ours alone.
            let root = unsafe { small.base.slice(block, 1) };
            climb_in_scratch::<H>(leaves, j, root);
            // AcqRel: the last arrival sees every root the others wrote.
            if small.arrived[node].fetch_add(1, Ordering::AcqRel) + 1 == 1 << (t - j) {
                let first = node << (t - j);
                // SAFETY: every root below the node is written, and only its last arrival reads them.
                let roots = unsafe { small.base.slice(first, 1 << (t - j)) }.to_vec();
                // SAFETY: the node is written once, by its last arrival.
                climb_in_scratch::<H>(roots, t - j, unsafe { self.nodes.level_mut(t, node, 1) });
                // SAFETY: the node is written, and only its last arrival gets here.
                unsafe { self.complete(t, node, 1) };
            }
            return;
        }
        if !self.keep_leaves && n >= 2 {
            // The leaf digests in scratch, their parents in the tree, and the climb from there.
            let mut scratch: Vec<MaybeUninit<H::Digest>> = Vec::with_capacity(n);
            // SAFETY: plain digests, every one written by the hash before the climb reads it.
            unsafe { scratch.set_len(n) };
            self.leaves.hash(rows, &mut scratch);
            // SAFETY: the claim makes these leaves' parents, and their subtree up to the unit, ours alone.
            unsafe {
                let parents = self.nodes.level_mut(1, first_leaf / 2, n / 2);
                H::hash_many_from_state(
                    digests_as_bytes::<H>(&mut scratch),
                    2 * H::BYTES,
                    &[0; STATE_LANES],
                    digests_as_bytes::<H>(parents),
                );
                self.complete(1, first_leaf / 2, n / 2);
            }
            return;
        }
        // SAFETY: the claim makes these leaves, and their subtree up to the unit, ours alone.
        unsafe {
            self.leaves.hash(rows, self.nodes.level_mut(0, first_leaf, n));
            self.complete(0, first_leaf, n);
        }
    }

    /// Climb `n` finished nodes of `level` from node `first`, then hand them to their unit.
    ///
    /// The unit's last arrival climbs the unit in turn, up to the root.
    ///
    /// # Safety
    ///
    /// The nodes are initialized, and no other caller holds them.
    unsafe fn complete(&self, level: usize, first: usize, n: usize) {
        if n == self.nodes.width(level) {
            // SAFETY: forwarded, and the whole level climbs to the root.
            return unsafe { self.nodes.climb(level, 0, n, n.ilog2() as usize) };
        }
        // Climb while every level still fills whole batches.
        let height = (n / lanes()).max(1).ilog2() as usize;
        // SAFETY: forwarded.
        unsafe { self.nodes.climb(level, first, n, height) };
        let (level, first, n) = (level + height, first >> height, n >> height);

        let unit = UNIT.min(self.nodes.width(level));
        if self.progress.arrive(level, first / unit, n, unit) {
            // SAFETY: every node of the unit is written, and only its last arrival gets here.
            unsafe { self.complete(level, first - first % unit, unit) };
        }
    }

    /// Absorb all rows, in parallel blocks.
    #[cfg(test)]
    fn absorb_all(&self, data: &[u8]) {
        let num_leaves = self.nodes.width(0);
        assert_eq!(data.len(), num_leaves * self.leaves.row_bytes(), "one row per leaf");
        // Enough blocks for every worker, each at most one unit.
        let log_tasks = (4 * parallel::num_threads()).next_power_of_two().ilog2();
        let log_block = num_leaves.ilog2().saturating_sub(log_tasks).min(UNIT.ilog2());
        let block_bytes = self.leaves.row_bytes() << log_block;
        parallel::for_each(num_leaves >> log_block, |b| {
            self.absorb_bytes(b << log_block, &data[b * block_bytes..][..block_bytes]);
        });
    }

    /// The finished tree.
    ///
    /// # Panics
    ///
    /// Panics unless every leaf was absorbed.
    pub fn finish(self) -> Vec<H::Digest> {
        assert!(self.progress.all_claimed(), "every leaf absorbed");
        // SAFETY: every block was absorbed once, and the last arrivals climbed every level above.
        unsafe { self.nodes.assume_init() }
    }
}

/// The flat tree, written at disjoint nodes by concurrent climbs: its levels `trim ..` (all of them for `trim` 0).
struct Nodes<H: TreeHash> {
    tree: Vec<MaybeUninit<H::Digest>>,
    base: SendPtr<MaybeUninit<H::Digest>>,
    num_leaves: usize,
    trim: usize,
}

impl<H: TreeHash> Nodes<H> {
    /// The tree's storage, `zeroed` for a tree whose leaf level is left unwritten ([`without_leaves`]): zero
    /// digests, on fresh or purged pages the allocator hands without writing them. [Zeroed here.]
    fn new(num_leaves: usize, zeroed: bool, trim: usize) -> Self {
        let stored = 2 * (num_leaves >> trim) - 1;
        let mut tree: Vec<MaybeUninit<H::Digest>> = match zeroed {
            true => Box::<[H::Digest]>::new_zeroed_slice(stored).into_vec(),
            false => Box::new_uninit_slice(stored).into_vec(),
        };
        let base = SendPtr(tree.as_mut_ptr());
        Self {
            tree,
            base,
            num_leaves,
            trim,
        }
    }

    /// Nodes on `level`.
    fn width(&self, level: usize) -> usize {
        self.num_leaves >> level
    }

    /// Index of `level`'s first node.
    fn start(&self, level: usize) -> usize {
        debug_assert!(level >= self.trim, "a stored level");
        let w = self.num_leaves >> self.trim;
        2 * w - ((2 * w) >> (level - self.trim))
    }

    /// Nodes `first .. first + n` of `level`.
    ///
    /// # Safety
    ///
    /// No other live slice overlaps them.
    #[allow(clippy::mut_from_ref)]
    unsafe fn level_mut(&self, level: usize, first: usize, n: usize) -> &mut [MaybeUninit<H::Digest>] {
        debug_assert!(first + n <= self.width(level));
        // SAFETY: in bounds, and exclusive by the caller.
        unsafe { self.base.slice(self.start(level) + first, n) }
    }

    /// Hash `n` nodes of `level`, from node `first`, `height` levels up.
    ///
    /// # Safety
    ///
    /// The nodes are initialized, and nothing else touches their subtree.
    unsafe fn climb(&self, level: usize, first: usize, n: usize, height: usize) {
        let (mut first, mut n) = (first, n);
        for j in level..level + height {
            // SAFETY: level `j` of the subtree is initialized, and level `j + 1` is ours to write.
            let (children, parents) = unsafe { (self.level_mut(j, first, n), self.level_mut(j + 1, first / 2, n / 2)) };
            H::hash_many_from_state(
                digests_as_bytes::<H>(children),
                2 * H::BYTES,
                &[0; STATE_LANES],
                digests_as_bytes::<H>(parents),
            );
            (first, n) = (first / 2, n / 2);
        }
    }

    /// # Safety
    ///
    /// Every node is written.
    unsafe fn assume_init(self) -> Vec<H::Digest> {
        // SAFETY: forwarded.
        unsafe { self.tree.into_boxed_slice().assume_init() }.into_vec()
    }
}

/// Which blocks arrived, and how many nodes of each unit above them are finished.
struct Progress {
    /// One flag per block, sized by the first block to arrive.
    blocks: OnceLock<Box<[AtomicBool]>>,
    /// Per level, one counter per unit.
    units: Box<[Box<[AtomicUsize]>]>,
    num_leaves: usize,
}

impl Progress {
    fn new(num_leaves: usize) -> Self {
        let counters = |width: usize| (0..width.div_ceil(UNIT)).map(|_| AtomicUsize::new(0)).collect();
        Self {
            blocks: OnceLock::new(),
            units: (0..=num_leaves.ilog2()).map(|j| counters(num_leaves >> j)).collect(),
            num_leaves,
        }
    }

    /// Claim the block of `n` leaves at `first`.
    ///
    /// # Panics
    ///
    /// Panics unless the block is aligned, sized like every other, and new.
    fn claim(&self, first: usize, n: usize) {
        assert!(
            n.is_power_of_two() && first.is_multiple_of(n),
            "an aligned power-of-two block"
        );
        assert!(first + n <= self.num_leaves, "the block is inside the tree");
        let count = self.num_leaves / n;
        let blocks = self
            .blocks
            .get_or_init(|| (0..count).map(|_| AtomicBool::new(false)).collect());
        assert_eq!(blocks.len(), count, "blocks of one size");
        assert!(
            !blocks[first / n].swap(true, Ordering::AcqRel),
            "a block absorbed twice"
        );
    }

    /// Count `n` more finished nodes of unit `u` on `level`, true for the unit's last arrival.
    ///
    /// AcqRel: the last arrival sees every node the others wrote.
    fn arrive(&self, level: usize, u: usize, n: usize, unit: usize) -> bool {
        self.units[level][u].fetch_add(n, Ordering::AcqRel) + n == unit
    }

    fn all_claimed(&self) -> bool {
        self.blocks
            .get()
            .is_some_and(|b| b.iter().all(|f| f.load(Ordering::Acquire)))
    }
}

/// How rows become leaf digests, chosen once from the leaf shape.
///
/// Whole blocks of leading zeros are one sponge state, absorbed once for every leaf.
enum LeafHasher<H: TreeHash> {
    /// Past the shared prefix, each row is its own image.
    Direct {
        row_bytes: usize,
        state: [u64; STATE_LANES],
        hash: std::marker::PhantomData<H>,
    },
    /// The rest of the padding does not fill a block, so rows are zero-extended in a tile first.
    Staged {
        row_bytes: usize,
        image: usize,
        state: [u64; STATE_LANES],
        hash: std::marker::PhantomData<H>,
    },
}

impl<H: TreeHash> LeafHasher<H> {
    fn new(row_bytes: usize, leaf_bytes: usize) -> Self {
        assert!(0 < row_bytes && row_bytes <= leaf_bytes, "a leaf holds its row");
        let zero_blocks = (leaf_bytes - row_bytes) / RATE;
        let state = zero_prefix_state(zero_blocks);
        let image = leaf_bytes - zero_blocks * RATE;
        let hash = std::marker::PhantomData;
        if image == row_bytes {
            Self::Direct { row_bytes, state, hash }
        } else {
            assert!(image <= STAGE_TILE_BYTES, "a padded leaf fits the tile");
            Self::Staged {
                row_bytes,
                image,
                state,
                hash,
            }
        }
    }

    fn row_bytes(&self) -> usize {
        match *self {
            Self::Direct { row_bytes, .. } | Self::Staged { row_bytes, .. } => row_bytes,
        }
    }

    /// Hash one leaf per row into `out`.
    fn hash(&self, rows: &[u8], out: &mut [MaybeUninit<H::Digest>]) {
        match *self {
            Self::Direct { row_bytes, state, .. } => {
                H::hash_many_from_state(rows, row_bytes, &state, digests_as_bytes::<H>(out));
            }
            Self::Staged {
                row_bytes,
                image,
                state,
                ..
            } => {
                // Whole batches per tile.
                let per_tile = STAGE_TILE_BYTES / image;
                let per_tile = if per_tile >= lanes() {
                    per_tile / lanes() * lanes()
                } else {
                    per_tile
                };
                let mut tile = Tile::new();
                for (out, rows) in out.chunks_mut(per_tile).zip(rows.chunks(per_tile * row_bytes)) {
                    let images = tile.extend(rows, row_bytes, image);
                    H::hash_many_from_state(images, image, &state, digests_as_bytes::<H>(out));
                }
            }
        }
    }
}

/// A zeroed staging buffer.
struct Tile([u64; STAGE_TILE_BYTES / 8]);

impl Tile {
    fn new() -> Self {
        Self([0; STAGE_TILE_BYTES / 8])
    }

    /// Lay each `row_bytes` row at the end of its own `image`-byte slot, and return the slots.
    ///
    /// The bytes before each row are never written, so they stay zero.
    fn extend(&mut self, rows: &[u8], row_bytes: usize, image: usize) -> &[u8] {
        // SAFETY: any byte pattern is a u64.
        let tile: &mut [u8] = unsafe { std::slice::from_raw_parts_mut(self.0.as_mut_ptr().cast(), STAGE_TILE_BYTES) };
        let n = rows.len() / row_bytes;
        for (slot, row) in tile.chunks_exact_mut(image).zip(rows.chunks_exact(row_bytes)) {
            slot[image - row_bytes..].copy_from_slice(row);
        }
        &tile[..n * image]
    }
}

/// Climb `nodes` (initialized) `height` levels in scratch, the last level written into `out` (`nodes.len() >>
/// height` digests; for `height` 0, `nodes` copied). [Added here.]
fn climb_in_scratch<H: TreeHash>(
    mut nodes: Vec<MaybeUninit<H::Digest>>,
    height: usize,
    out: &mut [MaybeUninit<H::Digest>],
) {
    assert_eq!(out.len(), nodes.len() >> height, "the climb's last level");
    if height == 0 {
        out.copy_from_slice(&nodes);
        return;
    }
    for j in 1..=height {
        let width = nodes.len() >> 1;
        let mut up: Vec<MaybeUninit<H::Digest>> = Vec::new();
        let dst: &mut [MaybeUninit<H::Digest>] = if j == height {
            &mut *out
        } else {
            up.reserve_exact(width);
            // SAFETY: plain digests, every one written below.
            unsafe { up.set_len(width) };
            &mut up
        };
        H::hash_many_from_state(
            digests_as_bytes::<H>(&mut nodes),
            2 * H::BYTES,
            &[0; STATE_LANES],
            digests_as_bytes::<H>(dst),
        );
        nodes = up;
    }
}

fn words_as_bytes(words: &[F64]) -> &[u8] {
    // SAFETY: F64 is repr(transparent) over u64, so on this LE target the slice is its words' byte image.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast(), std::mem::size_of_val(words)) }
}

fn digests_as_bytes<H: TreeHash>(out: &mut [MaybeUninit<H::Digest>]) -> &mut [u8] {
    const { assert!(std::mem::align_of::<H::Digest>() == 1) };
    assert_eq!(std::mem::size_of::<H::Digest>(), H::BYTES, "a digest is its bytes");
    // SAFETY: a digest is `H::BYTES` bytes with no padding (a byte array), and the hasher only writes.
    unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len() * H::BYTES) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The tree over `num_leaves` equal byte leaves. [leanVM's `merkle_tree`, here on SHAKE256-320.]
    fn merkle_tree(data: &[u8], num_leaves: usize) -> Vec<Hash40> {
        let leaf_bytes = data.len() / num_leaves;
        let builder = MerkleBuilder::<Shake320>::with_bytes(num_leaves, leaf_bytes, leaf_bytes);
        builder.absorb_all(data);
        builder.finish()
    }

    /// The tree over `num_leaves` rows of `row_words`, each hashed as `zeros(leaf_words - row_words) ‖ row`.
    fn merkle_tree_padded_rows(data: &[F64], num_leaves: usize, row_words: usize, leaf_words: usize) -> Vec<Hash40> {
        assert_eq!(data.len(), row_words * num_leaves);
        let builder = MerkleBuilder::<Shake320>::new(num_leaves, row_words, leaf_words);
        builder.absorb_all(words_as_bytes(data));
        builder.finish()
    }

    /// Per-leaf reference for the tree.
    fn merkle_tree_sequential(leaves: impl Iterator<Item = Hash40>, num_leaves: usize) -> Vec<Hash40> {
        let mut tree: Vec<Hash40> = leaves.collect();
        assert_eq!(tree.len(), num_leaves);
        let (mut start, mut len) = (0, num_leaves);
        while len > 1 {
            for i in 0..len / 2 {
                tree.push(Shake320::pair(&tree[start + 2 * i], &tree[start + 2 * i + 1]));
            }
            (start, len) = (start + len, len / 2);
        }
        tree
    }

    #[test]
    fn byte_tree_matches_sequential() {
        // Leaf sizes on both sides of a block, whole blocks or not.
        //
        // Leaf counts cross the batch, the block, and the parallel top.
        for (num_leaves, leaf_size) in [
            (1usize, 32usize),
            (2, 48),
            (8, 32),
            (32, 64),
            (64, 128),
            (64, 136),
            (64, 272),
            (256, 192),
            (64, 256),
            (4096, 384),
            (4096, 512),
            (64, 1024),
            (8192, 16),
            (1 << 17, 64),
        ] {
            let data: Vec<u8> = (0..num_leaves * leaf_size)
                .map(|i| (i.wrapping_mul(131) ^ 0x5a) as u8)
                .collect();
            let want = merkle_tree_sequential(data.chunks(leaf_size).map(Shake320::hash), num_leaves);
            assert_eq!(
                &merkle_tree(&data, num_leaves)[..],
                &want[..],
                "num_leaves={num_leaves} leaf_size={leaf_size}"
            );
        }
    }

    #[test]
    fn padded_rows_tree_matches_full_width() {
        // Invariant: each leaf hashes as its zero-extended row, however the prefix splits.
        for (num_leaves, row_words, leaf_words) in [
            // Nothing to pad.
            (8usize, 64usize, 64usize),
            (1024, 8, 8),
            // A shared prefix plus a partial block, staged.
            (2048, 37, 64),
            (256, 27, 64),
            (64, 1, 64),
            // A prefix of whole blocks: the rows are hashed where they lie.
            (256, 30, 64),
            (1 << 14, 47, 64),
            // A prefix shorter than one block: nothing shared, still staged.
            (32, 5, 8),
            (256, 61, 64),
            // Leaves that are not a whole number of blocks.
            (16, 3, 5),
            (64, 7, 40),
        ] {
            let data: Vec<F64> = (0..row_words * num_leaves)
                .map(|i| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15) as u64 | 1))
                .collect();
            let want = merkle_tree_sequential(
                data.chunks(row_words).map(|row| {
                    let mut image = vec![0u8; 8 * (leaf_words - row_words)];
                    image.extend_from_slice(words_as_bytes(row));
                    Shake320::hash(&image)
                }),
                num_leaves,
            );
            assert_eq!(
                &merkle_tree_padded_rows(&data, num_leaves, row_words, leaf_words)[..],
                &want[..],
                "num_leaves={num_leaves} row_words={row_words} leaf_words={leaf_words}"
            );
        }
    }

    /// [Added here.] With SHAKE256-320, each leaf hashes as its zero-extended row and each node as its two 40-byte
    /// children, as `lean_pcs_verifier` reads them.
    #[test]
    fn shake_tree_matches_the_sequential_one() {
        for (num_leaves, row_words, leaf_words) in
            [(8usize, 64usize, 64usize), (256, 27, 64), (1 << 12, 48, 48), (64, 3, 5)]
        {
            let data: Vec<F64> = (0..row_words * num_leaves)
                .map(|i| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15) as u64 | 1))
                .collect();
            let mut tree: Vec<[u8; 40]> = data
                .chunks(row_words)
                .map(|row| {
                    let mut image = vec![0u8; 8 * (leaf_words - row_words)];
                    image.extend_from_slice(words_as_bytes(row));
                    Shake320::hash(&image)
                })
                .collect();
            let (mut start, mut len) = (0, num_leaves);
            while len > 1 {
                for i in 0..len / 2 {
                    tree.push(Shake320::pair(&tree[start + 2 * i], &tree[start + 2 * i + 1]));
                }
                (start, len) = (start + len, len / 2);
            }
            let builder = MerkleBuilder::<Shake320>::new(num_leaves, row_words, leaf_words);
            builder.absorb_all(words_as_bytes(&data));
            assert_eq!(
                builder.finish(),
                tree,
                "num_leaves={num_leaves} row_words={row_words} leaf_words={leaf_words}"
            );
        }
    }

    #[test]
    fn blocks_of_any_size_build_one_tree() {
        // Invariant: the tree does not depend on the block size the encoder picks.
        let (num_leaves, row_words) = (1usize << 12, 6usize);
        let data: Vec<F64> = (0..row_words * num_leaves).map(|i| F64(i as u64 * 7 + 1)).collect();
        let want = merkle_tree_padded_rows(&data, num_leaves, row_words, row_words);
        for log_block in [0usize, 3, 5, 6, 9, 12] {
            let builder = MerkleBuilder::<Shake320>::new(num_leaves, row_words, row_words);
            // Blocks arrive out of order, as the encoder's tasks finish.
            for b in (0..num_leaves >> log_block).rev() {
                let rows = row_words << log_block;
                builder.absorb(b << log_block, &data[b * rows..][..rows]);
            }
            assert_eq!(&builder.finish()[..], &want[..], "log_block={log_block}");
        }
    }

    /// A tree built [`without_leaves`] is the tree but for its leaf level, left zero. [Added here.]
    #[test]
    fn a_tree_without_leaves_is_the_tree_above_them() {
        for (num_leaves, block) in [(1usize << 12, 1usize << 5), (1 << 10, 2), (8, 8), (2, 2)] {
            let data: Vec<F64> = (0..num_leaves as u64 * 8)
                .map(|i| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15)))
                .collect();
            let build = || {
                let builder = MerkleBuilder::<Shake320>::new(num_leaves, 8, 8);
                parallel::for_each(num_leaves / block, |b| {
                    builder.absorb(b * block, &data[b * block * 8..][..block * 8])
                });
                builder.finish()
            };
            let (whole, lean) = (build(), without_leaves(build));
            assert_eq!(
                whole[num_leaves..],
                lean[num_leaves..],
                "{num_leaves} leaves, blocks of {block}"
            );
            assert!(
                lean[..num_leaves].iter().all(|d| *d == [0u8; 40]),
                "the leaf level zero"
            );
        }
    }

    /// A trimmed tree ([`set_trim_levels`]) is the tree's levels from `k` on, and [`crate::transcript::LowNodes`]
    /// climbs the levels below from the leaf digests. [Added here.]
    #[test]
    fn a_trimmed_tree_is_the_tree_from_its_stored_levels() {
        let num_leaves = 1usize << 15;
        let data: Vec<F64> = (0..num_leaves as u64 * 8)
            .map(|i| F64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15)))
            .collect();
        // Blocks above and below the stored levels' subtree (down to one leaf a block).
        let build = |trimmed: bool, block: usize| {
            let builder = if trimmed {
                MerkleBuilder::<Shake320>::trimmed(num_leaves, 8, 8)
            } else {
                MerkleBuilder::<Shake320>::new(num_leaves, 8, 8)
            };
            parallel::for_each(num_leaves / block, |b| {
                builder.absorb(b * block, &data[b * block * 8..][..block * 8])
            });
            builder.finish()
        };
        let whole = build(false, 1 << 6);
        for (k, block) in [(1usize, 64usize), (3, 64), (4, 64), (6, 64), (4, 1), (6, 4), (8, 64), (8, 2)] {
            // This thread's trim (`TEST_TRIM`), not the process-wide knob that the tests beside this one read.
            TEST_TRIM.set(Some(k));
            let lean = build(true, block);
            let lean_without = without_leaves(|| build(false, block));
            TEST_TRIM.set(None);
            assert_eq!(lean, lean_without, "k = {k}, block {block}");
            assert_eq!(trimmed_levels(lean.len(), num_leaves), k);
            let start = 2 * num_leaves - ((2 * num_leaves) >> k);
            assert_eq!(lean[..], whole[start..], "k = {k}, block {block}");
            let full = crate::transcript::tree_nodes(&whole, num_leaves);
            let stored = crate::transcript::tree_nodes(&lean, num_leaves);
            let positions = [0usize, 5, 77, 78, num_leaves - 1];
            let leaves = crate::transcript::LowNodes::<Hash40>::leaves_of(&positions, k);
            let digests: Vec<Hash40> = leaves.iter().map(|&q| full(0, q)).collect();
            let low = crate::transcript::LowNodes::new(k, &leaves, &digests, Shake320::pair);
            for &q in &positions {
                for level in 0..=num_leaves.ilog2() as usize {
                    let i = q >> level;
                    let got = if level < k { low.node(level, i) } else { stored(level, i) };
                    assert_eq!(got, full(level, i), "k = {k}, level {level}, node {i}");
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "every leaf absorbed")]
    fn a_missing_block_is_rejected() {
        let data = vec![F64::ZERO; 8 * 16];
        let builder = MerkleBuilder::<Shake320>::new(16, 8, 8);
        builder.absorb(0, &data[..64]);
        let _ = builder.finish();
    }

    #[test]
    #[should_panic(expected = "a block absorbed twice")]
    fn a_repeated_block_is_rejected() {
        let data = vec![F64::ZERO; 8 * 16];
        let builder = MerkleBuilder::<Shake320>::new(16, 8, 8);
        builder.absorb(8, &data[..64]);
        builder.absorb(8, &data[..64]);
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Trimmed trees under concurrency (review of 87ac2c1c: blocks smaller than `2^trim` leaves, their roots kept in
    // `SmallBlocks` until the last arrival under their level-`trim` node climbs them). Written by the adversarial review.
    // ---------------------------------------------------------------------------------------------------------------

    /// A trimmed builder of `trim` levels (`1 ..= log2(num_leaves)`), whatever the process-wide knob and size floor, so
    /// that these tests run beside the knob's and reach `trim = log2(num_leaves)` (every block below the root).
    fn trimmed_at(num_leaves: usize, row_words: usize, leaf_words: usize, trim: usize) -> MerkleBuilder<Shake320> {
        assert!(1 <= trim && trim <= num_leaves.ilog2() as usize);
        MerkleBuilder {
            nodes: Nodes::new(num_leaves, false, trim),
            leaves: LeafHasher::new(8 * row_words, 8 * leaf_words),
            progress: Progress::new(num_leaves),
            keep_leaves: false,
            trim,
            small: OnceLock::new(),
        }
    }

    /// A tiny xorshift for the workers' jitter (no shared RNG between threads).
    fn xorshift(x: &mut u64) -> u64 {
        *x ^= *x << 13;
        *x ^= *x >> 7;
        *x ^= *x << 17;
        *x
    }

    /// One trimmed build: the blocks of `2^log_block` leaves handed out in `order` to `threads` OS threads started
    /// together, each with its own jitter (spins and yields) before and between blocks.
    fn build_concurrently(
        data: &[F64],
        num_leaves: usize,
        row_words: usize,
        trim: usize,
        log_block: usize,
        order: &[usize],
        threads: usize,
        seed: u64,
    ) -> Vec<Hash40> {
        let builder = trimmed_at(num_leaves, row_words, row_words, trim);
        let next = AtomicUsize::new(0);
        let start = std::sync::Barrier::new(threads);
        let rows = row_words << log_block;
        std::thread::scope(|s| {
            for w in 0..threads {
                let (builder, next, start) = (&builder, &next, &start);
                s.spawn(move || {
                    let mut x = seed ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
                    start.wait();
                    loop {
                        match xorshift(&mut x) % 8 {
                            0 => std::thread::yield_now(),
                            1 => (0..xorshift(&mut x) % 2048).for_each(|_| std::hint::spin_loop()),
                            _ => {}
                        }
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&b) = order.get(i) else { break };
                        builder.absorb(b << log_block, &data[b * rows..][..rows]);
                    }
                });
            }
        });
        builder.finish()
    }

    /// Random trees, trims, block sizes (above, at and below `2^trim`, down to one leaf), arrival orders and thread
    /// counts: every stored node is the whole tree's, and the openings' low nodes climbed from the leaves meet the
    /// stored ones. `reps` builds.
    fn stress_trimmed(reps: usize, max_threads: usize, seed: u64) {
        use rand::seq::SliceRandom as _;
        use rand::{Rng as _, SeedableRng as _};
        let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
        // Per tree size: its rows and whole tree, once.
        let shapes = [(1usize, 3usize), (2, 5), (3, 1), (5, 3), (7, 8), (10, 3), (12, 6)];
        let sizes: Vec<(usize, usize, Vec<F64>, Vec<Hash40>)> = shapes
            .into_iter()
            .map(|(log_n, row_words)| {
                let n = 1usize << log_n;
                let data: Vec<F64> = (0..(n * row_words) as u64)
                    .map(|i| F64((i ^ (log_n as u64) << 40).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17)))
                    .collect();
                let whole = merkle_tree_padded_rows(&data, n, row_words, row_words);
                (log_n, row_words, data, whole)
            })
            .collect();
        for rep in 0..reps {
            let (log_n, row_words, data, whole) = &sizes[rng.random_range(0..sizes.len())];
            let (log_n, row_words) = (*log_n, *row_words);
            let n = 1usize << log_n;
            let trim = rng.random_range(1..=log_n);
            // Mostly blocks below `2^trim`, the new path.
            let log_block =
                if rng.random_bool(0.8) { rng.random_range(0..trim) } else { rng.random_range(trim..=log_n) };
            let blocks = n >> log_block;
            let mut order: Vec<usize> = (0..blocks).collect();
            match rng.random_range(0..4) {
                0 => order.shuffle(&mut rng),
                1 => order.reverse(),
                // Siblings far apart in the order: every node's blocks arrive at once at the end.
                2 => order.sort_by_key(|&b| (b % (1 << (trim.saturating_sub(log_block))), b)),
                _ => {}
            }
            let threads = rng.random_range(2..=max_threads);
            let what = format!("rep {rep}: 2^{log_n} leaves, trim {trim}, blocks 2^{log_block}, {threads} threads");
            let lean = build_concurrently(data, n, row_words, trim, log_block, &order, threads, rng.random());
            assert_eq!(trimmed_levels(lean.len(), n), trim, "{what}");
            let start = 2 * n - ((2 * n) >> trim);
            assert!(lean[..] == whole[start..], "{what}: the stored levels");
            // Openings: the low nodes from the leaves meet the stored nodes up to the root.
            let full = crate::transcript::tree_nodes(whole, n);
            let stored = crate::transcript::tree_nodes(&lean, n);
            let positions: Vec<usize> = (0..3).map(|_| rng.random_range(0..n)).collect();
            let leaves = crate::transcript::LowNodes::<Hash40>::leaves_of(&positions, trim);
            let digests: Vec<Hash40> = leaves.iter().map(|&q| full(0, q)).collect();
            let low = crate::transcript::LowNodes::new(trim, &leaves, &digests, Shake320::pair);
            for &q in &positions {
                for level in 0..=log_n {
                    let i = q >> level;
                    let got = if level < trim { low.node(level, i) } else { stored(level, i) };
                    assert_eq!(got, full(level, i), "{what}: level {level}, node {i}");
                }
            }
        }
    }

    /// [`stress_trimmed`], a short run (the long one below, ignored).
    #[test]
    fn trimmed_trees_under_concurrent_small_blocks() {
        stress_trimmed(200, 16, 1);
    }

    /// [`stress_trimmed`] at length: `STRESS_REPS` builds (default 20,000) of up to `STRESS_THREADS` threads (default
    /// 64), seed `STRESS_SEED`. Run it on a loaded host, and under ThreadSanitizer.
    #[test]
    #[ignore]
    fn trimmed_trees_stress() {
        let var = |k: &str, d: u64| std::env::var(k).ok().map_or(d, |v| v.parse().expect("a number"));
        stress_trimmed(var("STRESS_REPS", 20_000) as usize, var("STRESS_THREADS", 64) as usize, var("STRESS_SEED", 7));
    }

    /// Every block of a trimmed tree's single stored node (`trim = log2(num_leaves)`) small: the last arrival writes
    /// the root itself, at every block size and many orders.
    #[test]
    fn a_tree_trimmed_to_its_root_from_small_blocks() {
        let (log_n, row_words) = (9usize, 4usize);
        let n = 1usize << log_n;
        let data: Vec<F64> = (0..(n * row_words) as u64).map(|i| F64(i * 0x1234_5678_9ABC_DEF1 + 3)).collect();
        let whole = merkle_tree_padded_rows(&data, n, row_words, row_words);
        for log_block in 0..=log_n {
            for seed in 0..8u64 {
                let mut order: Vec<usize> = (0..n >> log_block).collect();
                let len = order.len();
                order.rotate_left(seed as usize % len);
                let lean = build_concurrently(&data, n, row_words, log_n, log_block, &order, 8, seed);
                assert_eq!(lean, [whole[2 * n - 2]], "blocks of 2^{log_block}");
            }
        }
    }

    /// Blocks of two sizes in one trimmed tree are rejected before anything is written (one below `2^trim`, one
    /// above, under one stored node).
    #[test]
    #[should_panic(expected = "blocks of one size")]
    fn small_and_large_blocks_in_one_trimmed_tree_are_rejected() {
        let data = vec![F64::ONE; 4 * 64];
        let builder = trimmed_at(64, 4, 4, 3);
        builder.absorb(0, &data[..4]);
        builder.absorb(8, &data[..4 * 8]);
    }

    /// A small block absorbed twice is rejected before its root is written again or its node counted twice.
    #[test]
    #[should_panic(expected = "a block absorbed twice")]
    fn a_small_block_absorbed_twice_is_rejected() {
        let data = vec![F64::ONE; 4 * 64];
        let builder = trimmed_at(64, 4, 4, 3);
        builder.absorb(2, &data[..8]);
        builder.absorb(2, &data[..8]);
    }

    /// A trimmed tree missing one small block of a node is rejected by `finish` (the node never completed).
    #[test]
    #[should_panic(expected = "every leaf absorbed")]
    fn a_trimmed_tree_missing_a_small_block_is_rejected() {
        let data = vec![F64::ONE; 4 * 64];
        let builder = trimmed_at(64, 4, 4, 3);
        for b in (0..32).filter(|&b| b != 5) {
            builder.absorb(2 * b, &data[..8]);
        }
        let _ = builder.finish();
    }

    /// [`without_leaves`] restores the thread's flag when its closure panics, and nests.
    #[test]
    fn without_leaves_restores_its_flag_on_panic() {
        std::thread::spawn(|| {
            assert!(!WITHOUT_LEAVES.get());
            let caught = std::panic::catch_unwind(|| without_leaves(|| panic!("inside")));
            assert!(caught.is_err());
            assert!(!WITHOUT_LEAVES.get(), "restored after a panic");
            without_leaves(|| {
                let caught = std::panic::catch_unwind(|| without_leaves(|| panic!("nested")));
                assert!(caught.is_err());
                assert!(WITHOUT_LEAVES.get(), "the outer scope's flag kept");
            });
            assert!(!WITHOUT_LEAVES.get());
        })
        .join()
        .expect("the checks pass");
    }
}
