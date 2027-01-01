// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pruned openings of the WHIR trees as one pool of identical hash units. A unit takes the claims of two children
//! and gives the claim of their parent, a leaf entry gives a claim, and a root takes one. One shuffle states that the
//! given claims are the taken claims.

use crate::builder::{Val, Word, booleans, keccak_f, lane_gate, shuffle};
use crate::class::{OneHot, assert_eq_if, mux};
use crate::transcript::{Digest, Transcript};
use keccak256::{RATE, STATE_LANES};
use leanvm_verifier::{Digest as NativeDigest, E, K, MerklePath, Transcript as NativeTranscript, keccak_hash};
use std::array::from_fn;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::iter::repeat_n;

/// The lanes of the rate.
const LANES: usize = RATE / 8;

/// The state after one block of `input`. The first block fills the rate, a later block is added to the state. One
/// gate XORs up to three lanes into the rate.
fn absorb_block(state: Option<[Word; STATE_LANES]>, input: &[Word; LANES]) -> [Word; STATE_LANES] {
    let zero = Word::constant(0);
    let mut lanes = state.unwrap_or([zero; STATE_LANES]);
    match state {
        None => lanes[..LANES].copy_from_slice(input),
        Some(state) => {
            for start in (0..LANES)
                .step_by(3)
                .filter(|&start| input[start..].iter().take(3).any(|&w| w != zero))
            {
                let three =
                    |words: &[Word]| Val::from_limbs([0, 1, 2].map(|i| words.get(start + i).copied().unwrap_or(zero)));
                let sum = (three(&state[..LANES]) + three(input)).limbs();
                for (lane, word) in (start..LANES).zip(sum) {
                    lanes[lane] = word;
                }
            }
        }
    }
    keccak_f(lanes)
}

/// The first four lanes of the state after each block of `input`, whose length is a multiple of the rate.
fn absorb(input: &[Word]) -> Vec<Digest> {
    let (blocks, rest) = input.as_chunks::<LANES>();
    assert!(rest.is_empty(), "whole blocks");
    (blocks.iter())
        .scan(None, |state, input| {
            let next = absorb_block(*state, input);
            *state = Some(next);
            Some(next[..4].try_into().expect("four digest lanes"))
        })
        .collect()
}

/// The padding word at lane `j` of a message of `n` words: `0x01` right after the message and `0x80` in the last byte
/// of its last block.
fn pad(n: usize, j: usize) -> u64 {
    u64::from(j == n) | u64::from(j == LANES * (n / LANES + 1) - 1) << 63
}

/// Computes Keccak-256 of the words.
fn hash(words: &[Word]) -> Digest {
    let n = words.len();
    let padded: Vec<Word> = (0..LANES * (n / LANES + 1))
        .map(|j| words.get(j).copied().unwrap_or_else(|| Word::constant(pad(n, j))))
        .collect();
    *absorb(&padded).last().expect("a block")
}

/// The structural values of one block of a selected hash: whether the message ends in it, the top pad bit of its last
/// lane at that end, and that lane's pad when its first pad bit is in the same lane.
struct Block {
    stop: Val,
    top: Val,
    corner: Val,
}

/// The values that the hashes of one opening share: the one-hot of the row words, its mask and one block each.
struct Plan<'a> {
    o: &'a OneHot,
    keep: Vec<Val>,
    blocks: Vec<Block>,
}

/// The state and the two digest sums after the blocks before.
type Acc = (Option<[Word; STATE_LANES]>, Val, Val);

/// The entry of width `j`, zero outside the interval of the one-hot.
fn flag(o: &OneHot, j: usize) -> Val {
    (j.checked_sub(o.low).and_then(|i| o.entries.get(i))).map_or(Val::ZERO, |&entry| entry)
}

/// `[k <= n]` from the mask, one at `k = 0`.
fn threshold(m: &[Val], k: usize) -> Val {
    k.checked_sub(1)
        .map_or(Val::ONE, |k| m.get(k).copied().unwrap_or(Val::ZERO))
}

fn plan_block(o: &OneHot, m: &[Val], i: usize) -> Block {
    let stop = threshold(m, LANES * i) + threshold(m, LANES * (i + 1));
    let top = stop * Val::from(E::new(1 << 63, 0, 0));
    let corner = flag(o, LANES * i + LANES - 1) + top;
    Block { stop, top, corner }
}

fn build_plan(o: &OneHot) -> Plan<'_> {
    let keep = o.mask();
    let blocks = (0..=o.high() / LANES).map(|i| plan_block(o, &keep, i)).collect();
    Plan { o, keep, blocks }
}

impl Plan<'_> {
    /// Lane `j` of block `i`: a raw word below `low`, the pad past `high`, else the masked word plus its pad.
    fn input_at(&self, row: &[Word], b: &Block, i: usize, j: usize) -> Word {
        let (o, k) = (self.o, LANES * i + j);
        if k < o.low {
            return row[k];
        }
        if o.high() <= k {
            let q = if j == LANES - 1 { b.corner } else { flag(o, k) };
            return q.limbs()[0];
        }
        let m = if k + 1 == o.high() {
            flag(o, o.high())
        } else {
            self.keep[k]
        };
        let c = if j == LANES - 1 && k == o.low {
            b.corner
        } else {
            flag(o, k)
        };
        lane_gate(m, row[k], c)
    }

    /// Adds the top pad bit to lane 16 of a block that the interval crosses there.
    fn fix_end(&self, b: &Block, i: usize, mut v: [Word; LANES]) -> [Word; LANES] {
        let end = LANES * i + LANES - 1;
        if self.o.low < end && end < self.o.high() {
            v[LANES - 1] = lane_gate(Val::ONE, v[LANES - 1], b.top);
        }
        v
    }

    fn round(&self, row: &[Word], (state, lo, hi): Acc, (i, b): (usize, &Block)) -> Acc {
        let input = from_fn(|j| self.input_at(row, b, i, j));
        let s = absorb_block(state, &self.fix_end(b, i, input));
        let lo = lo + b.stop * Val::from_limbs([s[0], s[1], s[2]]);
        let hi = hi + b.stop * Val::from(s[3]);
        (Some(s), lo, hi)
    }

    /// Computes Keccak-256 of the first `n` words of `row`, `n` the value of the plan's one-hot. It absorbs the blocks
    /// of the longest message and adds the state after the last block of the class's to the digest sums.
    fn hash_selected(&self, row: &[Word]) -> Digest {
        let start = (None, Val::ZERO, Val::ZERO);
        let (_, lo, hi) = (self.blocks.iter().enumerate()).fold(start, |acc, x| self.round(row, acc, x));
        let [d0, d1, d2] = lo.limbs();
        [d0, d1, d2, hi.limbs()[0]]
    }
}

/// The plan of an opening. A one-hot of one width takes the ordinary hash and no plan. The recorded hint does not
/// choose the branch.
fn prepare(o: &OneHot) -> Option<Plan<'_>> {
    (o.low != o.high()).then(|| build_plan(o))
}

/// Computes Keccak-256 of the first words of `row`, as many as the one-hot of the plan gives.
fn hash_prefix(plan: Option<&Plan>, row: &[Word]) -> Digest {
    plan.map_or_else(|| hash(row), |plan| plan.hash_selected(row))
}

/// Each level consumes one sibling for a parent with only one queried child. Where the transcript does not read, each
/// path is a zero row with no sibling and takes no byte.
fn read_paths(t: &mut Transcript, sorted: &[u64], height: usize, row: usize) -> Vec<MerklePath> {
    if !t.reads() {
        return (sorted.iter())
            .map(|&leaf_index| MerklePath {
                leaf_index,
                leaf: vec![K(0); row],
                siblings: Vec::new(),
            })
            .collect();
    }
    let mut indices = sorted.to_vec();
    indices.dedup();
    let mut len = 8 * row * indices.len();
    for _ in 0..height {
        let children = indices.len();
        indices.iter_mut().for_each(|i| *i >>= 1);
        indices.dedup();
        len += 32 * (2 * indices.len() - children);
    }
    let bytes = t.back(len);
    let zero = NativeDigest([0; 32]);
    let mut native = NativeTranscript::new(&bytes, zero, zero, false);
    native.merkle(zero, height, sorted, row).expect("the exact token count");
    native
        .finish()
        .expect("the opening consumes its tokens")
        .openings
        .pop()
        .expect("one opening")
}

/// The level word of depth `depth` of tree `tree`, the root at depth 0. The roots of two trees are `2^32` levels
/// apart, and the bounds keep each exponent below the order of `x`.
pub fn level(tree: usize, depth: usize) -> E {
    assert!(
        tree < 1 << 31 && depth < 64,
        "a level word of tree {tree} at depth {depth}"
    );
    E::GEN.pow(((tree as u64) << 32) + depth as u64)
}

/// The claim that the node at the place `(index, level)` has the digest `digest`. `index` and `level` are in `K`.
#[derive(Clone, Copy)]
pub struct Claim {
    pub digest: Digest,
    pub index: Val,
    pub level: Val,
}

impl Claim {
    fn record(self) -> [Val; 2] {
        let [d0, d1, d2, d3] = self.digest;
        let word = |value: Val| {
            let [word, high @ ..] = value.limbs();
            assert_eq!(high, [Word::constant(0); 2], "a place word in K");
            word
        };
        [
            Val::from_limbs([d0, d1, d2]),
            Val::from_limbs([d3, word(self.index), word(self.level)]),
        ]
    }
}

/// The value of a claim.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Hint {
    pub digest: [u64; 4],
    pub index: u64,
    pub level: u64,
}

impl Hint {
    fn of([low, high]: &[Val; 2]) -> Self {
        let [low, high] = [low.value(), high.value()];
        Self {
            digest: [low.c0, low.c1, low.c2, high.c0],
            index: high.c1,
            level: high.c2,
        }
    }
}

/// The values of one hash unit: the digests of its two children and the place of its node.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Node {
    pub children: [[u64; 4]; 2],
    pub index: u64,
    pub level: u64,
}

impl Node {
    /// The value of the claim that the unit gives, then of the two claims that it takes.
    fn claims(&self) -> [Hint; 3] {
        let x = |word: u64| (E::new(word, 0, 0) * E::GEN).c0;
        let bytes: Vec<u8> = self
            .children
            .as_flattened()
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        let [left, right] = self.children;
        let below = x(self.level);
        [
            Hint {
                digest: keccak_hash(&bytes).words(),
                index: self.index,
                level: self.level,
            },
            Hint {
                digest: left,
                index: x(self.index),
                level: below,
            },
            Hint {
                digest: right,
                index: x(self.index) ^ 1,
                level: below,
            },
        ]
    }
}

/// The counts of the pool. A unit takes one claim more than it gives, so `frees - sinks` is `units + roots - entries`.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    pub units: usize,
    pub frees: usize,
    pub sinks: usize,
}

impl Sizes {
    /// A free claim for each unit and root and a sink for each entry, and one more of each for the unused units.
    pub fn new(units: usize, roots: usize, entries: usize) -> Self {
        assert!(
            units < 1 << 31 && roots <= 1 << 31,
            "a walk of units stays below the order of x"
        );
        Self {
            units,
            frees: units + roots + 1,
            sinks: entries + 1,
        }
    }
}

/// The claims of the openings, and the units of their paths that the reader gives. [`Pool::close`] fills the pool to
/// its sizes and states the shuffle.
#[derive(Default)]
pub struct Pool {
    gives: Vec<[Val; 2]>,
    takes: Vec<[Val; 2]>,
    pub nodes: Vec<Node>,
}

impl Pool {
    fn give(&mut self, claim: Claim) {
        self.gives.push(claim.record());
    }

    fn take(&mut self, claim: Claim) {
        self.takes.push(claim.record());
    }

    /// One hash unit. It takes the claims of the children `x index` and `x index + 1` one level below and gives the
    /// claim of their parent.
    fn unit(&mut self, node: &Node) {
        let [left, right] = node.children.map(|digest| digest.map(Word::free));
        let [index, level] = [node.index, node.level].map(|word| Val::from(Word::free(word)));
        let x = Val::from(E::GEN);
        let (child, below) = (index * x, level * x);
        self.give(Claim {
            digest: hash(&[left, right].concat()),
            index,
            level,
        });
        self.take(Claim {
            digest: left,
            index: child,
            level: below,
        });
        self.take(Claim {
            digest: right,
            index: child + Val::ONE,
            level: below,
        });
    }

    /// A claim that the prover chooses. A sibling that no unit and no leaf gives enters here.
    fn free(&mut self, hint: &Hint) {
        self.give(Claim {
            digest: hint.digest.map(Word::free),
            index: Val::from(Word::free(hint.index)),
            level: Val::from(Word::free(hint.level)),
        });
    }

    /// Takes a claim of the level word zero, which no node of a tree has.
    fn sink(&mut self, hint: &Hint) {
        self.take(Claim {
            digest: hint.digest.map(Word::free),
            index: Val::from(Word::free(hint.index)),
            level: Val::ZERO,
        });
    }

    /// The units of the paths of tree `tree`, each node with its two children, from the leaves up. A place that a path
    /// before gives is not added again.
    fn read(&mut self, tree: usize, paths: &[MerklePath]) {
        let mut places = HashSet::new();
        for path in paths {
            let leaf: Vec<u8> = path.leaf.iter().flat_map(|word| word.to_bytes()).collect();
            let mut node = keccak_hash(&leaf).words();
            let height = path.siblings.len();
            for (j, sibling) in path.siblings.iter().enumerate() {
                let sibling = NativeDigest(*sibling).words();
                let unit = Node {
                    children: if path.leaf_index >> j & 1 == 0 {
                        [node, sibling]
                    } else {
                        [sibling, node]
                    },
                    index: path.leaf_index >> (j + 1),
                    level: level(tree, height - 1 - j).c0,
                };
                node = unit.claims()[0].digest;
                if places.insert((unit.index, unit.level)) {
                    self.nodes.push(unit);
                }
            }
        }
    }

    /// The given claims are the taken claims, as multisets. The units of the openings, the unused units, the free
    /// claims and the sinks fill the pool to `sizes`.
    pub fn close(mut self, sizes: Sizes) {
        let hints = |records: &[[Val; 2]]| records.iter().map(Hint::of).collect::<Vec<_>>();
        let (units, frees, sinks) = plan(sizes, &self.nodes, &hints(&self.gives), &hints(&self.takes));
        units.iter().for_each(|node| self.unit(node));
        frees.iter().for_each(|hint| self.free(hint));
        sinks.iter().for_each(|hint| self.sink(hint));
        let mut places: HashMap<Hint, Vec<usize>> = HashMap::new();
        for (at, take) in self.takes.iter().enumerate().rev() {
            places.entry(Hint::of(take)).or_default().push(at);
        }
        let matched: Vec<Option<usize>> = (self.gives.iter())
            .map(|give| places.get_mut(&Hint::of(give)).and_then(Vec::pop))
            .collect();
        // A given claim that no taken claim matches goes to a place that is left, and the witness fails.
        let mut left = places.into_values().flatten();
        let dest: Vec<usize> = (matched.into_iter())
            .map(|at| at.unwrap_or_else(|| left.next().expect("one take for each give")))
            .collect();
        for (to, take) in shuffle(&self.gives, &dest).into_iter().zip(&self.takes) {
            to[0].assert_eq(take[0]);
            to[1].assert_eq(take[1]);
        }
    }
}

/// The hints that fill the pool to `sizes`. The units are `nodes`, then unused units, each of which hashes the digest
/// of the unused unit before it. The free claims are the taken claims that no claim gives, the sinks the given claims
/// that no claim takes, and zero claims fill both.
fn plan(sizes: Sizes, nodes: &[Node], gives: &[Hint], takes: &[Hint]) -> (Vec<Node>, Vec<Hint>, Vec<Hint>) {
    assert!(
        nodes.len() <= sizes.units,
        "{} units for a pool of {}",
        nodes.len(),
        sizes.units
    );
    let mut units = nodes.to_vec();
    let mut left = [0; 4];
    for _ in nodes.len()..sizes.units {
        let unit = Node {
            children: [left, [0; 4]],
            ..Node::default()
        };
        left = unit.claims()[0].digest;
        units.push(unit);
    }
    let claims: Vec<[Hint; 3]> = units.iter().map(Node::claims).collect();
    let mut balance: BTreeMap<Hint, isize> = BTreeMap::new();
    for &give in gives.iter().chain(claims.iter().map(|[give, ..]| give)) {
        *balance.entry(give).or_default() += 1;
    }
    for &take in takes
        .iter()
        .chain(claims.iter().flat_map(|[_, left, right]| [left, right]))
    {
        *balance.entry(take).or_default() -= 1;
    }
    let (mut frees, mut sinks) = (Vec::new(), Vec::new());
    for (hint, count) in balance {
        let list = if count < 0 { &mut frees } else { &mut sinks };
        list.extend(repeat_n(hint, count.unsigned_abs()));
    }
    assert!(
        frees.len() <= sizes.frees
            && sinks.len() <= sizes.sinks
            && sizes.frees - frees.len() == sizes.sinks - sinks.len(),
        "the sizes of the pool fit its openings"
    );
    frees.resize(sizes.frees, Hint::default());
    sinks.resize(sizes.sinks, Hint::default());
    (units, frees, sinks)
}

/// One tree of the pool: its number, its root, the one-hot of its height and whether the class has it.
pub struct Tree<'a> {
    pub number: usize,
    pub root: Digest,
    pub height: &'a OneHot,
    pub active: Val,
}

/// One entry of an opening: its query slot, whether its index repeats the index of the entry before it, and its path.
#[derive(Clone, Debug)]
pub struct Entry {
    pub slot: usize,
    pub repeat: bool,
    pub path: MerklePath,
}

/// The lanes of the leaf of `path`, as many as the longest row. Each is a free word, and a lane past the path is zero in
/// the hints.
fn leaf(path: &MerklePath, row_words: &OneHot) -> Vec<Word> {
    (0..row_words.high())
        .map(|j| Word::free(path.leaf.get(j).map_or(0, |word| word.0)))
        .collect()
}

/// Reads the opening of `tree` at the query slots and gives the units of its paths to the pool. Returns the entries in
/// the order of the slots' values, so that equal indices are next to each other.
pub fn entries(t: &mut Transcript, pool: &mut Pool, tree: &Tree, queries: &[Val], row_words: usize) -> Vec<Entry> {
    let mut order: Vec<usize> = (0..queries.len()).collect();
    order.sort_unstable_by_key(|&slot| (queries[slot].value().c0, slot));
    let sorted: Vec<u64> = order.iter().map(|&slot| queries[slot].value().c0).collect();
    let paths = read_paths(t, &sorted, tree.height.value, row_words);
    pool.read(tree.number, &paths);
    (order.into_iter().zip(paths).enumerate())
        .map(|(k, (slot, path))| Entry {
            slot,
            repeat: k > 0 && sorted[k - 1] == sorted[k],
            path,
        })
        .collect()
}

/// Opens `tree` with its entries and returns the folded rows in slot order. The first entry of an index gives the
/// claim of its leaf, an entry that repeats the index before it takes that entry's value and gives a dead claim, and
/// the root takes its claim. A tree that the class does not have gives and takes dead claims only.
pub fn opening(
    pool: &mut Pool,
    tree: &Tree,
    queries: &[Val],
    entries: &[Entry],
    row_words: &OneHot,
    fold: impl Fn(&[Word]) -> Val,
) -> Vec<Val> {
    // Entry 0 gives the live claim that ends at the root's take.
    assert!(
        !queries.is_empty() && entries.len() == queries.len(),
        "an entry for each query"
    );
    let height = tree.height;
    let levels: Vec<Val> = (height.low..=height.high())
        .map(|h| Val::from(level(tree.number, h)))
        .collect();
    let leaf_level = tree.active * height.select(&levels);
    let repeats = booleans(&entries.iter().skip(1).map(|entry| entry.repeat).collect::<Vec<_>>());
    let hash_plan = prepare(row_words);
    let mut before = (Val::ZERO, Val::ZERO);
    let mut rows = Vec::with_capacity(entries.len());
    for (k, entry) in entries.iter().enumerate() {
        let index = Val::from(Word::free(entry.path.leaf_index));
        let row = leaf(&entry.path, row_words);
        let repeat = k.checked_sub(1).map_or(Val::ZERO, |k| repeats[k]);
        assert_eq_if(repeat, index, before.0);
        let value = mux(repeat, before.1, fold(&row));
        pool.give(Claim {
            digest: hash_prefix(hash_plan.as_ref(), &row),
            index,
            level: (Val::ONE + repeat) * leaf_level,
        });
        before = (index, value);
        rows.push([index, value]);
    }
    pool.take(Claim {
        digest: tree.root,
        index: Val::ZERO,
        level: tree.active * Val::from(level(tree.number, 0)),
    });
    let dest: Vec<usize> = entries.iter().map(|entry| entry.slot).collect();
    (shuffle(&rows, &dest).into_iter().zip(queries))
        .map(|([index, value], &query)| {
            index.assert_eq(query);
            value
        })
        .collect()
}

/// Reads the opening of `tree` and returns the folded rows in slot order. `height` of the tree is the one-hot of its
/// height and `row_words` that of the words of a row.
pub fn open(
    t: &mut Transcript,
    pool: &mut Pool,
    tree: &Tree,
    queries: &[Val],
    row_words: &OneHot,
    fold: impl Fn(&[Word]) -> Val,
) -> Vec<Val> {
    let entries = entries(t, pool, tree, queries, row_words.value);
    opening(pool, tree, queries, &entries, row_words, fold)
}
