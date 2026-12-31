// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Three Keccak trees of ranges of heights, rows and query sets open through one pool of hash units in one circuit,
//! the third also as a tree that the class does not have. Each class satisfies the circuit with the stock rows, and the
//! units give the stock opening bytes. Each witness of a cheating prover is rejected.

use Queries::{Distinct, Equal, Repeats, Spread};
use fiat_shamir_prover::merkle::{hash_pair, hash_words, open};
use leanvm_middle::circuit::Circuit;
use leanvm_verifier::{Digest, E};
use leanvm_verifier_circuit::builder::{Val, Word, booleans, record};
use leanvm_verifier_circuit::class::OneHot;
use leanvm_verifier_circuit::merkle::{self, Entry, Node, Pool, Sizes, level};
use leanvm_verifier_circuit::transcript::Transcript;
use std::array::from_fn;
use std::collections::{BTreeSet, HashMap};
use std::ops::RangeInclusive;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// The heights, the row lengths, the leaf length and the query slots of one tree of the pool.
struct Shape {
    heights: RangeInclusive<usize>,
    rows: RangeInclusive<usize>,
    leaf_words: usize,
    slots: usize,
}

#[rustfmt::skip]
const SHAPES: [Shape; 3] = [
    Shape { heights: 3..=7, rows: 17..=19, leaf_words: 20, slots: 6 },
    Shape { heights: 3..=6, rows: 4..=4, leaf_words: 4, slots: 5 },
    Shape { heights: 2..=4, rows: 3..=6, leaf_words: 6, slots: 3 },
];

#[derive(Clone, Copy)]
enum Queries {
    /// Distinct leaves spread evenly, so that the paths take the most units.
    Spread,
    Distinct,
    Repeats,
    Equal,
}

/// The height, the row length and the queries of each tree, and whether the class has tree 2.
struct Class {
    trees: [(usize, usize, Queries); 3],
    active: bool,
}

#[rustfmt::skip]
const CLASSES: [Class; 7] = [
    Class { trees: [(7, 19, Spread), (6, 4, Spread), (4, 6, Spread)], active: true },
    Class { trees: [(3, 17, Distinct), (3, 4, Distinct), (2, 3, Distinct)], active: true },
    Class { trees: [(5, 18, Repeats), (5, 4, Repeats), (3, 5, Repeats)], active: true },
    Class { trees: [(4, 19, Equal), (6, 4, Equal), (2, 6, Equal)], active: true },
    Class { trees: [(7, 17, Distinct), (3, 4, Repeats), (4, 3, Distinct)], active: false },
    Class { trees: [(3, 19, Repeats), (5, 4, Distinct), (2, 6, Equal)], active: false },
    Class { trees: [(6, 19, Equal), (4, 4, Repeats), (4, 4, Distinct)], active: true },
];

fn positions(queries: Queries, height: usize, slots: usize) -> Vec<u64> {
    // Seven is prime to each count of slots, so the slots take the leaves out of order.
    let order = |slot: usize| (7 * slot % slots) as u64;
    let scatter = |k: u64| (k * 0x9E37_79B9 + 0x5A5) % (1 << height);
    (0..slots)
        .map(|slot| match queries {
            Spread => (order(slot) << height) / slots as u64,
            Distinct => scatter(order(slot)),
            Repeats => scatter([0, 1, 0, 2, 0, 1][slot]),
            Equal => scatter(0),
        })
        .collect()
}

/// A Keccak tree of tree `number` of the pool. `levels[d]` holds the nodes `d` levels above the leaves. A leaf with
/// zero words before its row has `prefix` in its first word, which is zero in each tree that the reader accepts.
struct NativeTree {
    number: usize,
    row_words: usize,
    prefix: u64,
    levels: Vec<Vec<[u8; 32]>>,
}

impl NativeTree {
    fn new(number: usize, height: usize, row_words: usize, prefix: u64) -> Self {
        let mut tree = Self {
            number,
            row_words,
            prefix,
            levels: Vec::new(),
        };
        tree.levels
            .push((0..1 << height).map(|i| hash_words(tree.leaf(i))).collect());
        for d in 0..height {
            let up = tree.levels[d]
                .chunks(2)
                .map(|pair| hash_pair(&pair[0], &pair[1]))
                .collect();
            tree.levels.push(up);
        }
        tree
    }

    fn leaf_words(&self) -> usize {
        SHAPES[self.number].leaf_words
    }

    /// The zero words, then the row.
    fn leaf(&self, index: u64) -> Vec<u64> {
        let zeros = self.leaf_words() - self.row_words;
        (0..self.leaf_words())
            .map(|j| {
                if j < zeros {
                    if j == 0 { self.prefix } else { 0 }
                } else {
                    1000 * self.number as u64 + 3 * index + j as u64 + 1
                }
            })
            .collect()
    }

    fn height(&self) -> usize {
        self.levels.len() - 1
    }

    fn row_bytes(&self, index: u64) -> Vec<u8> {
        let leaf = self.leaf(index);
        leaf[leaf.len() - self.row_words..]
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect()
    }

    fn opening(&self, positions: &[u64]) -> Vec<u8> {
        let positions: Vec<usize> = positions.iter().map(|&q| q as usize).collect();
        let row = |q: usize| self.leaf(q as u64)[self.leaf_words() - self.row_words..].to_vec();
        open(1 << self.height(), &positions, |d, i| self.levels[d][i], row)
    }
}

/// The inputs of one tree in a run: the native tree, the query values, the root, the bytes, and the hints of the
/// one-hots of its height and its row.
#[derive(Clone)]
struct Opening<'a> {
    tree: &'a NativeTree,
    queries: Vec<u64>,
    root: [u8; 32],
    proof: Vec<u8>,
    height: usize,
    row_words: usize,
}

#[derive(Clone)]
struct Run<'a> {
    openings: [Opening<'a>; 3],
    active: bool,
}

fn honest<'a>(class: &Class, trees: &'a [NativeTree; 3]) -> Run<'a> {
    let openings = from_fn(|number| {
        let (tree, (height, row_words, queries)) = (&trees[number], class.trees[number]);
        let live = number < 2 || class.active;
        let queries = if live {
            positions(queries, height, SHAPES[number].slots)
        } else {
            vec![0; SHAPES[number].slots]
        };
        Opening {
            tree,
            proof: if live { tree.opening(&queries) } else { Vec::new() },
            queries,
            root: tree.levels[height][0],
            height,
            row_words,
        }
    });
    Run {
        openings,
        active: class.active,
    }
}

fn sizes() -> Sizes {
    let bound = |shape: &Shape| {
        (0..*shape.heights.end())
            .map(|d| (1 << d).min(shape.slots))
            .sum::<usize>()
    };
    Sizes::new(
        SHAPES.iter().map(bound).sum(),
        SHAPES.len(),
        SHAPES.iter().map(|shape| shape.slots).sum(),
    )
}

fn fold(row: &[u64]) -> E {
    E::new(row[0], row[1], row[2]) + row[3..].iter().map(|&w| E::new(w, 0, 0)).sum::<E>()
}

/// Changes the entries of one tree and the units after the read of that tree, as a cheating prover does.
type Edit = Box<dyn Fn(usize, &mut Vec<Entry>, &mut Vec<Node>)>;

fn none() -> Edit {
    Box::new(|_, _, _| {})
}

fn on(number: usize, edit: impl Fn(&mut Vec<Entry>, &mut Vec<Node>) + 'static) -> Edit {
    Box::new(move |at, entries, nodes| {
        if at == number {
            edit(entries, nodes)
        }
    })
}

struct Outcome {
    circuit: Circuit,
    satisfied: bool,
    values: Vec<Vec<E>>,
    nodes: Vec<Node>,
}

/// The circuit of a run through one pool. The bit of tree 2, the one-hots, the roots, the queries and the values are
/// public.
fn outcome(run: &Run, edit: &Edit) -> Outcome {
    let ((values, nodes), circuit, witness) = record(|| {
        let active = booleans(&[run.active])[0];
        active.limbs()[0].public();
        let mut pool = Pool::default();
        let mut values = Vec::new();
        for (number, (shape, opening)) in SHAPES.iter().zip(&run.openings).enumerate() {
            let mut t = Transcript::new(&opening.proof, [0; 32], [Word::constant(0); 4]);
            let mut height = OneHot::new(*shape.heights.start(), *shape.heights.end(), opening.height);
            height.value = opening.tree.height();
            let mut rows = OneHot::new(*shape.rows.start(), *shape.rows.end(), opening.row_words);
            rows.value = opening.tree.row_words;
            let queries: Vec<Val> = opening.queries.iter().map(|&q| Val::free(E::new(q, 0, 0))).collect();
            let tree = merkle::Tree {
                number,
                root: Digest(opening.root).words().map(Word::free),
                height: &height,
                active: if number == 2 { active } else { Val::ONE },
            };
            let opened = t.switched(tree.active, vec![Val::ZERO; queries.len()], |t| {
                let mut entries = merkle::entries(t, &mut pool, &tree, &queries, rows.value, shape.leaf_words);
                edit(number, &mut entries, &mut pool.nodes);
                let fold = |row: &[Word]| {
                    Val::from_limbs([row[0], row[1], row[2]]) + row[3..].iter().map(|&w| Val::from(w)).sum::<Val>()
                };
                merkle::opening(&mut pool, &tree, &queries, &entries, &rows, shape.leaf_words, fold)
            });
            assert_eq!(t.finish(), Ok(()));
            let one_hots = height.entries.iter().chain(&rows.entries);
            let public = (one_hots.chain(&queries).chain(&opened).flat_map(|v| v.limbs())).chain(tree.root);
            public.for_each(Word::public);
            values.push(opened.iter().map(|v| v.value()).collect());
        }
        let nodes = pool.nodes.clone();
        pool.close(sizes());
        (values, nodes)
    });
    let public: Vec<u64> = circuit.public.iter().map(|&cell| witness[cell as usize]).collect();
    Outcome {
        satisfied: circuit.check(&witness, &public).is_ok(),
        circuit,
        values,
        nodes,
    }
}

/// The stock opening bytes of tree `number` from the units of the pool: the rows of the distinct positions, then level
/// by level from the leaves each sibling on no path, read from the unit of its parent. The reader reads from the back.
fn stock_bytes(number: usize, tree: &NativeTree, positions: &[u64], units: &[Node]) -> Vec<u8> {
    let unit = |depth: usize, index: u64| {
        let place = (index, level(number, depth).c0);
        units
            .iter()
            .find(|unit| (unit.index, unit.level) == place)
            .expect("a unit at each place of the paths")
    };
    let mut known: BTreeSet<u64> = positions.iter().copied().collect();
    let mut tokens: Vec<Vec<u8>> = known.iter().map(|&q| tree.row_bytes(q)).collect();
    for depth in (1..=tree.height()).rev() {
        for &index in known.iter().filter(|&&index| !known.contains(&(index ^ 1))) {
            let sibling = unit(depth - 1, index >> 1).children[(index & 1 ^ 1) as usize];
            tokens.push(sibling.iter().flat_map(|w| w.to_le_bytes()).collect());
        }
        known = known.iter().map(|index| index >> 1).collect();
    }
    tokens.into_iter().rev().flatten().collect()
}

/// The depth of the level word `word` in tree `number`.
fn depth(number: usize, word: u64) -> Option<usize> {
    (0..64).find(|&depth| level(number, depth).c0 == word)
}

/// The units of tree `number` with the children that the leaves of the entries and the units below give, deepest
/// first, as a prover that changes a leaf makes them.
fn rehash(number: usize, entries: &[Entry], nodes: &mut [Node]) {
    let words = |digest: [u8; 32]| Digest(digest).words();
    let bytes = |words: [u64; 4]| -> [u8; 32] { from_fn(|at| words[at / 8].to_le_bytes()[at % 8]) };
    let height = entries[0].path.siblings.len();
    let leaf = |entry: &Entry| words(hash_words(entry.path.leaf.iter().map(|word| word.0)));
    let mut at: HashMap<(u64, usize), [u64; 4]> = (entries.iter())
        .map(|entry| ((entry.path.leaf_index, height), leaf(entry)))
        .collect();
    for depth in (0..height).rev() {
        for node in nodes.iter_mut().filter(|node| node.level == level(number, depth).c0) {
            for (side, child) in node.children.iter_mut().enumerate() {
                *child = at
                    .get(&(2 * node.index + side as u64, depth + 1))
                    .copied()
                    .unwrap_or(*child);
            }
            let [left, right] = node.children.map(bytes);
            at.insert((node.index, depth), words(hash_pair(&left, &right)));
        }
    }
}

/// The first entry after entry 0 that has its own index and whose sibling leaf no entry opens.
fn lone(entries: &[Entry]) -> usize {
    let indices: BTreeSet<u64> = entries.iter().map(|entry| entry.path.leaf_index).collect();
    (1..entries.len())
        .find(|&k| !entries[k].repeat && !indices.contains(&(entries[k].path.leaf_index ^ 1)))
        .expect("a lone entry")
}

fn last_word(entry: &mut Entry) {
    let last = entry.path.leaf.len() - 1;
    entry.path.leaf[last].0 ^= 1;
}

/// The runs and edits of a cheating prover. Each changes a public value, the bytes, the entries or the units.
fn cheats<'a>(runs: &[Run<'a>], prefixed: &'a NativeTree) -> Vec<(&'static str, Run<'a>, Edit)> {
    let (repeats, equal, inactive) = (&runs[2], &runs[3], &runs[4]);
    let changed = |run: &Run<'a>, change: &dyn Fn(&mut Run<'a>)| {
        let mut run = run.clone();
        change(&mut run);
        run
    };
    let first_sibling = {
        let opening = &repeats.openings[0];
        let rows = 8 * opening.tree.row_words * opening.queries.iter().collect::<BTreeSet<_>>().len();
        opening.proof.len() - rows - 32
    };
    vec![
        (
            "(a) changed root",
            changed(repeats, &|run| run.openings[0].root[0] ^= 1),
            none(),
        ),
        (
            "(b) changed last sibling",
            changed(repeats, &|run| run.openings[0].proof[0] ^= 1),
            none(),
        ),
        (
            "(b) changed first sibling",
            changed(repeats, &|run| run.openings[0].proof[first_sibling] ^= 1),
            none(),
        ),
        (
            "(c) changed row word",
            changed(repeats, &|run| *run.openings[0].proof.last_mut().unwrap() ^= 1),
            none(),
        ),
        (
            "(d) first entry marked repeat",
            repeats.clone(),
            on(0, |entries, _| {
                let k = lone(entries);
                entries[k].repeat = true;
                last_word(&mut entries[k]);
            }),
        ),
        (
            "(d) first entry marked repeat with the index before it",
            repeats.clone(),
            on(0, |entries, _| {
                let k = lone(entries);
                entries[k].repeat = true;
                entries[k].path.leaf_index = entries[k - 1].path.leaf_index;
                last_word(&mut entries[k]);
            }),
        ),
        (
            "(e) second unit at a path node with another sibling",
            repeats.clone(),
            on(0, |_, nodes| {
                let mut second = nodes[0];
                second.children[1][0] ^= 1;
                nodes.push(second);
            }),
        ),
        (
            "(f) parent unit dropped, the leaf claim to a sink",
            repeats.clone(),
            on(0, |_, nodes| {
                nodes.remove(0);
            }),
        ),
        (
            "(g) units of tree 0 at the levels of tree 1",
            repeats.clone(),
            on(0, |_, nodes| {
                for node in nodes.iter_mut() {
                    node.level = level(1, depth(0, node.level).expect("a unit of tree 0")).c0;
                }
            }),
        ),
        (
            "(h) tree 1 claimed one level higher",
            changed(repeats, &|run| run.openings[1].height += 1),
            none(),
        ),
        (
            "(h) tree 1 claimed one level lower",
            changed(repeats, &|run| run.openings[1].height -= 1),
            none(),
        ),
        (
            "(h) one more unit under a leaf",
            repeats.clone(),
            on(1, |entries, nodes| {
                let path = &entries[0].path;
                let below = Node {
                    children: [[9; 4], [8; 4]],
                    index: path.leaf_index,
                    level: level(1, path.siblings.len()).c0,
                };
                nodes.push(below);
            }),
        ),
        ("(i) index past the tree, the path moved there", past(equal), none()),
        (
            "(i) index past the tree, the path of the index in the tree",
            past(equal),
            on(1, |_, nodes| {
                for node in nodes.iter_mut().filter(|node| depth(1, node.level).is_some()) {
                    node.index ^= 1 << depth(1, node.level).unwrap();
                }
            }),
        ),
        (
            "(j) root claim given free, the top unit dropped",
            repeats.clone(),
            on(2, |_, nodes| {
                nodes.retain(|node| (node.index, node.level) != (0, level(2, 0).c0))
            }),
        ),
        (
            "(k) two first entries of one index",
            repeats.clone(),
            on(0, |entries, _| first_repeat(entries).repeat = false),
        ),
        (
            "(m) nonzero word past the class's row",
            changed(repeats, &|run| run.openings[0].row_words -= 1),
            none(),
        ),
        (
            "(m) nonzero word before the largest row, paths rehashed",
            changed(repeats, &|run| {
                let opening = &mut run.openings[0];
                (opening.tree, opening.root) = (prefixed, prefixed.levels[prefixed.height()][0]);
                opening.proof = prefixed.opening(&opening.queries);
            }),
            on(0, |entries, nodes| {
                entries.iter_mut().for_each(|entry| entry.path.leaf[0].0 = 1);
                rehash(0, entries, nodes);
            }),
        ),
        (
            "(n) a unit of a tree that the class does not have",
            inactive.clone(),
            on(2, |_, nodes| {
                nodes.push(Node {
                    children: [[5; 4], [6; 4]],
                    index: 0,
                    level: level(2, 0).c0,
                })
            }),
        ),
        (
            "(o) slots matched to entries of other indices",
            repeats.clone(),
            on(0, |entries, _| {
                let k = (1..entries.len())
                    .find(|&k| entries[k].path.leaf_index != entries[0].path.leaf_index)
                    .unwrap();
                (entries[0].slot, entries[k].slot) = (entries[k].slot, entries[0].slot);
            }),
        ),
        (
            "(p) a unit at a place off the tree",
            repeats.clone(),
            on(0, |_, nodes| {
                nodes.push(Node {
                    children: [[7; 4], [6; 4]],
                    index: 0xdead_beef,
                    level: level(0, 2).c0,
                })
            }),
        ),
    ]
}

/// The run with each query of tree 1 moved past the tree by its size. The bytes are those of the queries in the tree.
fn past<'a>(run: &Run<'a>) -> Run<'a> {
    let mut run = run.clone();
    let opening = &mut run.openings[1];
    let size = 1 << opening.tree.height();
    opening.queries.iter_mut().for_each(|q| *q += size);
    run
}

fn first_repeat(entries: &mut [Entry]) -> &mut Entry {
    entries.iter_mut().find(|entry| entry.repeat).expect("a repeated entry")
}

#[test]
fn trees_of_each_class_open_through_one_pool() {
    let trees: Vec<[NativeTree; 3]> = (CLASSES.iter())
        .map(|class| from_fn(|n| NativeTree::new(n, class.trees[n].0, class.trees[n].1, 0)))
        .collect();
    let runs: Vec<Run> = CLASSES
        .iter()
        .zip(&trees)
        .map(|(class, trees)| honest(class, trees))
        .collect();
    let reference = outcome(&runs[0], &none()).circuit;
    let check = |run: &Run, edit: &Edit| {
        let outcome = outcome(run, edit);
        assert!(outcome.circuit == reference, "one circuit for each run");
        outcome
    };
    for (k, honest) in runs.iter().enumerate() {
        let outcome = check(honest, &none());
        assert!(outcome.satisfied, "class {k}");
        for (number, opening) in honest.openings.iter().enumerate() {
            let live = number < 2 || honest.active;
            let want = opening
                .queries
                .iter()
                .map(|&q| if live { fold(&opening.tree.leaf(q)) } else { E::ZERO });
            assert_eq!(
                outcome.values[number],
                want.collect::<Vec<_>>(),
                "class {k} tree {number}"
            );
            if live {
                assert_eq!(
                    stock_bytes(number, opening.tree, &opening.queries, &outcome.nodes),
                    opening.proof
                );
            }
        }
    }
    // Class 0 spreads its queries, so its paths take each unit of the pool, and one unit more does not fit.
    assert_eq!(check(&runs[0], &none()).nodes.len(), sizes().units);
    let more = on(2, |_, nodes| nodes.push(nodes[0]));
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| outcome(&runs[0], &more))) else {
        panic!("a pool with no room");
    };
    assert!(
        panic
            .downcast_ref::<String>()
            .is_some_and(|message| message.contains("units for a pool of"))
    );
    let (height, row_words, _) = CLASSES[2].trees[0];
    let prefixed = NativeTree::new(0, height, row_words, 1);
    for (case, cheat, edit) in cheats(&runs, &prefixed) {
        assert!(!check(&cheat, &edit).satisfied, "{case}");
    }
    // A repeated entry with another row keeps the value of the first entry of its index.
    let other_row = on(0, |entries, _| last_word(first_repeat(entries)));
    let outcome = check(&runs[2], &other_row);
    assert!(outcome.satisfied && outcome.values == check(&runs[2], &none()).values);
}
