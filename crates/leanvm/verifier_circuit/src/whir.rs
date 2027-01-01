// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 6a633f64, crates/verifier/src/whir.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! WHIR verification on the circuit's scalar and Keccak tree. The circuit runs the ladder of the largest stack log of
//! the range, and the bits of the class switch its levels, rounds, samples and query slots.

use crate::Opening;
use crate::builder::{Val, Word, bits, pack};
use crate::class::{OneHot, mux};
use crate::merkle::{self, Pool, Sizes, Tree};
use crate::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval, poly_eval, powers};
use crate::transcript::{Digest, Transcript, switched_sumcheck};
use leanvm_verifier::{E, QUERY_GRINDING_BITS, WhirConfig, subspace_roots};

/// The WHIR parameters of the class as selections by the one-hots of its stack log and its rate. They are the level-0
/// lanes, each level of the ladder of the largest stack log and `[j < mu]` for each round of the final sumcheck.
pub struct Ladder {
    pub stack: OneHot,
    pub rate: OneHot,
    pub lanes: OneHot,
    /// The ladder of each stack log and rate of the range, `configs[k - stack.low][r - rate.low]`.
    pub configs: Vec<Vec<WhirConfig>>,
    pub levels: Vec<Level>,
    pub rounds: Vec<Val>,
}

/// A level of the ladder of the largest stack log. It holds whether the class has it, whether it is the class's last
/// level or another, the height of its tree, the largest query count at each height, and the masks of its query
/// samples, its query slots, its OOD samples and its residual blocks of four.
pub struct Level {
    pub active: Val,
    pub last: Val,
    pub next: Val,
    pub height: OneHot,
    pub counts: Vec<usize>,
    pub samples: Vec<Val>,
    pub queries: Vec<Val>,
    pub ood: Vec<Val>,
    pub blocks: Vec<Val>,
}

impl Ladder {
    /// `configs[k - stack.low][r - rate.low]` is the ladder at stack log `k` and rate `r`. Its folds are a prefix of
    /// the folds of the ladder of the largest stack log.
    pub fn new(stack: OneHot, rate: OneHot, lanes: OneHot, configs: Vec<Vec<WhirConfig>>) -> Self {
        assert_eq!(configs.len(), stack.entries.len());
        let top = &configs[configs.len() - 1][0];
        for (k, row) in (stack.low..).zip(&configs) {
            assert_eq!(row.len(), rate.entries.len());
            for (r, config) in (rate.low..).zip(row) {
                assert!(config.log_n == k && config.log_inv_rates[0] == r && top.folds.starts_with(&config.folds));
                assert!(config.folds == row[0].folds && config.fold_grinding_bits == row[0].fold_grinding_bits);
            }
        }
        // The tree height of a level is the stack log plus the rate plus a constant of the level.
        let mut heights = vec![Val::ZERO; stack.entries.len() + rate.entries.len() - 1];
        for (k, &at_stack) in stack.entries.iter().enumerate() {
            for (r, &at_rate) in rate.entries.iter().enumerate() {
                heights[k + r] += at_stack * at_rate;
            }
        }
        let mut ladder = Self {
            stack,
            rate,
            lanes,
            configs,
            levels: Vec::new(),
            rounds: Vec::new(),
        };
        let levels = ladder.top().folds.len();
        ladder.levels = (0..levels).map(|level| ladder.level(level, &heights)).collect();
        ladder.rounds = ladder.masks(|config| Some(config.log_n - config.folds.iter().sum::<usize>()));
        ladder
    }

    /// The sizes of the pool of the Merkle openings: the most path nodes of the levels of one class, a root for each
    /// level and an entry for each query slot.
    pub fn pool(&self) -> Sizes {
        let nodes = |config: &WhirConfig| -> usize {
            (0..config.folds.len())
                .map(|level| {
                    let height =
                        config.log_n - config.folds[..=level].iter().sum::<usize>() + config.log_inv_rates[level];
                    (0..height)
                        .map(|depth| (1 << depth).min(config.queries[level]))
                        .sum::<usize>()
                })
                .sum()
        };
        let units = self.configs.iter().flatten().map(nodes).max().expect("a ladder");
        let entries = self.levels.iter().map(|level| level.queries.len()).sum();
        Sizes::new(units, self.levels.len(), entries)
    }

    fn top(&self) -> &WhirConfig {
        self.configs.last().and_then(|row| row.last()).expect("a ladder")
    }

    fn level(&self, level: usize, heights: &[Val]) -> Level {
        let has = |config: &WhirConfig| level < config.folds.len();
        let last = |config: &WhirConfig| level + 1 == config.folds.len();
        let mu = |config: &WhirConfig| config.log_n - config.folds[..=level].iter().sum::<usize>();
        let height = |config: &WhirConfig| mu(config) + config.log_inv_rates[level];
        let shift = |config: &WhirConfig| config.log_n + config.log_inv_rates[0];
        let (top, stack, rate) = (self.top(), &self.stack, &self.rate);
        let low = height(top) + stack.low + rate.low - shift(top);
        let mut counts = vec![0; heights.len()];
        for config in self.configs.iter().flatten().filter(|config| has(config)) {
            assert_eq!(height(config) + shift(top), height(top) + shift(config));
            assert!(!last(config) || mu(config) >= 2, "a residual of blocks of four");
            let count = &mut counts[height(config) - low];
            *count = config.queries[level].max(*count);
        }
        let samples = |config: &WhirConfig| config.queries[level].div_ceil(192 / height(config));
        Level {
            active: self.pick(|config| bit(has(config))),
            last: self.pick(|config| bit(last(config))),
            next: self.pick(|config| bit(has(config) && !last(config))),
            height: OneHot {
                low,
                value: low + stack.value - stack.low + rate.value - rate.low,
                entries: heights.to_vec(),
            },
            counts,
            samples: self.masks(|config| Some(if has(config) { samples(config) } else { 0 })),
            queries: self.masks(|config| has(config).then(|| config.queries[level])),
            ood: self.masks(|config| (has(config) && !last(config)).then(|| mu(config))),
            blocks: self.masks(|config| last(config).then(|| 1 << mu(config) >> 2)),
        }
    }

    /// The value of the class among `value(config)` of each ladder, a selection by the rate at each stack log and then
    /// by the stack log. Stack logs with equal values share one selection.
    fn pick(&self, value: impl Fn(&WhirConfig) -> Val) -> Val {
        let mut rows: Vec<(Vec<Val>, Val)> = Vec::new();
        let at_stack: Vec<Val> = (self.configs.iter())
            .map(|row| {
                let row: Vec<Val> = row.iter().map(&value).collect();
                if let Some(&(_, selected)) = rows.iter().find(|(seen, _)| *seen == row) {
                    return selected;
                }
                let selected = self.rate.select(&row);
                rows.push((row, selected));
                selected
            })
            .collect();
        self.stack.select(&at_stack)
    }

    /// `[j < count]` for each `j` below the largest count, with the count of the class. A ladder with no count (`None`)
    /// runs the unit inside a unit that it switches off, so it takes the largest count, which keeps more bits constant.
    fn masks(&self, count: impl Fn(&WhirConfig) -> Option<usize>) -> Vec<Val> {
        let largest = self.configs.iter().flatten().filter_map(&count).max().unwrap_or(0);
        (0..largest)
            .map(|j| self.pick(|config| bit(j < count(config).unwrap_or(largest))))
            .collect()
    }

    /// The vector of the class, `candidate(config)` of each ladder zero padded to the largest stack log.
    fn select(&self, candidate: impl Fn(&WhirConfig) -> Vec<Val>) -> Vec<Val> {
        (0..self.stack.high())
            .map(|i| self.pick(|config| candidate(config).get(i).copied().unwrap_or(Val::ZERO)))
            .collect()
    }
}

fn bit(condition: bool) -> Val {
    if condition { Val::ONE } else { Val::ZERO }
}

/// The query slots of a level, `first` its first sample. A sample holds windows of the tree height, and a slot past the
/// class's count is a copy of slot 0.
fn queries(t: &mut Transcript, first: Val, level: &Level) -> Vec<Val> {
    let height = &level.height;
    let heights: Vec<(usize, usize)> = (height.low..).zip(level.counts.iter().copied()).collect();
    let mut windows = vec![Vec::new(); heights.len()];
    for (i, &sel) in level.samples.iter().enumerate() {
        let sample = match i {
            0 => first,
            _ => t.switched(sel, Val::ZERO, |t| t.sample()),
        };
        let slots: Vec<_> = (heights.iter())
            .map(|&(depth, count)| (i * (192 / depth)).min(count)..((i + 1) * (192 / depth)).min(count))
            .collect();
        let end = (heights.iter().zip(&slots))
            .map(|(&(depth, _), slots)| slots.len() * depth)
            .max()
            .unwrap_or(0);
        let bits: Vec<Val> = sample.limbs()[..end.div_ceil(64)]
            .iter()
            .flat_map(|&w| bits(w, 0))
            .collect();
        // With several heights, a window at `a` is `(P_(a + h) + P_a) x^(-a)` of the prefix packs `P_t`.
        let mut prefix = vec![Val::ZERO];
        if heights.len() > 1 {
            for (j, &bit) in bits[..end].iter().enumerate() {
                prefix.push(prefix[j] + bit * Val::from(E::GEN.pow(j as u64)));
            }
        }
        let window = |a: usize, depth: usize| match heights.len() {
            1 => pack(&bits[a..a + depth], 0),
            _ => (prefix[a + depth] + prefix[a]) * Val::from(E::GEN.pow(a as u64).inv()),
        };
        for ((&(depth, _), slots), windows) in heights.iter().zip(slots).zip(&mut windows) {
            windows.extend((0..slots.len()).map(|c| window(c * depth, depth)));
        }
    }
    let slot = |j: usize| {
        let candidates: Vec<Val> = (windows.iter())
            .map(|windows| windows.get(j).copied().unwrap_or(Val::ZERO))
            .collect();
        height.select(&candidates)
    };
    let first = slot(0);
    let rest = (level.queries.iter().enumerate().skip(1)).map(|(j, &active)| mux(active, slot(j), first));
    [first].into_iter().chain(rest).collect()
}

/// The folded rows of a level's tree at its query slots. This is the one call of the Merkle opening, which takes the
/// pool, the tree, the slots and the row shape. A level that the class does not have gives and takes dead claims.
fn rows(
    t: &mut Transcript,
    pool: &mut Pool,
    tree: &Tree,
    positions: &[Val],
    row_words: &OneHot,
    fold: impl Fn(&[Word]) -> Val,
) -> Vec<Val> {
    t.switched(tree.active, vec![Val::ZERO; positions.len()], |t| {
        merkle::open(t, pool, tree, positions, row_words, fold)
    })
}

/// The equality table of level `level`, masked at level 0 to the lanes of the class.
fn level_weights(level: usize, row_words: &OneHot, eq: Vec<Val>) -> Vec<Val> {
    if level == 0 {
        (eq.into_iter().zip(row_words.mask())).map(|(e, m)| e * m).collect()
    } else {
        eq
    }
}

/// The normalized subspace polynomials at each query.
fn coordinates(mu: usize, queries: &[Val]) -> Vec<Vec<Val>> {
    let roots: Vec<_> = subspace_roots(mu)
        .into_iter()
        .take(mu)
        .map(|r| (Val::from(E::from(r)), Val::from(E::from(r.inv()))))
        .collect();
    queries
        .iter()
        .map(|&x| {
            let mut w = x;
            roots
                .iter()
                .enumerate()
                .map(|(i, &(root, inverse))| {
                    let value = w * inverse;
                    if i + 1 < mu {
                        w = w * (w + root);
                    }
                    value
                })
                .collect()
        })
        .collect()
}

/// The coefficients in the novel basis, evaluated by pairing terms that differ in one index bit.
fn novel_eval(coefficients: &[Val], normalized: &[Val]) -> Val {
    let mut c = coefficients.to_vec();
    for &w in normalized {
        for i in 0..c.len() / 2 {
            c[i] = c[2 * i] + w * c[2 * i + 1];
        }
        c.truncate(c.len() / 2);
    }
    c[0]
}

struct GluedClaim {
    start: usize,
    lambda: Val,
    ood: Vec<Val>,
    normalized: Vec<Vec<Val>>,
    weights: Vec<Val>,
}

impl GluedClaim {
    fn at(&self, point: &[Val]) -> Val {
        let point = &point[self.start..];
        let induced: Val = self
            .normalized
            .iter()
            .zip(&self.weights)
            .map(|(coords, &weight)| {
                point
                    .iter()
                    .zip(coords)
                    .fold(weight, |w, (&p, &x)| w * (Val::ONE + p * (Val::ONE + x)))
            })
            .sum();
        self.lambda * (eq_eval(&self.ood, point) + self.lambda * induced)
    }
}

struct FoldState {
    claim: Val,
    root: Digest,
    folds: Vec<Val>,
    glued: Vec<GluedClaim>,
    /// The residual of the class's last level, and the values and the coordinates of its queries, as sums over the
    /// levels of their values times their last bits.
    residual: Vec<Val>,
    values: Vec<Val>,
    normalized: Vec<Vec<Val>>,
}

impl FoldState {
    fn new(opening: &Opening) -> Self {
        let ladder = &opening.ladder;
        let slots = (ladder.levels.iter())
            .filter(|level| level.last != Val::ZERO)
            .map(|level| level.queries.len())
            .max()
            .unwrap_or(0);
        let mu = ladder.rounds.len();
        Self {
            claim: opening.target,
            root: opening.root,
            folds: Vec::new(),
            glued: Vec::new(),
            residual: vec![Val::ZERO; 1 << mu],
            values: vec![Val::ZERO; slots],
            normalized: vec![vec![Val::ZERO; mu]; slots],
        }
    }

    /// Level `level` of the ladder of the largest stack log, through its queries.
    fn level(&mut self, t: &mut Transcript, pool: &mut Pool, ladder: &Ladder, level: usize) {
        let (top, slot) = (ladder.top(), &ladder.levels[level]);
        let count = top.folds[level];
        let start = self.folds.len();
        for _ in 0..count {
            let alpha;
            (alpha, self.claim) = t.switched(slot.active, (Val::ZERO, self.claim), |t| {
                let message = t.sumcheck_round_poly(3, self.claim, None);
                t.grind_check_if(slot.active, top.fold_grinding_bits[level]);
                let alpha = t.sample();
                (alpha, poly_eval(&message, alpha))
            });
            self.folds.push(alpha);
        }
        let mu = top.log_n - self.folds.len();
        // The last level sends its residual, another level its next root and OOD sample. Each ends with a grind and the
        // first query sample.
        let keep = (vec![Val::ZERO; 4 * slot.blocks.len()], Val::ZERO);
        let (residual, first) = t.switched(slot.last, keep, |t| {
            let residual = (slot.blocks.iter())
                .flat_map(|&block| t.switched(block, vec![Val::ZERO; 4], |t| t.next_scalars(4)))
                .collect();
            t.grind_check_if(slot.last, QUERY_GRINDING_BITS);
            (residual, t.sample())
        });
        let keep = ((self.root, vec![Val::ZERO; slot.ood.len()]), (Val::ZERO, first));
        let ((root, ood), (value, first)) = t.switched(slot.next, keep, |t| {
            let root = t.next_digest();
            let ood = (slot.ood.iter())
                .map(|&sample| t.switched(sample, Val::ZERO, |t| t.sample()))
                .collect();
            let value = t.next_scalar();
            t.grind_check_if(slot.next, QUERY_GRINDING_BITS);
            ((root, ood), (value, t.sample()))
        });
        let positions = queries(t, first, slot);
        // Level 0 committed one word for each lane it commits, lane 0 first, and a deeper level three for each lane.
        let row_words = if level == 0 {
            ladder.lanes.clone()
        } else {
            OneHot::new(3 << count, 3 << count, 3 << count)
        };
        // The dot product with the equality table evaluates the row at the fold challenges.
        let eq = eq_kernel(&self.folds[start..]);
        let lambda = t.switched(slot.next, Val::ZERO, |t| t.sample());
        // Level 0 masks the table to the class's lanes, so that the words past them do not count.
        let weights = level_weights(level, &row_words, eq);
        let fold = |row: &[Word]| {
            let lanes: Vec<Val> = if level == 0 {
                row.iter().copied().map(Val::from).collect()
            } else {
                row.as_chunks::<3>().0.iter().copied().map(Val::from_limbs).collect()
            };
            dot(&weights, &lanes)
        };
        let tree = Tree {
            number: level,
            root: self.root,
            height: &slot.height,
            active: slot.active,
        };
        let values = rows(t, pool, &tree, &positions, &row_words, fold);
        let normalized = coordinates(mu, &positions);
        if lambda != Val::ZERO {
            let weights: Vec<Val> = (powers(lambda, positions.len()).into_iter())
                .zip(&slot.queries)
                .map(|(weight, &mask)| weight * mask)
                .collect();
            self.claim += lambda * (value + lambda * dot(&weights, &values));
            self.glued.push(GluedClaim {
                start: self.folds.len(),
                lambda,
                ood,
                normalized: normalized.clone(),
                weights,
            });
        }
        self.root = root;
        for (sum, &r) in self.residual.iter_mut().zip(&residual) {
            *sum += r;
        }
        for (j, (sum, coords)) in self.values.iter_mut().zip(&mut self.normalized).enumerate() {
            let j = if j < values.len() { j } else { 0 };
            *sum += slot.last * values[j];
            for (sum, &x) in coords.iter_mut().zip(&normalized[j]) {
                *sum += slot.last * x;
            }
        }
    }

    /// After the levels: the residual checks of the last level's queries, the final sumcheck and the terminal check.
    fn last(&mut self, t: &mut Transcript, opening: &Opening) {
        let ladder = &opening.ladder;
        for (&value, coords) in self.values.iter().zip(&self.normalized) {
            novel_eval(&self.residual, coords).assert_eq(value);
        }
        let rounds: Vec<_> = ladder.rounds.iter().map(|&sel| (sel, None)).collect();
        let (tail, claim) = switched_sumcheck(t, self.claim, 3, &rounds);
        // The class's point is the folds of its levels, then its final rounds.
        let class_point = |config: &WhirConfig| {
            let folded = config.folds.iter().sum::<usize>();
            [&self.folds[..folded], &tail[..config.log_n - folded]].concat()
        };
        let point = ladder.select(class_point);
        let rotated = ladder.select(|config| {
            let mut point = class_point(config);
            point.rotate_left(config.folds[0]);
            point
        });
        let weight = (opening.basis)(&rotated) + self.glued.iter().map(|g| g.at(&point)).sum();
        (weight * multilinear_eval(&self.residual, &tail)).assert_eq(claim);
    }
}

/// Checks each level and returns its fold challenges in transcript order.
pub fn verify_whir(transcript: &mut Transcript, opening: &Opening) -> Vec<Val> {
    assert!(!opening.ladder.levels.is_empty());
    let mut state = FoldState::new(opening);
    let mut pool = Pool::default();
    for level in 0..opening.ladder.levels.len() {
        state.level(transcript, &mut pool, &opening.ladder, level);
    }
    state.last(transcript, opening);
    pool.close(opening.ladder.pool());
    state.folds
}
