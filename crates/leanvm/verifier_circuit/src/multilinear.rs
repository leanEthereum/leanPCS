// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 6a633f64, crates/verifier/src/multilinear.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! Multilinear and stacking helpers in the circuit.

use crate::builder::{Val, booleans};
use crate::bus::ColumnClaim;
use crate::class::{Counts, OneHot, assert_eq_if, mux};
use leanvm_verifier::layout::{
    Layout, OP_KECCAK, QKECCAK, block_kappa_sources, column_kappa_sources, committed_lanes, gpow, qkeccak_slot,
};
use leanvm_verifier::{E, INITIAL_FOLDING_FACTOR, MAX_STACKED_LOG, MIN_STACKED_LOG, stack_offsets};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::iter::successors;

pub use leanvm_statement::multilinear::{dot, eq_kernel, poly_eval};
pub use leanvm_statement::scalar::powers;

pub fn multilinear_eval(mle: &[Val], point: &[Val]) -> Val {
    assert_eq!(mle.len(), 1 << point.len());
    let mut cur = mle.to_vec();
    for &r in point {
        for i in 0..cur.len() / 2 {
            cur[i] = cur[2 * i] + r * (cur[2 * i] + cur[2 * i + 1]);
        }
        cur.truncate(cur.len() / 2);
    }
    cur[0]
}

pub fn eq_eval(left: &[Val], right: &[Val]) -> Val {
    assert_eq!(left.len(), right.len());
    left.iter().zip(right).map(|(&x, &y)| Val::ONE + x + y).product()
}

/// `pad_n(point)`, the multilinear extension of `[z >= n]`, from the bits of `n <= 2^len(point)`, low first.
pub fn padding_weight(point: &[Val], bits: &[Val]) -> Val {
    let low = point.iter().zip(bits).fold(Val::ONE, |pad, (&r, &bit)| {
        (Val::ONE + bit) * r + (Val::ONE + bit + r) * pad
    });
    (Val::ONE + bits[point.len()]) * low
}

/// MLE of `[1, g, g^2, ...]` at an LSB-first point.
pub fn index_mle(point: &[Val]) -> Val {
    let mut result = Val::ONE;
    let mut generator_power = E::GEN;
    for &challenge in point {
        result *= Val::ONE + challenge * Val::from(E::ONE + generator_power);
        generator_power = generator_power.square();
    }
    result
}

/// A kappa as upstream's `column_kappa_sources` gives it: `(source, offset)` is the value of the source plus the
/// offset, where source 0 is the constant 0, source 1 the memory log and source `2 + t` the height of table `t`.
type Source = (usize, usize);

/// A block of `2^kappa` words in the stack or in a bus side: the source of its kappa, `x^index` with `x` the generator
/// of `K`, and the index of the class.
#[derive(Clone, Copy)]
struct Block {
    kappa: Source,
    power: Val,
    index: u64,
}

/// The words of blocks laid end to end: `x^total`, the total of the class, and the totals of the least and the
/// largest class of the range.
struct Total {
    power: Val,
    value: u64,
    low: u64,
    high: u64,
}

/// The sizes that the layout of the class derives from its announced sizes: the stack log, the level-0 lanes and the
/// bus depth, and the block of each column and of each bus block.
pub struct Stacking {
    pub stack: OneHot,
    pub lanes: OneHot,
    pub depth: OneHot,
    kappas: BTreeMap<Source, Kappa>,
    /// `None` for a column that nothing commits.
    columns: Vec<Option<Block>>,
    /// The blocks of the push side, which are those of the pull side, and of the count side.
    sides: [Vec<Block>; 2],
}

impl Stacking {
    /// `layout` is the structure of the range, [`crate::Range::layout`]: its stack log is the largest of the range.
    pub fn new(memory: &OneHot, heights: &[OneHot], layout: &Layout) -> Self {
        let sources = column_kappa_sources(layout.log_bytecode);
        let stacked: Vec<Source> = sources.iter().flatten().copied().collect();
        let blocks = block_kappa_sources(layout.log_bytecode);
        // Push and pull start with four framework blocks: the state, the public input, the memory and the bytecode.
        let (push, rest) = blocks.split_at(4 + layout.push.len());
        let (pull, count) = rest.split_at(4 + layout.pull.len());
        assert_eq!(push, pull);

        let mut order = Order::new(memory, heights, stacked.iter().chain(&blocks).copied().collect());
        // No class of the range has more than `2^stack_log` words in its stack, nor in a bus side, which is no deeper.
        let capped = |(blocks, total): (Vec<Block>, Total)| {
            let high = total.high.min(1 << layout.stack_log);
            (blocks, Total { high, ..total })
        };
        let (stacked, stack_total) = capped(order.lay_out(&stacked));
        let (push, bus_total) = capped(order.lay_out(push));
        let (count, _) = order.lay_out(count);
        let (stack, bits) = log_size(&stack_total, MIN_STACKED_LOG);
        let lanes = lanes(&stack, &bits, &stack_total);
        let (depth, _) = log_size(&bus_total, 0);

        let mut stacked = stacked.into_iter();
        let by_column: Vec<Option<Block>> = (sources.iter())
            .map(|source| source.map(|_| stacked.next().expect("a block of each stacked column")))
            .collect();
        let qkeccak = by_column[QKECCAK].expect("q_keccak is stacked");
        let height = &heights[OP_KECCAK];
        // A column in slot `s` of q_keccak starts `s 2^h_K` words after it.
        let in_slot = |slot: usize| {
            let shifts: Vec<Val> = (height.low..=height.high())
                .map(|h| Val::from(gpow((slot as u64) << h)))
                .collect();
            Block {
                kappa: (2 + OP_KECCAK, 0),
                power: qkeccak.power * height.select(&shifts),
                index: qkeccak.index + ((slot as u64) << height.value),
            }
        };
        let columns = (by_column.into_iter().enumerate())
            .map(|(column, block)| block.or_else(|| qkeccak_slot(column).map(in_slot)))
            .collect();
        Self {
            stack,
            lanes,
            depth,
            kappas: order.kappas,
            columns,
            sides: [push, count],
        }
    }
}

/// The kappa of a source: its one-hot, the mask `[k < kappa]` for `k` below its largest value, and `x^(2^kappa)`.
#[derive(Clone)]
struct Kappa {
    one_hot: OneHot,
    mask: Vec<Val>,
    step: Val,
}

/// The kappa of each source, and the comparisons of two kappas, each recorded once.
struct Order {
    kappas: BTreeMap<Source, Kappa>,
    greater: BTreeMap<[Source; 2], Val>,
}

impl Order {
    fn new(memory: &OneHot, heights: &[OneHot], sources: BTreeSet<Source>) -> Self {
        let kappa = |(source, offset): Source| {
            let size = match source {
                0 => return OneHot::new(offset, offset, offset),
                1 => memory,
                _ => &heights[source - 2],
            };
            OneHot {
                low: size.low + offset,
                value: size.value + offset,
                entries: size.entries.clone(),
            }
        };
        let kappas = (sources.into_iter())
            .map(|source| {
                let one_hot = kappa(source);
                let (mask, step) = (one_hot.mask(), power(&one_hot, 1));
                (source, Kappa { one_hot, mask, step })
            })
            .collect();
        Self {
            kappas,
            greater: BTreeMap::new(),
        }
    }

    /// `[kappa_a > kappa_b]`, as `sum_k [kappa_b = k] [k < kappa_a]`.
    fn greater(&mut self, a: Source, b: Source) -> Val {
        if a == b {
            return Val::ZERO;
        }
        if let Some(&greater) = self.greater.get(&[a, b]) {
            return greater;
        }
        let (
            Kappa {
                one_hot: kappa_a,
                mask: mask_a,
                ..
            },
            kappa_b,
        ) = (&self.kappas[&a], &self.kappas[&b].one_hot);
        let below: Vec<Val> = (kappa_b.low..=kappa_b.high())
            .map(|k| if k < kappa_a.high() { mask_a[k] } else { Val::ZERO })
            .collect();
        let greater = kappa_b.select(&below);
        self.greater.insert([a, b], greater);
        greater
    }

    /// Lays blocks of `2^kappa` words end to end, largest first, ties by index, as upstream's `stack_offsets`. A run of
    /// one kappa is a group. Group `h` lies before group `g` when its kappa is larger, or equal and `h < g`, so
    /// `x^offset(g)` is the product of `x^(n_h 2^kappa_h)` over those groups.
    fn lay_out(&mut self, kappas: &[Source]) -> (Vec<Block>, Total) {
        let table = &self.kappas;
        let values = |pick: fn(&OneHot) -> usize| kappas.iter().map(move |kappa| pick(&table[kappa].one_hot));
        let (indices, _) = stack_offsets(&values(|kappa| kappa.value).collect::<Vec<_>>());
        let total = |pick| values(pick).map(|kappa| 1u64 << kappa).sum::<u64>();
        let (value, low, high) = (
            total(|kappa| kappa.value),
            total(|kappa| kappa.low),
            total(OneHot::high),
        );

        let groups: Vec<&[Source]> = kappas.chunk_by(|a, b| a == b).collect();
        let spans: Vec<Val> = (groups.iter())
            .map(|group| power(&self.kappas[&group[0]].one_hot, group.len()))
            .collect();
        let mut powers = Vec::with_capacity(kappas.len());
        for (g, group) in groups.iter().enumerate() {
            let start: Val = (0..groups.len())
                .filter(|&h| h != g)
                .map(|h| {
                    let before = if h < g {
                        Val::ONE + self.greater(group[0], groups[h][0])
                    } else {
                        self.greater(groups[h][0], group[0])
                    };
                    mux(before, spans[h], Val::ONE)
                })
                .product();
            let step = self.kappas[&group[0]].step;
            powers.extend(successors(Some(start), |&power| Some(power * step)).take(group.len()));
        }
        let blocks = (kappas.iter().zip(powers).zip(indices))
            .map(|((&kappa, power), index)| Block { kappa, power, index })
            .collect();
        let power = spans.into_iter().product();
        (
            blocks,
            Total {
                power,
                value,
                low,
                high,
            },
        )
    }
}

fn bit_length(value: u64) -> usize {
    (64 - value.leading_zeros()) as usize
}

/// Boolean hints of the bits `from..to` of `value`, and zeros below `from`.
fn hints(value: u64, from: usize, to: usize) -> Vec<Val> {
    assert!(value < 1 << to && value.is_multiple_of(1 << from));
    let bits = booleans(&(from..to).map(|k| value >> k & 1 == 1).collect::<Vec<_>>());
    [vec![Val::ZERO; from], bits].concat()
}

/// `x^e = prod_k (1 + b_k (x^(2^k) + 1))` for the bits `b` of `e`. Two exponents below `2^31` with equal powers are
/// equal, because `x` has order `2^64 - 1`.
fn power_of(bits: &[Val]) -> Val {
    (bits.iter().enumerate())
        .map(|(k, &bit)| Val::ONE + bit * Val::from(gpow(1 << k) + E::ONE))
        .product()
}

/// `x^(count 2^kappa)`.
fn power(kappa: &OneHot, count: usize) -> Val {
    let powers: Vec<Val> = (kappa.low..=kappa.high())
        .map(|k| Val::from(gpow((count as u64) << k)))
        .collect();
    kappa.select(&powers)
}

/// The bits below `to` of `exponent`, where `power = x^exponent`: boolean hints from `from` on bound to `power`, or
/// constants where `power` is a constant.
fn exponent_bits(power: Val, exponent: u64, from: usize, to: usize) -> Vec<Val> {
    if power == Val::from(power.value()) {
        assert!(exponent < 1 << to && power.value() == gpow(exponent));
        return (0..to).map(|k| Val::from(E::new(exponent >> k & 1, 0, 0))).collect();
    }
    let bits = hints(exponent, from, to);
    power_of(&bits).assert_eq(power);
    bits
}

/// `max(floor, bit length of total - 1)` as a one-hot between its values at the least and the largest total, and the
/// bits of `total - 1` below the largest. `[total - 1 < 2^k]` is the product of `1 + b_j` for `j >= k`, and the entry of
/// `k` is the sum of those of `k` and `k - 1`.
fn log_size(total: &Total, floor: usize) -> (OneHot, Vec<Val>) {
    let log = |total: u64| floor.max(bit_length(total - 1));
    let (low, high) = (log(total.low), log(total.high));
    let bits = exponent_bits(total.power * Val::from(E::GEN.inv()), total.value - 1, 0, high);
    let mut below: Vec<Val> = ((low..high).rev())
        .scan(Val::ONE, |below, k| {
            *below *= Val::ONE + bits[k];
            Some(*below)
        })
        .collect();
    below.reverse();
    below.push(Val::ONE);
    let entries = [below[0]]
        .into_iter()
        .chain(below.windows(2).map(|pair| pair[0] + pair[1]))
        .collect();
    let one_hot = OneHot {
        low,
        value: log(total.value),
        entries,
    };
    (one_hot, bits)
}

/// The level-0 lanes `((total - 1) >> (stack - 6)) + 1` as a one-hot between their least and largest values on the
/// totals of the range, from the bits of `total - 1`. The lanes grow with the total at one stack log, so these values
/// lie at the ends of the range and where the stack log steps.
fn lanes(stack: &OneHot, bits: &[Val], total: &Total) -> OneHot {
    let lanes = |total: u64| committed_lanes(total, MIN_STACKED_LOG.max(bit_length(total - 1)));
    let steps = (MIN_STACKED_LOG..MAX_STACKED_LOG)
        .map(|k| 1 << k)
        .filter(|&step| total.low <= step && step < total.high);
    let least = (steps
        .clone()
        .map(|step| lanes(step + 1))
        .chain([lanes(total.low)])
        .min())
    .expect("a total");
    let most = (steps.map(lanes).chain([lanes(total.high)]).max()).expect("a total");
    if least == most {
        return OneHot::new(least, least, lanes(total.value));
    }
    let digits: Vec<Val> = (0..INITIAL_FOLDING_FACTOR)
        .map(|j| {
            let bit: Vec<Val> = (stack.low..=stack.high())
                .map(|stack_log| bits[stack_log - INITIAL_FOLDING_FACTOR + j])
                .collect();
            stack.select(&bit)
        })
        .collect();
    OneHot {
        low: least,
        value: lanes(total.value),
        entries: eq_kernel(&digits)[least - 1..most].to_vec(),
    }
}

/// Where a block lies in its cube: the bits of an index that is a constant, or a block of a group with the bits of
/// its index in the group's window and its carry out of the window.
#[derive(Clone)]
enum Place {
    Fixed {
        bits: Vec<Val>,
        kappa: Source,
    },
    Grouped {
        group: usize,
        kappa: Source,
        window: Vec<Val>,
        carry: Val,
    },
}

/// A run of blocks of one kappa whose indices are data, `T + j 2^kappa` for `j` below `2^width`. The index of a block
/// is `U_c + w 2^kappa` with `w` below `2^width`, its carry `c` and `U_c` a multiple of `2^(kappa + width)`. `high[c]`
/// holds the bits of `U_c`, and `high[1]` is empty for a run of one block.
struct Group {
    kappa: Source,
    width: usize,
    high: [Vec<Val>; 2],
}

/// What the places of one cube share at a point: for each group, `eq` of the bits of `U_0` and of `U_1` with the
/// coordinates from `kappa + width` up, and for each kappa, the coordinates from it up that the windows read.
pub struct At {
    point: Vec<Val>,
    highs: Vec<[Val; 2]>,
    windows: BTreeMap<Source, Vec<Val>>,
}

/// The selectors of the framework blocks and of the table blocks of a bus side.
type Selectors = [Vec<Val>; 2];

/// The place of each committed column in the stack and of each bus block in its side's leaf cube.
pub struct Placements {
    kappas: BTreeMap<Source, Kappa>,
    /// `[k >= kappa]` of each kappa for each `k` below the largest stack log and bus depth of the range.
    above: BTreeMap<Source, Vec<Val>>,
    /// The groups of the stack, of the push and pull sides, and of the count side.
    groups: [Vec<Group>; 3],
    columns: Vec<Option<Place>>,
    /// The framework blocks and the table blocks of the push, pull and count sides.
    sides: [[Vec<Place>; 2]; 3],
    /// The push selectors at their point where each push block is in a group.
    pushed: RefCell<Option<(Vec<Val>, Selectors)>>,
}

impl Placements {
    /// `layout` is the layout of the largest class of the range. A run of blocks of one kappa keeps the constant bits of
    /// its indices where they are constants, else it is a group.
    pub fn new(counts: &Counts, layout: &Layout) -> Self {
        let stacking = &counts.stacking;
        let (stack_log, depth) = (stacking.stack.high(), stacking.depth.high());
        let above = (stacking.kappas.iter())
            .map(|(&source, Kappa { one_hot, mask, .. })| {
                let above = |k: usize| match k {
                    _ if k < one_hot.low => Val::ZERO,
                    _ if k >= one_hot.high() => Val::ONE,
                    _ => Val::ONE + mask[k],
                };
                (source, (0..stack_log.max(depth)).map(above).collect())
            })
            .collect();
        let mut placements = Self {
            kappas: stacking.kappas.clone(),
            above,
            groups: Default::default(),
            columns: vec![None; stacking.columns.len()],
            sides: Default::default(),
            pushed: RefCell::new(None),
        };

        let (slots, stacked): (Vec<_>, Vec<_>) = (stacking.columns.iter().enumerate())
            .filter_map(|(column, block)| Some((column, (*block)?)))
            .partition(|&(column, _)| qkeccak_slot(column).is_some());
        let blocks: Vec<Block> = stacked.iter().map(|&(_, block)| block).collect();
        for ((column, _), place) in stacked.iter().zip(placements.place(0, &blocks, stack_log)) {
            placements.columns[*column] = Some(place);
        }
        let qkeccak = stacking.columns[QKECCAK].expect("q_keccak is stacked");
        placements.place_slots(&slots, qkeccak, layout.keccak.slot_bits(), stack_log);

        let side = |placements: &mut Self, cube: usize, blocks: &[Block], tables: usize| {
            let mut framework = placements.place(cube, blocks, depth);
            let tables = framework.split_off(blocks.len() - tables);
            [framework, tables]
        };
        let push = side(&mut placements, 1, &stacking.sides[0], layout.push.len());
        let count = side(&mut placements, 2, &stacking.sides[1], layout.count.len());
        placements.sides = [push.clone(), push, count];
        placements
    }

    /// The places of the blocks of cube `cube` of `top` coordinates, one run of blocks of one kappa at a time.
    fn place(&mut self, cube: usize, blocks: &[Block], top: usize) -> Vec<Place> {
        let constant = |block: &Block| block.power == Val::from(block.power.value());
        (blocks.chunk_by(|a, b| a.kappa == b.kappa))
            .flat_map(|run| match run.iter().all(constant) {
                true => (run.iter())
                    .map(|block| Place::Fixed {
                        bits: exponent_bits(block.power, block.index, 0, top),
                        kappa: block.kappa,
                    })
                    .collect(),
                false => self.group(cube, run, top),
            })
            .collect()
    }

    /// The group of a run of blocks whose indices are data, and the place of each block. The bits of each `U_c` are
    /// hints, zero below `kappa + width`. The window bits and the carry of each block are hints bound by
    /// `x^(U_c + w 2^kappa) = x^index`.
    fn group(&mut self, cube: usize, run: &[Block], top: usize) -> Vec<Place> {
        let source = run[0].kappa;
        let (
            Kappa {
                one_hot: kappa, step, ..
            },
            above,
        ) = (&self.kappas[&source], &self.above[&source]);
        let width = bit_length(run.len() as u64 - 1);
        let start = run[0].index >> kappa.value;
        let (base, offset) = (start >> width, start % (1 << width));
        let candidate = |carry: u64, length: usize| {
            let bits = hints((base + carry) << (kappa.value + width), kappa.low + width, length);
            for k in kappa.low + width..kappa.high() + width {
                assert_eq_if(Val::ONE + above[k - width], bits[k], Val::ZERO);
            }
            bits
        };
        let high = [
            candidate(0, top),
            if run.len() > 1 {
                candidate(1, top + 1)
            } else {
                Vec::new()
            },
        ];
        let [low_power, high_power] = high.each_ref().map(|bits| power_of(bits));
        let steps: Vec<Val> = successors(Some(*step), |&step| Some(step * step)).take(width).collect();
        let group = self.groups[cube].len();
        let places = (run.iter().zip(offset..))
            .map(|(block, position)| {
                let carried = usize::from(run.len() > 1);
                let bits = hints(position, 0, width + carried);
                let (window, carry) = (bits[..width].to_vec(), *bits.get(width).unwrap_or(&Val::ZERO));
                let within: Val = (window.iter().zip(&steps))
                    .map(|(&bit, &step)| Val::ONE + bit * (step + Val::ONE))
                    .product();
                (mux(carry, high_power, low_power) * within).assert_eq(block.power);
                Place::Grouped {
                    group,
                    kappa: source,
                    window,
                    carry,
                }
            })
            .collect();
        self.groups[cube].push(Group {
            kappa: source,
            width,
            high,
        });
        places
    }

    /// A column in slot `s` of q_keccak lies `s 2^h_K` words after q_keccak's block, whose index is a multiple of
    /// `2^(h_K + width)`. Where that is data, its index is `U_0` of q_keccak's group with the bits of `s` as the window.
    fn place_slots(&mut self, slots: &[(usize, Block)], qkeccak: Block, width: usize, top: usize) {
        if slots
            .iter()
            .all(|(_, block)| block.power == Val::from(block.power.value()))
        {
            for &(column, block) in slots {
                let bits = exponent_bits(block.power, block.index, 0, top);
                self.columns[column] = Some(Place::Fixed {
                    bits,
                    kappa: block.kappa,
                });
            }
            return;
        }
        let group = match self.columns[QKECCAK].clone().expect("q_keccak is stacked") {
            Place::Grouped { group, .. } => group,
            Place::Fixed { .. } => {
                self.group(0, &[qkeccak], top);
                self.groups[0].len() - 1
            }
        };
        for &(column, block) in slots {
            let slot = qkeccak_slot(column).expect("a slot") as u64;
            self.columns[column] = Some(Place::Grouped {
                group,
                kappa: block.kappa,
                window: (0..width).map(|m| Val::from(E::new(slot >> m & 1, 0, 0))).collect(),
                carry: Val::ZERO,
            });
        }
    }

    /// The values that the places of the stack share at the stack point `x`.
    pub fn at_stack(&self, x: &[Val]) -> At {
        self.at(0, x)
    }

    fn at(&self, cube: usize, point: &[Val]) -> At {
        let zeros = vec![Val::ZERO; point.len()];
        let highs = (self.groups[cube].iter())
            .map(|group| {
                let above = &self.above[&group.kappa];
                let masked: Vec<Val> = (0..point.len())
                    .map(|k| {
                        if k < group.width {
                            Val::ZERO
                        } else {
                            above[k - group.width] * point[k]
                        }
                    })
                    .collect();
                group.high.each_ref().map(|bits| match bits.is_empty() {
                    true => Val::ZERO,
                    false => stacked_weight(&bits[..point.len()], &zeros, &masked),
                })
            })
            .collect();
        let places: Vec<&Place> = match cube {
            0 => self.columns.iter().flatten().collect(),
            _ => self.sides[cube].iter().flatten().collect(),
        };
        let mut widths: BTreeMap<Source, usize> = BTreeMap::new();
        for place in places {
            if let Place::Grouped { kappa, window, .. } = place {
                let width = widths.entry(*kappa).or_default();
                *width = (*width).max(window.len());
            }
        }
        let windows = (widths.into_iter())
            .map(|(source, width)| {
                let kappa = &self.kappas[&source].one_hot;
                let shifted = |m: usize| {
                    let coordinates: Vec<Val> = (kappa.low..=kappa.high()).map(|k| point[k + m]).collect();
                    kappa.select(&coordinates)
                };
                (source, (0..width).map(shifted).collect())
            })
            .collect();
        At {
            point: point.to_vec(),
            highs,
            windows,
        }
    }

    /// The eq weight of a block at the point of `at`, of its coordinates above its window.
    fn weight(&self, place: &Place, at: &At) -> Val {
        match place {
            Place::Fixed { bits, kappa } => {
                let zeros = vec![Val::ZERO; at.point.len()];
                stacked_weight(bits, &zeros, &masked(&self.above[kappa], &at.point))
            }
            Place::Grouped {
                group,
                kappa,
                window,
                carry,
            } => {
                let [low, high] = at.highs[*group];
                let within: Val = (window.iter().zip(&at.windows[kappa]))
                    .map(|(&bit, &x)| Val::ONE + bit + x)
                    .product();
                mux(*carry, high, low) * within
            }
        }
    }

    /// Whether a block of the stack holds `column`.
    pub fn commits(&self, column: usize) -> bool {
        self.columns[column].is_some()
    }

    /// The weight that each claim on a committed column puts on the stack at the point of `at`. The claims of one point
    /// on columns of one kappa share the eq weight of their window.
    pub fn on_stack(&self, claims: &[ColumnClaim], at: &At) -> Vec<Val> {
        let x = &at.point;
        let mut windows: Vec<(&[Val], Source, Val)> = Vec::new();
        (claims.iter())
            .map(
                |claim| match self.columns[claim.column].as_ref().expect("a committed column") {
                    Place::Fixed { bits, .. } => {
                        let point = [&claim.point[..], &vec![Val::ZERO; bits.len() - claim.point.len()]].concat();
                        stacked_weight(bits, &point, x)
                    }
                    place @ Place::Grouped { kappa, .. } => {
                        let known =
                            (windows.iter()).find(|&&(point, source, _)| point == &claim.point[..] && source == *kappa);
                        let window = match known {
                            Some(&(_, _, window)) => window,
                            None => {
                                let below = self.above[kappa].iter().map(|&above| Val::ONE + above);
                                let window = (claim.point.iter().zip(below).zip(x))
                                    .map(|((&p, below), &x)| Val::ONE + p + below * x)
                                    .product();
                                windows.push((&claim.point, *kappa, window));
                                window
                            }
                        };
                        window * self.weight(place, at)
                    }
                },
            )
            .collect()
    }

    /// The eq weight at the point of `at` of the coordinates above the window of `column`.
    pub fn above(&self, column: usize, at: &At) -> Val {
        self.weight(self.columns[column].as_ref().expect("a committed column"), at)
    }

    /// The selector of each framework block and of each table block of bus side `side` (push, pull, count) at the GKR
    /// point. The pull side has the blocks of the push side, so it takes their grouped selectors at the same point.
    pub fn bus_selectors(&self, side: usize, point: &[Val]) -> Selectors {
        if let Some((at, selectors)) = &*self.pushed.borrow()
            && side == 1
            && at == point
        {
            return selectors.clone();
        }
        let at = self.at([1, 1, 2][side], point);
        let selectors = (self.sides[side].each_ref())
            .map(|places| places.iter().map(|place| self.weight(place, &at)).collect::<Vec<_>>());
        let grouped = |place: &Place| matches!(place, Place::Grouped { .. });
        if side == 0 && self.sides[0].iter().flatten().all(grouped) {
            *self.pushed.borrow_mut() = Some((point.to_vec(), selectors.clone()));
        }
        selectors
    }
}

/// The coordinates of `point` above a window, zero inside it.
fn masked(above: &[Val], point: &[Val]) -> Vec<Val> {
    above.iter().zip(point).map(|(&above, &x)| above * x).collect()
}

/// `prod_k (1 + p_k + B_k + x_k)` with `B` the bits of a block's index. A claim on the block gives `p` its point, zero
/// past its window. The eq weight above the window has `p` zero and `x` zero inside the window.
pub fn stacked_weight(index_bits: &[Val], point: &[Val], x: &[Val]) -> Val {
    assert!(index_bits.len() == point.len() && point.len() == x.len());
    (index_bits.iter().zip(point).zip(x))
        .map(|((&bit, &p), &x)| Val::ONE + p + bit + x)
        .product()
}
