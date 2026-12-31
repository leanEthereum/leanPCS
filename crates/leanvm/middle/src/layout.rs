// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The columns and copy blocks read by the middle verifier.

use leanvm_statement::field::K;
use packed_chi::{LANES, Packs};
use pcs_claim::lean_pcs::{MIN_VARIABLES, Root};
use std::cmp::Reverse;

/// The first proof stack, the second proof stack and the fixed stack, in claim order.
pub const C1: usize = 0;
pub const C2: usize = 1;
pub const F: usize = 2;

/// `C1`'s slot of the raw lanes, after the five columns of `B`. Lane `l` (an input lane for `l < 25`, the output lane
/// `l - 25` else) of call `c` is its row `l · calls + c`.
pub const RAW_SLOT: usize = 5;
/// The slot variables of `B(0) … B(4)` and the raw lanes in `C1`.
pub const SLOT_VARS: usize = 3;

/// Each call has 25 input ports followed by 25 output ports.
pub const PORTS: usize = 2 * LANES;

/// The four public-input words precede the bytecode point.
pub const INPUT_PORTS: usize = 4;

/// A column of `2^vars` words of `K` at `offset` of stack `stack`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Column {
    pub stack: usize,
    pub offset: usize,
    pub vars: usize,
}

/// The three limb columns of an element of `E`, starting with `c0`.
pub type Limbs = [Column; 3];

/// A copy block spans `2^vars` positions from `offset`. Its value is `Σ_j y^j value[j]`. The fixed stack holds its
/// wiring tags and `C2` holds `b` and `q`.
#[derive(Clone, Debug)]
pub struct Block {
    pub offset: u64,
    pub vars: usize,
    pub value: Vec<Column>,
    pub sigma: Column,
    pub b: Limbs,
    pub q: Limbs,
}

/// The record table holds `2^(vars+1)` rows. The fixed stack holds shuffle numbers. Stack `C1` holds both fields and
/// the second-half ordinals. Shuffle tags start at `offset`. Stack `C2` holds `b` and `q`.
#[derive(Clone, Debug)]
pub struct Records {
    pub vars: usize,
    pub lev: Column,
    pub fields: [Limbs; 2],
    pub ord: Column,
    pub offset: u64,
    pub b: Limbs,
    pub q: Limbs,
}

/// What the verifier knows of a setup.
#[derive(Clone, Debug)]
pub struct Layout {
    pub packs: Packs,
    pub gate_vars: usize,
    /// The gate table's operands `a, b, c, d`, in `C1`.
    pub operands: [Limbs; 4],
    /// The pack table's limbs, in `C1`.
    pub pack: Limbs,
    /// The masks of the word operands, in `F`.
    pub masks: [Column; 4],
    /// `Q_W`, in `C2`.
    pub quotient: Limbs,
    /// The lanes in basis `B` and as values, in `C1`.
    pub lanes: Vec<Column>,
    pub raw: Vec<Column>,
    pub blocks: Vec<Block>,
    pub records: Records,
    /// The first public port and the tag of `σ` of each port.
    pub public: u64,
    pub ports: Vec<K>,
    pub bytecode: Column,
    /// Each stack's variables.
    pub stacks: [usize; 3],
    /// `F`'s root.
    pub fixed: Root,
}

impl Layout {
    /// The row variables of the joint sumcheck, `d`.
    pub fn rows(&self) -> usize {
        self.packs.row_vars()
    }

    /// The slot count covers the longest stack beyond the row variables and the three slot variables of `B`.
    pub fn slots(&self) -> usize {
        (self.stacks.iter().max().expect("three stacks") - self.rows()).max(SLOT_VARS)
    }
}

/// The variables of a table of `count` rows.
pub(crate) fn bits(count: usize) -> usize {
    count.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Columns of `2^sizes[i]` words from `start` on, the largest first, each aligned to its size, and the end.
pub(crate) fn place(stack: usize, start: usize, sizes: &[usize]) -> (Vec<Column>, usize) {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|&i| Reverse(sizes[i]));
    let mut columns = vec![
        Column {
            stack,
            offset: 0,
            vars: 0
        };
        sizes.len()
    ];
    let mut offset = start;
    for i in order {
        offset = offset.next_multiple_of(1 << sizes[i]);
        columns[i] = Column {
            stack,
            offset,
            vars: sizes[i],
        };
        offset += 1 << sizes[i];
    }
    (columns, offset)
}

/// The variables of a stack of `end` words.
pub fn stack_vars(end: usize) -> usize {
    bits(end).max(MIN_VARIABLES)
}

/// Four gate operands, the lanes and the four pack blocks precede the constants.
pub(crate) const CONSTANT_BLOCK: usize = 4 + PORTS + 4;
