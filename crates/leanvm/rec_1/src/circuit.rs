// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pi1 circuit has word cells, Keccak-f[1600] calls, gates `d = a b + c` over `E`, record shuffles and pins
//! to constants and public values. Shared cell indices impose equality.

use leanvm_verifier::keccak::STATE_LANES;
use leanvm_verifier::{Bytecode, E, TAG, keccak_hash};
use primitives::hash::keccak_f;
use std::array::from_fn;

/// The index of a word of `K` in the witness. Two uses of one cell are a copy constraint.
pub type Cell = u32;

/// An element of `E` as the cells of its three limbs, `c0` first.
pub type Ext = [Cell; 3];

/// The gate `d = a b + c` over `E`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Gate {
    pub a: Ext,
    pub b: Ext,
    pub c: Ext,
    pub d: Ext,
}

impl Gate {
    pub fn operands(&self) -> [Ext; 4] {
        [self.a, self.b, self.c, self.d]
    }
}

/// The call `output = Keccak-f[1600](input)`, a cell for each lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Permutation {
    pub input: [Cell; STATE_LANES],
    pub output: [Cell; STATE_LANES],
}

/// The statement that `to` is a permutation of `from`. A record is two operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shuffle {
    pub from: Vec<[Ext; 2]>,
    pub to: Vec<[Ext; 2]>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Circuit {
    /// The recording inputs of a stock verifier circuit. Hand-built circuits have no stock program.
    pub source: Option<StockSource>,
    pub cells: usize,
    pub permutations: Vec<Permutation>,
    pub gates: Vec<Gate>,
    pub shuffles: Vec<Shuffle>,
    /// The cells pinned to a constant word, each with its word.
    pub constants: Vec<(Cell, u64)>,
    /// The cells of the public values, in their order.
    pub public: Vec<Cell>,
}

/// The stock transcript pins this program IV. The range of height classes fixes the recorded wiring.
/// These inputs check setup consistency and do not enter the circuit serialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StockSource {
    program_iv: [u8; 32],
    range: Vec<u8>,
}

impl StockSource {
    pub fn new(program: &Bytecode, range: Vec<u8>) -> Self {
        Self {
            program_iv: program.fiat_shamir_iv(),
            range,
        }
    }

    /// Checks the range, and that the words give the IV of the recorded program. That program's bytecode was validated
    /// when its circuit was recorded.
    pub(crate) fn check(&self, words: &[u64], range: &[u8]) {
        assert_eq!(range, self.range, "the range of height classes of the recorded circuit");
        assert_eq!(
            keccak_hash(&[TAG, primitives::cast_slice(words)].concat()).0,
            self.program_iv,
            "the program of the recorded circuit"
        );
    }
}

/// The first broken constraint of a kind, by its index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    Permutation(usize),
    Gate(usize),
    Shuffle(usize),
    Constant(usize),
    Public(usize),
}

impl Circuit {
    /// Evaluates each constraint on `witness`, a word for each cell, with the public values `public`.
    pub fn check(&self, witness: &[u64], public: &[u64]) -> Result<(), Violation> {
        assert_eq!((witness.len(), public.len()), (self.cells, self.public.len()));
        let word = |cell: Cell| witness[cell as usize];
        let ext = |[c0, c1, c2]: Ext| E::new(word(c0), word(c1), word(c2));
        let keccak = |call: &Permutation| {
            let mut state = call.input.map(word);
            keccak_f(&mut state);
            state
        };
        first(
            self.permutations
                .iter()
                .map(|call| keccak(call) != call.output.map(word)),
            Violation::Permutation,
        )?;
        first(
            self.gates.iter().map(|g| ext(g.a) * ext(g.b) + ext(g.c) != ext(g.d)),
            Violation::Gate,
        )?;
        let records = |list: &[[Ext; 2]]| {
            let value = |record: &[Ext; 2]| -> [u64; 6] { from_fn(|i| word(record[i / 3][i % 3])) };
            let mut values: Vec<[u64; 6]> = list.iter().map(value).collect();
            values.sort_unstable();
            values
        };
        first(
            self.shuffles
                .iter()
                .map(|shuffle| records(&shuffle.from) != records(&shuffle.to)),
            Violation::Shuffle,
        )?;
        first(
            self.constants.iter().map(|&(cell, value)| word(cell) != value),
            Violation::Constant,
        )?;
        first(
            self.public
                .iter()
                .zip(public)
                .map(|(&cell, &value)| word(cell) != value),
            Violation::Public,
        )
    }
}

fn first(mut broken: impl Iterator<Item = bool>, violation: fn(usize) -> Violation) -> Result<(), Violation> {
    broken
        .position(|broken| broken)
        .map_or(Ok(()), |index| Err(violation(index)))
}
