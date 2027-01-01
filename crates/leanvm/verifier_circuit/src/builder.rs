// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The builder records arithmetic over `E` as gates and Keccak-f over words of `K` as permutation calls. A run
//! produces both the circuit and its witness. The order of operations fixes the wiring.

use leanvm_rec_1::circuit::{Cell, Circuit, Ext, Gate, Permutation, Shuffle};
use leanvm_verifier::E;
use leanvm_verifier::keccak::STATE_LANES;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign};

/// The cells of the constant words 0 and 1.
const ZERO: Cell = 0;
const ONE: Cell = 1;
const ZERO_EXT: Ext = [ZERO; 3];
const ONE_EXT: Ext = [ONE, ZERO, ZERO];

struct Builder {
    circuit: Circuit,
    values: Vec<u64>,
    constants: HashMap<u64, Cell>,
    /// The forest of the cells that an equality joins, each root the least cell of its tree.
    parent: Vec<Cell>,
}

impl Builder {
    fn new() -> Self {
        let mut builder = Self {
            circuit: Circuit::default(),
            values: Vec::new(),
            constants: HashMap::new(),
            parent: Vec::new(),
        };
        assert_eq!([0, 1].map(|word| builder.constant(word)), [ZERO, ONE]);
        builder
    }

    fn cell(&mut self, value: u64) -> Cell {
        let cell = self.values.len() as Cell;
        self.values.push(value);
        self.parent.push(cell);
        cell
    }

    fn constant(&mut self, word: u64) -> Cell {
        if let Some(&cell) = self.constants.get(&word) {
            return cell;
        }
        let cell = self.cell(word);
        self.constants.insert(word, cell);
        cell
    }

    fn root(&mut self, cell: Cell) -> Cell {
        let parent = self.parent[cell as usize];
        if parent == cell {
            return cell;
        }
        let root = self.root(parent);
        self.parent[cell as usize] = root;
        root
    }

    fn join(&mut self, left: Cell, right: Cell) {
        let (left, right) = (self.root(left), self.root(right));
        self.parent[left.max(right) as usize] = left.min(right);
    }

    /// The builder replaces each cell by its root, discards unread gates, fuses single-use products into additions and
    /// renumbers the remaining cells. Constant pins follow their cells. The third result is the recorded cell of each
    /// witness word.
    fn finish(mut self) -> (Circuit, Vec<u64>, Vec<Cell>) {
        for cell in 0..self.parent.len() as Cell {
            self.root(cell);
        }
        let root = |cell: Cell| self.parent[cell as usize];
        let mut circuit = renumber(&self.circuit, root);
        let pins: Vec<(Cell, u64)> = self.constants.iter().map(|(&word, &cell)| (root(cell), word)).collect();
        let constants: HashSet<Cell> = pins.iter().map(|&(cell, _)| cell).collect();
        circuit.gates = live(&circuit, &constants, self.values.len());
        circuit.gates = fuse(&circuit, &constants, self.values.len());
        let uses = uses(&circuit, self.values.len());
        let mut index = vec![Cell::MAX; uses.len()];
        let mut witness = Vec::new();
        let mut cells = Vec::new();
        for cell in (0..uses.len()).filter(|&cell| uses[cell] > 0) {
            index[cell] = witness.len() as Cell;
            witness.push(self.values[cell]);
            cells.push(cell as Cell);
        }
        let mut circuit = renumber(&circuit, |cell| index[cell as usize]);
        circuit.cells = witness.len();
        circuit.constants = (pins.iter())
            .filter(|&&(cell, _)| uses[cell as usize] > 0)
            .map(|&(cell, word)| (index[cell as usize], word))
            .collect();
        circuit.constants.sort_unstable();
        (circuit, witness, cells)
    }
}

/// The gates, permutations, shuffles and public cells of `circuit` on the cells `f` gives.
fn renumber(circuit: &Circuit, f: impl Fn(Cell) -> Cell) -> Circuit {
    Circuit {
        source: None,
        cells: 0,
        permutations: (circuit.permutations.iter())
            .map(|call| Permutation {
                input: call.input.map(&f),
                output: call.output.map(&f),
            })
            .collect(),
        gates: (circuit.gates.iter())
            .map(|g| Gate {
                a: g.a.map(&f),
                b: g.b.map(&f),
                c: g.c.map(&f),
                d: g.d.map(&f),
            })
            .collect(),
        shuffles: (circuit.shuffles.iter())
            .map(|shuffle| {
                let records = |list: &[[Ext; 2]]| list.iter().map(|record| record.map(|ext| ext.map(&f))).collect();
                Shuffle {
                    from: records(&shuffle.from),
                    to: records(&shuffle.to),
                }
            })
            .collect(),
        constants: Vec::new(),
        public: circuit.public.iter().map(|&cell| f(cell)).collect(),
    }
}

/// How many times the gates, the permutations, the shuffles and the public values read each cell.
fn uses(circuit: &Circuit, cells: usize) -> Vec<u32> {
    let mut uses = vec![0; cells];
    let slots = circuit.gates.iter().flat_map(Gate::operands).flatten();
    let lanes = circuit
        .permutations
        .iter()
        .flat_map(|call| call.input.into_iter().chain(call.output));
    let records = (circuit.shuffles.iter())
        .flat_map(|shuffle| shuffle.from.iter().chain(&shuffle.to))
        .flat_map(|record| record.iter().flatten().copied());
    for cell in slots.chain(lanes).chain(records).chain(circuit.public.iter().copied()) {
        uses[cell as usize] += 1;
    }
    uses
}

fn in_k(ext: Ext) -> bool {
    ext[1] == ZERO && ext[2] == ZERO
}

/// Each output limb belongs to this gate if it has exactly `reads` other uses. Gates on `K` can also share their zero
/// high limbs.
fn owns_output(gate: &Gate, constants: &HashSet<Cell>, uses: &[u32], reads: u32) -> bool {
    (gate.d.iter().enumerate()).all(|(limb, cell)| {
        if constants.contains(cell) {
            limb > 0 && *cell == ZERO && in_k(gate.a) && in_k(gate.b) && in_k(gate.c)
        } else {
            uses[*cell as usize] == 1 + reads
        }
    })
}

/// A reverse pass removes gates whose outputs have no other use.
fn live(circuit: &Circuit, constants: &HashSet<Cell>, cells: usize) -> Vec<Gate> {
    let mut uses = uses(circuit, cells);
    let mut keep = vec![true; circuit.gates.len()];
    for (index, gate) in circuit.gates.iter().enumerate().rev() {
        if owns_output(gate, constants, &uses, 0) {
            keep[index] = false;
            gate.operands()
                .into_iter()
                .flatten()
                .for_each(|cell| uses[cell as usize] -= 1);
        }
    }
    (circuit.gates.iter().zip(keep))
        .filter(|(_, keep)| *keep)
        .map(|(gate, _)| *gate)
        .collect()
}

/// The gates with each product `p = a b` that exactly one addition `p + c` reads fused into the gate `a b + c`.
fn fuse(circuit: &Circuit, constants: &HashSet<Cell>, cells: usize) -> Vec<Gate> {
    let uses = uses(circuit, cells);
    let product: HashMap<Ext, usize> = (circuit.gates.iter().enumerate())
        .filter(|(_, g)| g.c == ZERO_EXT)
        .map(|(index, g)| (g.d, index))
        .collect();
    let mut gates: Vec<Option<Gate>> = circuit.gates.iter().copied().map(Some).collect();
    for index in 0..gates.len() {
        let gate = gates[index].expect("only an earlier product can fuse into an addition");
        if gate.b != ONE_EXT {
            continue;
        }
        for (read, other) in [(gate.a, gate.c), (gate.c, gate.a)] {
            let Some(&from) = product.get(&read) else {
                continue;
            };
            let Some(p) = gates[from].take_if(|p| owns_output(p, constants, &uses, 1)) else {
                continue;
            };
            gates[index] = Some(Gate {
                a: p.a,
                b: p.b,
                c: other,
                d: gate.d,
            });
            break;
        }
    }
    gates.into_iter().flatten().collect()
}

thread_local! {
    static BUILDER: RefCell<Option<Builder>> = const { RefCell::new(None) };
}

fn with<R>(f: impl FnOnce(&mut Builder) -> R) -> R {
    BUILDER.with_borrow_mut(|builder| f(builder.as_mut().expect("inside `record`")))
}

/// Returns the result of `f` and the builder of its run.
fn run<R>(f: impl FnOnce() -> R) -> (R, Builder) {
    BUILDER.set(Some(Builder::new()));
    let result = f();
    (result, BUILDER.take().expect("a builder"))
}

/// Returns the result of `f` with its circuit and witness.
pub fn record<R>(f: impl FnOnce() -> R) -> (R, Circuit, Vec<u64>) {
    let (result, builder) = run(f);
    let (circuit, witness, _) = builder.finish();
    (result, circuit, witness)
}

/// Returns the result of `f` with its circuit and the recorded cell of each witness word, for [`replay`].
pub fn record_cells<R>(f: impl FnOnce() -> R) -> (R, Circuit, Vec<Cell>) {
    let (result, builder) = run(f);
    let (circuit, _, cells) = builder.finish();
    (result, circuit, cells)
}

/// Returns the result of `f` with the values of its run at `cells`. For a run of the circuit of [`record_cells`], these
/// are the witness of [`record`], with no circuit made.
pub fn replay<R>(cells: &[Cell], f: impl FnOnce() -> R) -> (R, Vec<u64>) {
    let (result, builder) = run(f);
    let witness = cells.iter().map(|&cell| builder.values[cell as usize]).collect();
    (result, witness)
}

/// A word of `K` in a cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word(Cell);

impl Word {
    pub fn constant(word: u64) -> Self {
        Self(with(|b| b.constant(word)))
    }

    /// A free word holds a proof word or a hint for a constraint.
    pub fn free(value: u64) -> Self {
        Self(with(|b| b.cell(value)))
    }

    pub fn value(self) -> u64 {
        with(|b| b.values[self.0 as usize])
    }

    /// The word is the next public value.
    pub fn public(self) {
        with(|b| b.circuit.public.push(self.0));
    }
}

/// `Keccak-f[1600]` of the lanes `input`. A call on constants is evaluated here and emits nothing.
pub fn keccak_f(input: [Word; STATE_LANES]) -> [Word; STATE_LANES] {
    let mut state = input.map(Word::value);
    keccak256::keccak_f(&mut state);
    if with(|b| {
        input
            .iter()
            .all(|word| b.constants.get(&b.values[word.0 as usize]) == Some(&word.0))
    }) {
        return state.map(Word::constant);
    }
    let output = state.map(Word::free);
    with(|b| {
        b.circuit.permutations.push(Permutation {
            input: input.map(|word| word.0),
            output: output.map(|word| word.0),
        })
    });
    output
}

/// A shuffle constrains the new records to be a permutation of `rows`. The witness puts row `i` at `dest[i]`.
pub fn shuffle(rows: &[[Val; 2]], dest: &[usize]) -> Vec<[Val; 2]> {
    let mut values = vec![[E::ZERO; 2]; rows.len()];
    for (row, &at) in rows.iter().zip(dest) {
        values[at] = row.map(Val::value);
    }
    let to: Vec<[Val; 2]> = values.into_iter().map(|record| record.map(Val::free)).collect();
    let records = |list: &[[Val; 2]]| list.iter().map(|record| record.map(Val::ext)).collect();
    let shuffle = Shuffle {
        from: records(rows),
        to: records(&to),
    };
    with(|b| b.circuit.shuffles.push(shuffle));
    to
}

/// A gate checks three bits at once. For `v = (b_0, b_1, b_2)` in `E`, the identity `v^2 + (b_0, b_2, b_1) = (0, 0,
/// b_2)` holds exactly when each limb is zero or one.
pub fn booleans(values: &[bool]) -> Vec<Val> {
    let bits: Vec<Word> = values.iter().map(|&bit| Word::free(u64::from(bit))).collect();
    let zero = Word::constant(0);
    for three in bits.chunks(3) {
        let [b0, b1, b2] = [0, 1, 2].map(|i| three.get(i).copied().unwrap_or(zero));
        let v = Val::from_limbs([b0, b1, b2]);
        (v * v + Val::from_limbs([b0, b2, b1])).assert_eq(Val::from_limbs([zero, zero, b2]));
    }
    bits.into_iter().map(Val::from).collect()
}

/// Computes `sum_j bits[j] x^(from + j)` by packing groups of three bits in separate limbs. Their limb sums have
/// weights `1`, `x` and `x^2`.
pub fn pack(bits: &[Val], from: usize) -> Val {
    assert!(from + bits.len() <= 64);
    let zero = Word::constant(0);
    let x = |power: usize| Val::from(E::new(1 << power, 0, 0));
    let limbs: Val = (bits.chunks(3).enumerate())
        .map(|(t, three)| {
            let word = |i: usize| three.get(i).map_or(zero, |bit| bit.limbs()[0]);
            Val::from_limbs([0, 1, 2].map(word)) * x(from + 3 * t)
        })
        .sum();
    let [l0, l1, l2] = limbs.limbs();
    Val::from(l0) + Val::from(l1) * x(1) + Val::from(l2) * x(2)
}

/// The bits `from..64` of `word`, each checked to be 0 or 1, with `word` checked to be `sum_j bit_j x^j`. So the bits
/// below `from` are zero.
pub fn bits(word: Word, from: usize) -> Vec<Val> {
    let bits = booleans(&(from..64).map(|j| word.value() >> j & 1 == 1).collect::<Vec<_>>());
    pack(&bits, from).assert_eq(Val::from(word));
    bits
}

/// A scalar holds a constant or three cells with a constant offset. An offset costs no gate until an operation needs
/// its limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Val {
    cells: Option<Ext>,
    offset: E,
}

impl Val {
    pub const ZERO: Self = Self::constant(E::ZERO);
    pub const ONE: Self = Self::constant(E::ONE);

    pub const fn constant(value: E) -> Self {
        Self {
            cells: None,
            offset: value,
        }
    }

    /// A free scalar holds a proof scalar or a hint for a constraint.
    pub fn free(value: E) -> Self {
        Self::from_limbs([value.c0, value.c1, value.c2].map(Word::free))
    }

    pub fn from_limbs(limbs: [Word; 3]) -> Self {
        Self {
            cells: Some(limbs.map(|word| word.0)),
            offset: E::ZERO,
        }
    }

    /// Its limbs as words, through a gate if it has an offset.
    pub fn limbs(self) -> [Word; 3] {
        self.ext().map(Word)
    }

    pub fn value(self) -> E {
        let cells = self.cells.map_or(E::ZERO, |[c0, c1, c2]| {
            with(|b| E::new(b.values[c0 as usize], b.values[c1 as usize], b.values[c2 as usize]))
        });
        cells + self.offset
    }

    pub fn square(self) -> Self {
        self * self
    }

    /// The constraint `self = other`, a copy constraint on their cells.
    pub fn assert_eq(self, other: Self) {
        let offset = self.offset + other.offset;
        let (left, right) = match (self.cells, other.cells) {
            (None, None) => return assert_eq!(offset, E::ZERO, "an equality of constants that fails for each proof"),
            (Some(x), None) | (None, Some(x)) => (x, Self::constant(offset).ext()),
            (Some(x), Some(y)) => (x, Self { cells: Some(y), offset }.ext()),
        };
        with(|b| left.into_iter().zip(right).for_each(|(l, r)| b.join(l, r)));
    }

    /// An inverse hint must multiply by this value to give one.
    pub fn assert_nonzero(self) {
        (self * Self::free(self.value().inv())).assert_eq(Self::ONE);
    }

    /// Constants have pinned cells. Materializing a nonzero offset takes a gate.
    fn ext(self) -> Ext {
        match self.cells {
            None => with(|b| [self.offset.c0, self.offset.c1, self.offset.c2].map(|word| b.constant(word))),
            Some(cells) if self.offset == E::ZERO => cells,
            Some(cells) => gate(cells, ONE_EXT, Self::constant(self.offset).ext()),
        }
    }
}

/// The gate `d = a b + c` and its new cells `d`. A limb of `d` is the zero cell where each operand lies in `K`.
fn gate(a: Ext, b: Ext, c: Ext) -> Ext {
    with(|builder| {
        let value = |[c0, c1, c2]: Ext| {
            let word = |cell: Cell| builder.values[cell as usize];
            E::new(word(c0), word(c1), word(c2))
        };
        let d = value(a) * value(b) + value(c);
        let d = if in_k(a) && in_k(b) && in_k(c) {
            [builder.cell(d.c0), ZERO, ZERO]
        } else {
            [d.c0, d.c1, d.c2].map(|word| builder.cell(word))
        };
        builder.circuit.gates.push(Gate { a, b, c, d });
        d
    })
}

/// One gate `m x + p` on the word `x`, with a fresh output even where the operators would fold it.
pub fn lane_gate(m: Val, x: Word, p: Val) -> Word {
    Word(gate(m.ext(), [x.0, ZERO, ZERO], p.ext())[0])
}

impl leanvm_statement::scalar::Scalar for Val {
    fn constant(value: leanvm_statement::field::E) -> Self {
        Self::constant(E::new(value.c0, value.c1, value.c2))
    }

    fn bits(self, shift: usize, width: usize) -> Self {
        assert!(shift < 64);
        let low = self.limbs()[0];
        self.assert_eq(Self::from(low));
        let digits = bits(low, 0);
        pack(&digits[shift..shift + width.min(64 - shift)], 0)
    }
}

impl From<Word> for Val {
    fn from(word: Word) -> Self {
        Self::from_limbs([word, Word(ZERO), Word(ZERO)])
    }
}

impl From<E> for Val {
    fn from(value: E) -> Self {
        Self::constant(value)
    }
}

impl Default for Val {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Add for Val {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let offset = self.offset + rhs.offset;
        let cells = match (self.cells, rhs.cells) {
            (Some(left), Some(right)) if left == right => None,
            (Some(left), Some(right)) => Some(gate(left, ONE_EXT, right)),
            (cells, None) | (None, cells) => cells,
        };
        Self { cells, offset }
    }
}

impl Mul for Val {
    type Output = Self;
    /// `(x + k) (y + l) = x y + l x + k y + k l`, in one gate where a side is a constant or an offset is 1.
    fn mul(self, rhs: Self) -> Self {
        let (k, l) = (self.offset, rhs.offset);
        match (self.cells, rhs.cells) {
            (None, None) => Self::constant(k * l),
            (None, Some(_)) => rhs * self,
            (Some(_), None) if l == E::ZERO => Self::ZERO,
            (Some(_), None) if l == E::ONE => self,
            (Some(x), None) => Self {
                cells: Some(gate(x, Self::constant(l).ext(), ZERO_EXT)),
                offset: k * l,
            },
            (Some(x), Some(y)) if k == E::ZERO && l == E::ZERO => Self::from_cells(gate(x, y, ZERO_EXT)),
            (Some(x), Some(y)) if k == E::ZERO && l == E::ONE => Self::from_cells(gate(x, y, x)),
            (Some(x), Some(y)) if k == E::ONE && l == E::ZERO => Self::from_cells(gate(x, y, y)),
            (Some(_), Some(_)) if k == E::ZERO => self * Self::from_cells(rhs.ext()),
            (Some(_), Some(_)) => Self::from_cells(self.ext()) * rhs,
        }
    }
}

impl Val {
    fn from_cells(cells: Ext) -> Self {
        Self {
            cells: Some(cells),
            offset: E::ZERO,
        }
    }
}

impl AddAssign for Val {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl MulAssign for Val {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for Val {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl<'a> Sum<&'a Val> for Val {
    fn sum<I: Iterator<Item = &'a Val>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for Val {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

#[cfg(test)]
mod tests {
    use crate::builder::{Val, Word, record, shuffle};
    use leanvm_rec_1::circuit::Violation;
    use leanvm_verifier::E;

    /// A free cell that joins a constant made after it keeps the constant's pin, so another value breaks it.
    #[test]
    fn a_joined_constant_keeps_its_pin() {
        for value in [42, 41] {
            let ((), circuit, witness) = record(|| {
                let word = Word::free(value);
                word.public();
                Val::from(word).assert_eq(Val::from(E::new(42, 0, 0)));
            });
            assert!(circuit.constants.contains(&(circuit.public[0], 42)));
            let check = circuit.check(&witness, &[value]);
            assert!(if value == 42 {
                check.is_ok()
            } else {
                matches!(check, Err(Violation::Constant(_)))
            });
        }
    }

    /// A shuffle holds for the moved records, and a changed limb of a record breaks it.
    #[test]
    fn a_shuffle_states_a_permutation() {
        let ((), circuit, mut witness) = record(|| {
            let rows: Vec<[Val; 2]> = (0..5)
                .map(|i| [Val::free(E::new(i, 0, 0)), Val::free(E::new(0, i, 7))])
                .collect();
            shuffle(&rows, &[3, 0, 4, 1, 2]);
        });
        assert_eq!(circuit.check(&witness, &[]), Ok(()));
        witness[circuit.shuffles[0].to[0][1][2] as usize] ^= 1;
        assert_eq!(circuit.check(&witness, &[]), Err(Violation::Shuffle(0)));
    }
}
