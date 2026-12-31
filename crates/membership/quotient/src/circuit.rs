// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/quotient/circuit.rs: the wiring is the same; the
// gate (one χ on bits instead of a full adder on GF(4)), the SHAKE256-320 statement, the anchors with the packing of
// the public words and the random rows' shapes are new; the gate's roles swapped (`docs/membership.md`).
// MIT OR Apache-2.0; see AGENTS.md.
//! Rows of one gate and the permutation that wires them, and the circuit of the membership statement.
//!
//! **The gate.** A row has four cells, `X, Y, C, V`, and says `V = Y + C + X·C`. On bits that is
//! `Y ⊕ (C ∧ ¬X)`: Keccak's χ when `(X, Y, C)` are `(a[x+1], a[x], a[x+2])`, an XOR when `X = 0`, a NOT when
//! `X = 0, Y = 1`. A free input bit is a row whose three inputs are wired to its own output, so the gate reads
//! `v = v + v + v^2`, that is `v^2 = v`. Every other row reads constants or rows before it, and the gate sends
//! bits to bits: by induction every cell is a bit, and the one the circuit computes.
//!
//! The product is of the row's first cell `X` (role 0) and `C` (role 2), the rest is `V + Y`. v5z ([`crate::v5z`])
//! relabels the circuit on the half domain.
//!
//! **The public values** are five `K`-words, the frame's message ([`crate::statement::Statement::words`]), each
//! packed from its 64 bits by 63 rows of Horner's rule (`(X, Y, C) = (3, b, acc)`: `V = b + 2 acc`, `2` the
//! generator of `K`'s polynomial basis, so the word is the number its bits spell), built after every other row. The
//! first [`PUBLIC_ROWS`] rows are **anchors**: anchor `k` is `(0, 0, s_k)`, its `C` cell on the cycle of `s_k`, the
//! packed word `k` for `k < 5`, then the constants `0`, `1` and `3`; its output `V = s_k` reads nothing else. The
//! verifier pins the anchors' `V` cells to those values ([`pinned_cell`], [`crate::v5z::verifier`]); with the
//! anchor's gate that pins its `C` cell ([`anchor_cell`]), and every cell on its cycle.
//!
//! **Soundness** asks a condition of the wiring, v5z's pole condition
//! ([`crate::v5z::circuit::pole_condition_holds`]), which the membership circuit meets.
//!
//! **The random rows**, the last [`RANDOM_ROWS`], are rows of two free cells ([`Src::Free`], each its own cycle), of
//! three shapes in turn ([`RandomShape`]). The earlier membership protocol (`docs/membership.md`) filled
//! them with random words; v5z makes them, as every row from [`Circuit::used_rows`] on, padding rows
//! ([`crate::v5z::circuit`]). They stay in the circuit's wiring, which its Lean transcription reads
//! (`formal/LeanPCS/Spec/Membership/Circuit.lean`).

use primitives::field::F64;
use primitives::hash::{PI, RC, RHO, ROUNDS, STATE_LANES};

use crate::statement::{DEPTH, HASH_BYTES, MSG_TAG, MSG_WORDS, NODE_TAG, Secret, X_TAG, XH_BYTES, tag32};

/// The anchor rows, the first rows of the circuit: one a public word, then one a constant (`0`, `1`, `3`).
pub const PUBLIC_ROWS: usize = PUBLIC_WORDS + 3;
/// The public `K`-words, of [`WORD_BITS`] bits each.
pub const PUBLIC_WORDS: usize = MSG_WORDS;
pub const WORD_BITS: usize = 64;
/// The constant the packing rows read as `X`: `V = Y + C + 3 C = Y + 2 C`.
pub const THREE: F64 = F64(3);

/// Anchor `k`'s `C` cell, on the cycle of the value it anchors.
pub const fn anchor_cell(k: usize) -> usize {
    4 * k + 2
}

/// The cell the verifier pins for anchor `k`: its `V` cell (a fixed point of the wiring; the anchor's gate
/// `V = C` carries the pin to [`anchor_cell`]).
pub const fn pinned_cell(k: usize) -> usize {
    4 * k + 3
}

/// The values of the anchors' cells: the public words, then the constants `0`, `1`, `3`.
pub fn anchor_values(words: &[F64; PUBLIC_WORDS]) -> [F64; PUBLIC_ROWS] {
    std::array::from_fn(|k| match k {
        _ if k < PUBLIC_WORDS => words[k],
        _ if k == PUBLIC_WORDS => F64::ZERO,
        _ if k == PUBLIC_WORDS + 1 => F64::ONE,
        _ => THREE,
    })
}

/// The membership circuit's rows: `2^LOG_ROWS`.
pub const LOG_ROWS: usize = 22;

/// The random rows ([`self`]): idle rows the builder turns into rows of two free cells, the last ones of the circuit.
pub const RANDOM_ROWS: usize = 16;

/// The shapes of the random rows, `(X, Y, C, V)` for the words `(r, s)`; a witness leaves them zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RandomShape {
    /// `(0, r, s, r + s)`.
    Sum,
    /// `(s, r, 0, r)`.
    Select,
    /// `(1, r, s, r)`.
    Pass,
}

impl RandomShape {
    /// The shape of the `k`-th random row.
    pub fn of(k: usize) -> Self {
        [Self::Sum, Self::Select, Self::Pass][k % 3]
    }

    fn row(self) -> Row {
        let (x, y, c) = match self {
            Self::Sum => (Src::Zero, Src::Free, Src::Free),
            Self::Select => (Src::Free, Src::Free, Src::Zero),
            Self::Pass => (Src::One, Src::Free, Src::Free),
        };
        Row { x, y, c }
    }
}

/// What a cell reads: a constant, row `r`'s `V` cell, wire `i`, or nothing (a free cell, its own cycle).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Src {
    Zero,
    One,
    /// The constant [`THREE`], which the packing rows read.
    Three,
    Row(u32),
    /// A value that no row outputs: the cells reading it are one cycle, with no `V` cell ([`Builder::wire`]).
    Wire(u32),
    /// A cell on a cycle of its own: any value (the random rows').
    Free,
}

impl Src {
    /// The constant bit `b`.
    pub fn bit(b: bool) -> Self {
        if b { Src::One } else { Src::Zero }
    }
}

/// One gate: `V = Y + C + X·C`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub x: Src,
    pub y: Src,
    pub c: Src,
}

const IDLE: Row = Row {
    x: Src::Zero,
    y: Src::Zero,
    c: Src::Zero,
};

/// The gate on bits: `y ⊕ (c ∧ ¬x)`.
fn gate_bits(x: u8, y: u8, c: u8) -> u8 {
    y ^ (c & !x & 1)
}

/// A lane of 64 wires, bit `z` at index `z`.
type Lane = [Src; 64];
type State = [Lane; STATE_LANES];

pub struct Circuit {
    pub log_rows: usize,
    /// Rows the gates use, the public ones included; the rest are idle.
    pub used_rows: usize,
    pub rows: Vec<Row>,
    /// The rows that are free input bits, in the order [`Circuit::cells`] takes them.
    pub inputs: Vec<u32>,
    /// Each cell's successor on its cycle. Cell `4 r + role`, the roles `X, Y, C, V`.
    pub sigma: Vec<u32>,
    /// The packing rows `[start, start + len)`: `K`-valued, evaluated by [`Circuit::cells`] over `K`.
    pub packing: (usize, usize),
    /// The wires ([`Src::Wire`]).
    pub wires: usize,
}

pub struct Builder {
    rows: Vec<Row>,
    inputs: Vec<u32>,
    /// Pairs of sources asserted equal ([`Builder::assert_eq`]): their cycles are merged at [`Builder::finish`].
    equal: Vec<(Src, Src)>,
    wires: u32,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    /// A builder holding the anchor rows (made at [`Builder::finish`]).
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// [`Builder::new`], room made for `rows` rows.
    pub fn with_capacity(rows: usize) -> Self {
        let mut all = Vec::with_capacity(rows.max(PUBLIC_ROWS));
        all.resize(PUBLIC_ROWS, IDLE);
        Self {
            rows: all,
            inputs: Vec::new(),
            equal: Vec::new(),
            wires: 0,
        }
    }

    /// Asserts that two sources hold the same value: [`Builder::finish`] puts the cells reading them on one cycle of
    /// the wiring, so the copy argument forces their values equal. A merged cycle keeps the unowned output cells of
    /// its sources, so the pole condition still peels it (`half::peel`), unless every source is an anchor's pinned
    /// output (`Src::Row(r)`, `r < 8`), which [`Index::new`](crate::v5z::index::Index::new) refuses. A free source
    /// cannot be asserted.
    pub fn assert_eq(&mut self, a: Src, b: Src) {
        assert!(a != Src::Free && b != Src::Free, "a free cell is on a cycle of its own");
        if a != b {
            self.equal.push((a, b));
        }
    }

    /// Rows used so far, the public ones included.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn row(&mut self, x: Src, y: Src, c: Src) -> Src {
        self.rows.push(Row { x, y, c });
        Src::Row(self.rows.len() as u32 - 1)
    }

    /// A free bit: a row reading its own output three times, which the gate then makes `0` or `1`.
    pub fn input(&mut self) -> Src {
        let at = Src::Row(self.rows.len() as u32);
        self.inputs.push(self.rows.len() as u32);
        self.row(at, at, at)
    }

    /// A free cell: a row `(0, self, 0)`, `V = V`, any `K` value, which an assertion must pin ([`Builder::assert_eq`]).
    pub fn cell(&mut self) -> Src {
        let at = Src::Row(self.rows.len() as u32);
        self.row(Src::Zero, at, Src::Zero)
    }

    /// A wire: no row, any `K` value, which the rows reading it must pin.
    pub fn wire(&mut self) -> Src {
        self.wires += 1;
        Src::Wire(self.wires - 1)
    }

    /// `x`'s hash ([`crate::statement::xh`]): [`Gates::shake`] of `tag32("membership-x") | x` to 80 bytes, one
    /// Keccak-f; the leaf its first 40 bytes, `y` its last 40.
    pub fn xh(&mut self, x: &[Src]) -> (Vec<Src>, Vec<Src>) {
        let mut leaf = self.shake(&[&constant_bytes(&tag32(X_TAG))[..], x].concat(), XH_BYTES);
        let y = leaf.split_off(8 * HASH_BYTES);
        (leaf, y)
    }

    /// Close the circuit on `2^log_rows` rows, `public[J][j]` being bit `j` of public word `J`: the packing rows
    /// after every row built, the anchors in the first [`PUBLIC_ROWS`] rows, the random rows last.
    pub fn finish(mut self, log_rows: usize, public: &[Vec<Src>; PUBLIC_WORDS]) -> Circuit {
        assert!(public.iter().all(|word| word.len() == WORD_BITS));
        let n = 1 << log_rows;
        let packing_start = self.rows.len();
        let mut words = [Src::Zero; PUBLIC_WORDS];
        for (word, bits) in words.iter_mut().zip(public) {
            let mut acc = bits[WORD_BITS - 1];
            for &bit in bits[..WORD_BITS - 1].iter().rev() {
                acc = self.row(Src::Three, bit, acc);
            }
            *word = acc;
        }
        let packing = (packing_start, self.rows.len() - packing_start);
        let used_rows = self.rows.len();
        assert!(used_rows <= n, "{used_rows} rows");
        let sources = [&words[..], &[Src::Zero, Src::One, Src::Three]].concat();
        for (row, &c) in self.rows[..PUBLIC_ROWS].iter_mut().zip(&sources) {
            *row = Row {
                x: Src::Zero,
                y: Src::Zero,
                c,
            };
        }
        assert!(used_rows + RANDOM_ROWS <= n, "room for the random rows");
        self.rows.resize(n, IDLE);
        for (k, r) in (n - RANDOM_ROWS..n).rev().enumerate() {
            self.rows[r] = RandomShape::of(k).row();
        }

        // A cycle is a source and the cells reading it, in cell order.
        const NONE: u32 = u32::MAX;
        let slot = |src: Src| match src {
            Src::Zero => Some(0),
            Src::One => Some(1),
            Src::Three => Some(2),
            Src::Row(r) => Some(3 + r as usize),
            Src::Wire(i) => Some(n + 3 + i as usize),
            Src::Free => None,
        };
        let slots = n + 3 + self.wires as usize;
        // The equalities asserted: a union-find over the slots, each cell joining its slot's representative's cycle
        // (none asserted, as in membership: every slot its own).
        let mut rep: Vec<u32> = (0..slots as u32).collect();
        for &(a, b) in &self.equal {
            let (ra, rb) = (find(&mut rep, slot(a).unwrap()), find(&mut rep, slot(b).unwrap()));
            rep[ra.max(rb)] = ra.min(rb) as u32;
        }
        for x in 0..rep.len() {
            rep[x] = find(&mut rep, x) as u32;
        }
        let rep = |at: usize| rep[at] as usize;
        let mut first = vec![NONE; slots];
        let mut last = vec![NONE; slots];
        let mut sigma: Vec<u32> = (0..4 * n as u32).collect();
        let mut join = |at: usize, cell: u32, sigma: &mut Vec<u32>| {
            if first[at] == NONE {
                first[at] = cell;
            } else {
                sigma[last[at] as usize] = cell;
            }
            last[at] = cell;
            sigma[cell as usize] = first[at];
        };
        for r in 0..n {
            join(rep(3 + r), 4 * r as u32 + 3, &mut sigma);
        }
        for (r, row) in self.rows.iter().enumerate() {
            for (role, src) in [row.x, row.y, row.c].into_iter().enumerate() {
                if let Some(at) = slot(src) {
                    join(rep(at), (4 * r + role) as u32, &mut sigma);
                }
            }
        }
        Circuit {
            log_rows,
            used_rows,
            rows: self.rows,
            inputs: self.inputs,
            sigma,
            packing,
            wires: self.wires as usize,
        }
    }
}

/// The root of `x`'s class in a union-find's parent table, halving the path on the way.
pub(crate) fn find(parent: &mut [u32], mut x: usize) -> usize {
    while parent[x] as usize != x {
        parent[x] = parent[parent[x] as usize];
        x = parent[x] as usize;
    }
    x
}

/// Membership's gates on a store of rows: [`Gates::row`] makes one gate `V = Y + C + X·C`; the others are made of
/// it, with the constant folding that makes them cheaper: [`Builder`]'s, and the ML-DSA-87 circuit's
/// (`crates/mldsa/circuit`, whose rows carry values). On bits: χ, XOR, NOT, Keccak-f\[1600\], SHAKE256.
pub trait Gates {
    /// A gate row `(x, y, c)`: its output.
    fn row(&mut self, x: Src, y: Src, c: Src) -> Src;

    fn not(&mut self, a: Src) -> Src {
        match a {
            Src::Zero => Src::One,
            Src::One => Src::Zero,
            _ => self.row(Src::Zero, Src::One, a),
        }
    }

    fn xor(&mut self, a: Src, b: Src) -> Src {
        match (a, b) {
            (Src::Zero, v) | (v, Src::Zero) => v,
            (Src::One, v) | (v, Src::One) => self.not(v),
            _ => self.row(Src::Zero, a, b),
        }
    }

    /// `a ⊕ (¬b ∧ c)`, Keccak's χ, in one row unless a constant makes it cheaper.
    fn chi(&mut self, a: Src, b: Src, c: Src) -> Src {
        match (b, c) {
            (Src::One, _) | (_, Src::Zero) => a,
            (Src::Zero, _) => self.xor(a, c),
            (_, Src::One) => {
                let not_b = self.not(b);
                self.xor(a, not_b)
            }
            _ => self.row(b, a, c),
        }
    }

    /// Keccak-f\[1600\]: lane `x + 5y`, bit `z` of a lane at index `z`.
    fn keccak_f(&mut self, mut a: State) -> State {
        for &rc in RC.iter().take(ROUNDS) {
            // θ: the column parities, then each lane XORed with its two neighbours' columns.
            let mut c = [[Src::Zero; 64]; 5];
            for x in 0..5 {
                for z in 0..64 {
                    let mut acc = a[x][z];
                    for y in 1..5 {
                        acc = self.xor(acc, a[x + 5 * y][z]);
                    }
                    c[x][z] = acc;
                }
            }
            let mut d = [[Src::Zero; 64]; 5];
            for x in 0..5 {
                for z in 0..64 {
                    d[x][z] = self.xor(c[(x + 4) % 5][z], c[(x + 1) % 5][(z + 63) % 64]);
                }
            }
            for (i, lane) in a.iter_mut().enumerate() {
                for z in 0..64 {
                    lane[z] = self.xor(lane[z], d[i % 5][z]);
                }
            }
            // ρ and π: wiring only. Lane `i`, rotated left by `RHO[i]`, goes to `PI[i]`.
            let mut b = [[Src::Zero; 64]; STATE_LANES];
            for i in 0..STATE_LANES {
                let r = RHO[i] as usize;
                for z in 0..64 {
                    b[PI[i]][(z + r) % 64] = a[i][z];
                }
            }
            // χ: one row a bit.
            for y in 0..5 {
                for x in 0..5 {
                    for z in 0..64 {
                        a[x + 5 * y][z] =
                            self.chi(b[x + 5 * y][z], b[(x + 1) % 5 + 5 * y][z], b[(x + 2) % 5 + 5 * y][z]);
                    }
                }
            }
            // ι: a NOT where the round constant has a one.
            for z in 0..64 {
                if (rc >> z) & 1 == 1 {
                    a[0][z] = self.not(a[0][z]);
                }
            }
        }
        a
    }

    /// SHAKE256 of a message of whole bytes (its bits in byte order, low bit first), read to `out` bytes (at most the
    /// rate, 136): pad10*1 with SHAKE's suffix (`0x1F` at the message's end, `0x80` in its last block's last byte),
    /// each 136-byte block XORed into the rate, Keccak-f after each. A one-block message makes no XOR row (the state
    /// is zero).
    fn shake(&mut self, message: &[Src], out: usize) -> Vec<Src> {
        const RATE: usize = 8 * primitives::hash::RATE;
        assert!(message.len().is_multiple_of(8) && out <= primitives::hash::RATE);
        let blocks = message.len() / RATE + 1;
        let mut padded = message.to_vec();
        padded.resize(blocks * RATE, Src::Zero);
        padded[message.len()..message.len() + 5].fill(Src::One);
        padded[blocks * RATE - 1] = Src::One;
        let mut state: State = [[Src::Zero; 64]; STATE_LANES];
        for block in padded.chunks(RATE) {
            for (b, &bit) in block.iter().enumerate() {
                state[b / 64][b % 64] = self.xor(state[b / 64][b % 64], bit);
            }
            state = self.keccak_f(state);
        }
        (0..8 * out).map(|b| state[b / 64][b % 64]).collect()
    }

    /// `h40(tag, m)`: [`Gates::shake`] of `tag32 | m` to 40 bytes, the tag's bits constants.
    fn h40(&mut self, tag: &[u8], message: &[Src]) -> Vec<Src> {
        self.shake(&[&constant_bytes(&tag32(tag))[..], message].concat(), HASH_BYTES)
    }
}

impl Gates for Builder {
    fn row(&mut self, x: Src, y: Src, c: Src) -> Src {
        Builder::row(self, x, y, c)
    }
}

/// The bit a source holds, given every row's output (a free cell and the constant three read as `0`: the bits
/// are not the packing rows' values, which [`Circuit::cells`] takes over `K`).
fn read(v: &[u8], src: Src) -> u8 {
    match src {
        Src::Zero | Src::Three | Src::Free => 0,
        Src::One => 1,
        Src::Row(r) => v[r as usize],
        Src::Wire(_) => unreachable!("a wire's value is the witness's"),
    }
}

impl Circuit {
    /// Every row's output bit, from the free inputs (the packing rows' and the anchors' are not bits: see
    /// [`Circuit::cells`]).
    pub fn outputs(&self, inputs: &[bool]) -> Vec<u8> {
        assert_eq!(inputs.len(), self.inputs.len());
        let mut v = vec![0u8; self.rows.len()];
        for (&row, &input) in self.inputs.iter().zip(inputs) {
            v[row as usize] = input as u8;
        }
        // A row reads rows before it, or itself; the public rows read the outputs.
        for r in (PUBLIC_ROWS..self.rows.len()).chain(0..PUBLIC_ROWS) {
            let row = self.rows[r];
            v[r] = gate_bits(read(&v, row.x), read(&v, row.y), read(&v, row.c));
        }
        v
    }

    /// Every cell's value, from the free inputs: the rows' bits, then the packing rows and the anchors over `K`.
    pub fn cells(&self, inputs: &[bool]) -> Vec<F64> {
        let bits = self.outputs(inputs);
        self.cells_from_outputs(parallel::map_collect(bits.len(), |r| F64(bits[r] as u64)))
    }

    /// Every cell's value from the rows' outputs `v` (one a row, then one a wire; the packing rows' and the anchors'
    /// are evaluated here, over `K`): a row's `X, Y, C` are the values of what they read, its `V` its output.
    pub fn cells_from_outputs(&self, mut v: Vec<F64>) -> Vec<F64> {
        assert_eq!(v.len(), self.rows.len() + self.wires);
        let wires = v.split_off(self.rows.len());
        let (start, len) = self.packing;
        for r in (start..start + len).chain(0..PUBLIC_ROWS) {
            let row = self.rows[r];
            v[r] = gate_k(
                read_k(&v, &wires, row.x),
                read_k(&v, &wires, row.y),
                read_k(&v, &wires, row.c),
            );
        }
        parallel::map_collect(4 * self.rows.len(), |cell| {
            let row = self.rows[cell / 4];
            match cell % 4 {
                0 => read_k(&v, &wires, row.x),
                1 => read_k(&v, &wires, row.y),
                2 => read_k(&v, &wires, row.c),
                _ => v[cell / 4],
            }
        })
    }
}

/// The `K` value a source holds, given every row's output and every wire's value (a free cell's is the witness's `0`).
pub fn read_k(v: &[F64], wires: &[F64], src: Src) -> F64 {
    match src {
        Src::Zero | Src::Free => F64::ZERO,
        Src::One => F64::ONE,
        Src::Three => THREE,
        Src::Row(r) => v[r as usize],
        Src::Wire(i) => wires[i as usize],
    }
}

/// The gate over `K`: `y + c + x·c`.
pub fn gate_k(x: F64, y: F64, c: F64) -> F64 {
    y + c + x * c
}

/// The 320 wires of the message (bit `i` bit `i % 8` of byte `i / 8`) to the five public words it is read as
/// ([`crate::statement::words`]): a word is eight bytes, big-endian.
pub fn public_words(msg: &[Src]) -> [Vec<Src>; PUBLIC_WORDS] {
    assert_eq!(msg.len(), 8 * HASH_BYTES);
    std::array::from_fn(|word| {
        (0..WORD_BITS)
            .map(|j| msg[8 * (8 * word + 7 - j / 8) + j % 8])
            .collect()
    })
}

/// Constant bytes as wires, bit `i` bit `i % 8` of byte `i / 8`.
fn constant_bytes(bytes: &[u8]) -> Vec<Src> {
    (0..8 * bytes.len())
        .map(|i| Src::bit((bytes[i / 8] >> (i % 8)) & 1 == 1))
        .collect()
}

/// The membership statement: `x`'s hash, the leaf and `y` ([`Builder::xh`]), the path from the leaf up to `root`,
/// each node `h40("membership-node", left | right)`, and the message `h40("membership-msg", y | root)`.
pub fn membership() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..256).map(|_| b.input()).collect();
    let (mut node, y) = b.xh(&x);
    for _ in 0..DEPTH {
        let sibling: Vec<Src> = (0..8 * HASH_BYTES).map(|_| b.input()).collect();
        let direction = b.input();
        // χ negates its middle input, so `left = node ⊕ (direction ∧ differ)` reads `¬direction` there.
        let keep = b.not(direction);
        let (mut left, mut right) = (Vec::with_capacity(8 * HASH_BYTES), Vec::with_capacity(8 * HASH_BYTES));
        for i in 0..8 * HASH_BYTES {
            let differ = b.xor(node[i], sibling[i]);
            let l = b.chi(node[i], keep, differ);
            right.push(b.xor(l, differ));
            left.push(l);
        }
        node = b.h40(NODE_TAG, &[left, right].concat());
    }
    let msg = b.h40(MSG_TAG, &[y, node].concat());
    b.finish(LOG_ROWS, &public_words(&msg))
}

/// Bytes as free inputs, bit `i` bit `i % 8` of byte `i / 8` (as [`Builder::input`]s of a message).
pub fn input_bits(bytes: &[u8]) -> Vec<bool> {
    (0..8 * bytes.len())
        .map(|i| (bytes[i / 8] >> (i % 8)) & 1 == 1)
        .collect()
}

/// The free inputs of [`membership`] for a secret.
pub fn membership_inputs(secret: &Secret) -> Vec<bool> {
    let mut inputs = input_bits(&secret.x);
    for (level, sibling) in secret.siblings.iter().enumerate() {
        inputs.extend(input_bits(sibling));
        inputs.push((secret.directions >> level) & 1 == 1);
    }
    inputs
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};

    /// The circuit's `h40` is SHAKE256-320 of the tag and the message (the `sha3` crate's and the statement's), on
    /// random 32- and 80-byte messages, every tag; its `xh` is the statement's, on random 32-byte `x`.
    #[test]
    fn h40_matches() {
        for (tag, len) in [(X_TAG, 32), (NODE_TAG, 80), (MSG_TAG, 80)] {
            let mut b = Builder::new();
            let message: Vec<Src> = (0..8 * len).map(|_| b.input()).collect();
            let digest = if tag == X_TAG {
                let (leaf, y) = b.xh(&message);
                [leaf, y].concat()
            } else {
                b.h40(tag, &message)
            };
            let rows = b.len() - PUBLIC_ROWS - 8 * len;
            let circuit = b.finish(18, &std::array::from_fn(|_| vec![Src::Zero; WORD_BITS]));
            let mut rng = StdRng::seed_from_u64(0x4B);
            for _ in 0..4 {
                let bytes: Vec<u8> = (0..len).map(|_| rng.next_u64() as u8).collect();
                let v = circuit.outputs(&input_bits(&bytes));
                let got: Vec<u8> = (0..digest.len() / 8)
                    .map(|byte| (0..8).fold(0u8, |acc, i| acc | read(&v, digest[8 * byte + i]) << i))
                    .collect();
                let expected = {
                    use sha3::digest::{ExtendableOutput as _, Update as _, XofReader as _};
                    let mut h = sha3::Shake256::default();
                    h.update(&tag32(tag));
                    h.update(&bytes);
                    let mut out = vec![0u8; digest.len() / 8];
                    h.finalize_xof().read(&mut out);
                    out
                };
                assert_eq!(got, expected);
                if tag == X_TAG {
                    assert_eq!(got, crate::statement::xh(&bytes.try_into().unwrap()));
                } else {
                    assert_eq!(got, crate::statement::h40(tag, &bytes));
                }
            }
            println!("rows of {tag:?} on a {len}-byte message: {rows}");
        }
    }

    /// [`Builder::assert_eq`] merges the cycles of what it equates, transitively and with constants: `σ` stays a
    /// permutation, the outputs equated and the cells reading them are one cycle, an output equated to `1` is on the
    /// constant's cycle (its anchor's), and a witness breaking an equality breaks a copy.
    #[test]
    fn assert_eq_merges_cycles() {
        let mut b = Builder::new();
        let [x, y, z, w] = std::array::from_fn(|_| b.input());
        let readers = [b.xor(x, w), b.xor(y, w), b.xor(z, w)];
        b.assert_eq(x, y);
        b.assert_eq(z, y);
        b.assert_eq(readers[0], Src::One);
        let circuit = b.finish(14, &std::array::from_fn(|_| vec![Src::Zero; WORD_BITS]));
        let n = circuit.rows.len();
        let mut seen = vec![false; 4 * n];
        circuit.sigma.iter().for_each(|&c| seen[c as usize] = true);
        assert!(seen.iter().all(|&s| s), "σ is a permutation");
        let cycle = |start: usize| {
            let mut cells = vec![start];
            while circuit.sigma[*cells.last().unwrap()] as usize != start {
                cells.push(circuit.sigma[*cells.last().unwrap()] as usize);
            }
            cells.sort();
            cells
        };
        let row = |s: Src| match s {
            Src::Row(r) => r as usize,
            _ => unreachable!(),
        };
        let merged = cycle(4 * row(x) + 3);
        for v in [x, y, z] {
            assert!(merged.contains(&(4 * row(v) + 3)), "an equated output");
        }
        for r in readers {
            assert!(merged.contains(&(4 * row(r) + 1)), "a cell reading one");
        }
        let one_anchor = 4 * (PUBLIC_WORDS + 1) + 2;
        assert!(cycle(4 * row(readers[0]) + 3).contains(&one_anchor), "on 1's cycle");
        let copies_hold = |inputs: [bool; 4]| {
            let cells = circuit.cells(&inputs);
            (0..4 * n).all(|i| cells[circuit.sigma[i] as usize] == cells[i])
        };
        assert!(copies_hold([true, true, true, false]));
        assert!(!copies_hold([true, true, false, false]), "x = y = z broken");
        assert!(!copies_hold([true, true, true, true]), "x xor w = 1 broken");
    }

    /// The membership circuit computes the statement, fits its rows, and is what the soundness argument
    /// assumes: an input row reads its own output three times, every other row reads constants or rows of lower
    /// rank (the anchors ranked last, nothing reading them; the packing rows read only bits, `3` and the packing
    /// rows before them), every reading cell is on the cycle of the output cell it reads, the cells reading a
    /// constant are one cycle that holds its anchor, and the anchors' cells hold the statement's words and the
    /// constants.
    #[test]
    fn membership_is_a_wired_loop_free_circuit() {
        let circuit = membership();
        let n = circuit.rows.len();
        let mut rng = StdRng::seed_from_u64(0x3E);
        let secret = Secret::random(&mut rng, None);
        let statement = secret.statement();
        let cells = circuit.cells(&membership_inputs(&secret));
        // Every row's gate holds, and the cells are constant on every cycle of the wiring.
        assert!((0..n).all(|r| gate_k(cells[4 * r], cells[4 * r + 1], cells[4 * r + 2]) == cells[4 * r + 3]));
        assert!((0..4 * n).all(|i| cells[circuit.sigma[i] as usize] == cells[i]));
        let pinned = anchor_values(&statement.words());
        for (k, &value) in pinned.iter().enumerate() {
            assert_eq!(cells[anchor_cell(k)], value, "anchor {k}");
            assert_eq!(cells[pinned_cell(k)], value, "anchor {k}'s output");
        }

        let rank = |r: usize| if r < PUBLIC_ROWS { n + r } else { r };
        let (start, len) = circuit.packing;
        assert_eq!(len, PUBLIC_WORDS * (WORD_BITS - 1));
        let packing = |r: usize| (start..start + len).contains(&r);
        let mut is_input = vec![false; n];
        circuit.inputs.iter().for_each(|&r| is_input[r as usize] = true);
        // The random rows, from the last: the `k`-th of shape `RandomShape::of(k)`.
        let random: Vec<usize> = (n - RANDOM_ROWS..n).rev().collect();
        for (r, row) in circuit.rows.iter().enumerate() {
            let sources = [row.x, row.y, row.c];
            if is_input[r] {
                assert_eq!(sources, [Src::Row(r as u32); 3]);
                continue;
            }
            if let Some(k) = random.iter().position(|&q| q == r) {
                assert_eq!(*row, RandomShape::of(k).row());
                continue;
            }
            assert!(!sources.contains(&Src::Free), "row {r} has a free cell");
            assert!(
                packing(r) || r < PUBLIC_ROWS || !sources.contains(&Src::Three),
                "row {r} reads 3"
            );
            for src in sources {
                if let Src::Row(from) = src {
                    assert!(from as usize >= PUBLIC_ROWS, "row {r} reads an anchor");
                    assert!(rank(from as usize) < rank(r), "row {r} reads row {from}");
                    assert!(
                        packing(from as usize) <= (packing(r) || r < PUBLIC_ROWS),
                        "row {r} reads the packing row {from}"
                    );
                }
            }
        }
        // Cycles of the wiring, each named by its least cell.
        let mut cycle = vec![u32::MAX; 4 * n];
        for start in 0..4 * n {
            if cycle[start] != u32::MAX {
                continue;
            }
            let mut at = start;
            while cycle[at] == u32::MAX {
                cycle[at] = start as u32;
                at = circuit.sigma[at] as usize;
            }
            assert_eq!(at, start, "the wiring is not a permutation");
        }
        let anchors = [
            anchor_cell(PUBLIC_WORDS),
            anchor_cell(PUBLIC_WORDS + 1),
            anchor_cell(PUBLIC_WORDS + 2),
        ];
        for (r, row) in circuit.rows.iter().enumerate() {
            for (role, src) in [row.x, row.y, row.c].into_iter().enumerate() {
                let source = match src {
                    Src::Zero => anchors[0],
                    Src::One => anchors[1],
                    Src::Three => anchors[2],
                    Src::Row(from) => 4 * from as usize + 3,
                    Src::Wire(_) => panic!("row {r} reads a wire"),
                    Src::Free => {
                        assert_eq!(
                            circuit.sigma[4 * r + role] as usize,
                            4 * r + role,
                            "a free cell's own cycle"
                        );
                        continue;
                    }
                };
                assert_eq!(cycle[4 * r + role], cycle[source], "cell {role} of row {r}");
            }
        }
        for (i, &a) in anchors.iter().enumerate() {
            for &b in &anchors[i + 1..] {
                assert_ne!(cycle[a], cycle[b]);
            }
        }
        assert!((0..n).all(|r| anchors.iter().all(|&a| cycle[4 * r + 3] != cycle[a])));
        // The anchors: `(0, 0, word or constant)`, each word the last of its 63 packing rows; nothing reads their
        // outputs (the pinned `V` cells are fixed points).
        for (k, row) in circuit.rows[..PUBLIC_ROWS].iter().enumerate() {
            assert_eq!([row.x, row.y], [Src::Zero, Src::Zero]);
            assert_eq!(circuit.sigma[pinned_cell(k)] as usize, pinned_cell(k));
            match k {
                _ if k < PUBLIC_WORDS => {
                    assert_eq!(row.c, Src::Row((start + (k + 1) * (WORD_BITS - 1) - 1) as u32))
                }
                _ if k == PUBLIC_WORDS => assert_eq!(row.c, Src::Zero),
                _ if k == PUBLIC_WORDS + 1 => assert_eq!(row.c, Src::One),
                _ => assert_eq!(row.c, Src::Three),
            }
        }
    }
}
