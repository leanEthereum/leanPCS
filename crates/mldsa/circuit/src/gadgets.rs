// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Gadgets on membership's gate `V = Y + C + X·C` over `K = GF(2^64)` (`quotient::circuit`), each row built with its
//! value, so that one pass makes the circuit (when recording) and the witness.
//!
//! **Rows.** `mul(a, b)` is `(a, b, b)`, `sqr(a)` `(a, a, a)`, `or` `(a, a, b)`, `andn(a, b) = b ∧ ¬a` `(a, 0, b)`;
//! XOR, NOT, χ, Keccak-f and SHAKE256 are membership's ([`Gates`]). A **bit** is membership's input row (its three
//! inputs its own output: `v² = v`). A **free cell** is a row `(0, self, 0)` (`Builder::cell`): any `K` value, which an
//! assertion must then pin. A **wire** is a value that no row outputs (`Builder::wire`), which the rows reading it must
//! pin. An **assertion** `a = b` puts both sources on one cycle of the wiring
//! (`quotient::circuit::Builder::assert_eq`).
//!
//! **Exponent integers** ([`Int`]): an integer `v` is the cell `g^v`, `g = x` the generator of `K^×`, of order
//! `N = 2^64 − 1`. Addition is a product; `v` from bits `b_i` of weights `w_i` is `Π (1 + b_i (g^{w_i} + 1))`, two
//! rows a bit (the factor, the product), or from wires `Π u_i · Π (1 + g^{w_i})`, `u_i ∈ {1, g^{w_i}} / (1 + g^{w_i})`,
//! two rows a bit ([`Gb::int_wires`]); times a constant `ζ` it is `Π_{i ∈ bits(ζ)} σ_i`, `σ_i` the `i`-th square.
//! Every [`Int`] carries bounds `[lo, hi]` that hold for every assignment the rows allow, so a relation `g^u = g^v`
//! with `|u|, |v| < 2^62` is `u = v` over the integers ([`Gb::assert_int_eq`]).

use std::collections::HashMap;
use std::sync::LazyLock;

use primitives::field::F64;
use quotient::circuit::{Builder, Circuit, Gates, PUBLIC_ROWS, PUBLIC_WORDS, Src, gate_k, read_k};

/// `N = 2^64 − 1`, the order of `g`.
const ORDER: i128 = u64::MAX as i128;
/// The bound every exponent relation keeps: `|v| < 2^62 < N / 2`.
const INT_BOUND: i128 = 1 << 62;

/// `g^e`, `e` any integer (reduced mod `N`): the product of `g^{2^i}` over the bits of `e mod N`.
pub fn gexp(e: i128) -> F64 {
    static SQUARES: LazyLock<[F64; 64]> = LazyLock::new(|| {
        let mut s = [F64(2); 64];
        (1..64).for_each(|i| s[i] = s[i - 1].square());
        s
    });
    let e = e.rem_euclid(ORDER) as u64;
    (0..64)
        .filter(|i| (e >> i) & 1 == 1)
        .fold(F64::ONE, |acc, i| acc * SQUARES[i])
}

/// The bits an integer in `[0, x]` needs.
fn bit_len(x: i128) -> usize {
    (128 - x.leading_zeros()) as usize
}

/// An integer `v` held as the cell `g^v`, with bounds `lo ≤ v ≤ hi` that every satisfying assignment keeps.
#[derive(Clone, Copy, Debug)]
pub struct Int {
    pub cell: Src,
    pub val: i128,
    pub lo: i128,
    pub hi: i128,
}

/// The rows built so far (into membership's [`Builder`], when recording), their values, and the caches of constants
/// and squares.
pub struct Gb {
    builder: Option<Builder>,
    /// Every row's output value, the anchors' left zero (the circuit's [`cells`] evaluates them).
    pub(crate) vals: Vec<F64>,
    /// Every wire's value.
    pub(crate) wires: Vec<F64>,
    consts: HashMap<u64, Src>,
    /// The constants `g^w`, `g^w + 1` of a factor of weight `w` ([`Gb::int_from_bits`]).
    factors: HashMap<i128, (Src, Src)>,
    /// The constant `r / (1 + r)²`, the roots `{1, r} / (1 + r)` and `1 + r` of a wire of weight `w`, `r = g^w`
    /// ([`Gb::int_wires`]).
    roots: HashMap<i128, (Src, [F64; 2], F64)>,
    /// The squares `σ_i(y)` made so far of a cell `y`.
    squares: HashMap<u32, Vec<Src>>,
    /// Rows by what they are for ([`Gb::section`]).
    pub(crate) sections: Vec<(String, usize)>,
    section: (String, usize),
}

impl Gates for Gb {
    /// A gate row `V = Y + C + X·C`, with its value.
    fn row(&mut self, x: Src, y: Src, c: Src) -> Src {
        let v = gate_k(self.val(x), self.val(y), self.val(c));
        if let Some(b) = &mut self.builder {
            b.row(x, y, c);
        }
        self.push(v)
    }
}

impl Gb {
    /// A builder; `record` keeps the rows (to make the circuit), otherwise only the values (the witness). `rows`: the
    /// expected count, reserved.
    pub fn new(record: bool, rows: usize) -> Self {
        let mut vals = Vec::with_capacity(rows);
        vals.resize(PUBLIC_ROWS, F64::ZERO);
        Self {
            builder: record.then(|| Builder::with_capacity(rows)),
            vals,
            wires: Vec::new(),
            consts: HashMap::new(),
            factors: HashMap::new(),
            roots: HashMap::new(),
            squares: HashMap::new(),
            sections: Vec::new(),
            section: (String::new(), PUBLIC_ROWS),
        }
    }

    /// Starts counting rows under `name` ([`Gb::sections`]; a section of no rows is not listed).
    pub fn section(&mut self, name: &str) {
        let len = self.vals.len();
        let (prev, start) = std::mem::replace(&mut self.section, (name.into(), len));
        if len == start {
            return;
        }
        match self.sections.iter_mut().find(|(n, _)| *n == prev) {
            Some((_, r)) => *r += len - start,
            None => self.sections.push((prev, len - start)),
        }
    }

    pub fn val(&self, s: Src) -> F64 {
        read_k(&self.vals, &self.wires, s)
    }

    fn push(&mut self, value: F64) -> Src {
        self.vals.push(value);
        Src::Row(self.vals.len() as u32 - 1)
    }

    /// A free bit.
    pub fn bit(&mut self, b: bool) -> Src {
        if let Some(builder) = &mut self.builder {
            builder.input();
        }
        self.push(F64(u64::from(b)))
    }

    /// Free bits of `v`, low first.
    pub fn bits_of(&mut self, v: u64, n: usize) -> Vec<Src> {
        (0..n).map(|i| self.bit((v >> i) & 1 == 1)).collect()
    }

    /// A free cell holding `v`: some assertion must pin it.
    pub fn free(&mut self, v: F64) -> Src {
        if let Some(b) = &mut self.builder {
            b.cell();
        }
        self.push(v)
    }

    /// A wire holding `v`: the rows reading it must pin it.
    pub fn wire(&mut self, v: F64) -> Src {
        if let Some(b) = &mut self.builder {
            b.wire();
        }
        self.wires.push(v);
        Src::Wire(self.wires.len() as u32 - 1)
    }

    /// Asserts `a = b` (one cycle of the wiring); the witness must satisfy it.
    pub fn assert_eq(&mut self, a: Src, b: Src) {
        assert_eq!(self.val(a), self.val(b), "assertion fails at row {}", self.vals.len());
        if let Some(builder) = &mut self.builder {
            builder.assert_eq(a, b);
        }
    }

    // ---- Bits and words.

    /// `a · b`: AND on bits.
    pub fn mul(&mut self, a: Src, b: Src) -> Src {
        match (a, b) {
            (Src::Zero, _) | (_, Src::Zero) => Src::Zero,
            (Src::One, v) | (v, Src::One) => v,
            _ => self.row(a, b, b),
        }
    }

    pub fn sqr(&mut self, a: Src) -> Src {
        match a {
            Src::Zero | Src::One => a,
            _ => self.row(a, a, a),
        }
    }

    /// `a + b + a·b`: OR on bits.
    pub fn or(&mut self, a: Src, b: Src) -> Src {
        match (a, b) {
            (Src::Zero, v) | (v, Src::Zero) => v,
            (Src::One, _) | (_, Src::One) => Src::One,
            _ => self.row(a, a, b),
        }
    }

    /// `b ∧ ¬a`.
    pub fn andn(&mut self, a: Src, b: Src) -> Src {
        match (a, b) {
            (_, Src::Zero) | (Src::One, _) => Src::Zero,
            (Src::Zero, v) => v,
            (v, Src::One) => self.not(v),
            _ => self.row(a, Src::Zero, b),
        }
    }

    /// `s ? x1 : x0`, over `K` (two rows).
    pub fn mux(&mut self, s: Src, x0: Src, x1: Src) -> Src {
        if x0 == x1 {
            return x0;
        }
        match s {
            Src::Zero => x0,
            Src::One => x1,
            _ => {
                let d = self.xor(x0, x1);
                self.row(s, x1, d)
            }
        }
    }

    /// `x > y` on bit vectors of one length, low bit first: three rows a bit.
    pub fn gt(&mut self, x: &[Src], y: &[Src]) -> Src {
        x.iter().zip(y).fold(Src::Zero, |gt, (&a, &b)| {
            let e = self.xor(a, b);
            self.mux(e, gt, a)
        })
    }

    /// `x > c` for a constant: one row a bit.
    pub fn gt_const(&mut self, x: &[Src], c: u64) -> Src {
        assert!(x.len() >= 64 || c >> x.len() == 0);
        x.iter().enumerate().fold(Src::Zero, |gt, (i, &a)| {
            if (c >> i) & 1 == 1 {
                self.mul(a, gt)
            } else {
                self.or(a, gt)
            }
        })
    }

    /// The OR of bits.
    pub fn any(&mut self, x: &[Src]) -> Src {
        x.iter().fold(Src::Zero, |acc, &b| self.or(acc, b))
    }

    /// Bits as the `K` element they spell (`Σ b_i x^i`): one row a bit after the top one.
    pub fn pack(&mut self, x: &[Src]) -> Src {
        x.iter().rev().fold(Src::Zero, |acc, &b| match acc {
            Src::Zero => b,
            _ => self.row(Src::Three, b, acc),
        })
    }

    /// The constant `c`, built once (from `1` and `3 = x + 1` by Horner's rule, a row a bit) and then wired.
    pub fn konst(&mut self, c: F64) -> Src {
        match c.0 {
            0 => return Src::Zero,
            1 => return Src::One,
            3 => return Src::Three,
            _ => {}
        }
        if let Some(&s) = self.consts.get(&c.0) {
            return s;
        }
        let top = 63 - c.0.leading_zeros() as usize;
        let acc = (0..top).rev().fold(Src::One, |acc, i| {
            self.row(Src::Three, Src::bit((c.0 >> i) & 1 == 1), acc)
        });
        self.consts.insert(c.0, acc);
        acc
    }

    // ---- Exponent integers.

    /// The integer of `bits` with weights `weights` plus `offset`: `g^offset Π (1 + b_i (g^{w_i} + 1))`.
    pub fn int_from_bits(&mut self, bits: &[Src], weights: impl IntoIterator<Item = i128>, offset: i128) -> Int {
        let mut cell = if offset == 0 {
            Src::One
        } else {
            self.konst(gexp(offset))
        };
        let (mut val, mut lo, mut hi) = (offset, offset, offset);
        let mut weights = weights.into_iter();
        for &b in bits {
            let w = weights.next().expect("a weight a bit");
            let (cy, cc) = match self.factors.get(&w) {
                Some(&pair) => pair,
                None => {
                    let gw = gexp(w);
                    let pair = (self.konst(gw), self.konst(gw + F64::ONE));
                    self.factors.insert(w, pair);
                    pair
                }
            };
            let f = self.row(b, cy, cc);
            cell = self.mul(cell, f);
            if self.val(b) == F64::ONE {
                val += w;
            }
            if w > 0 { hi += w } else { lo += w }
        }
        assert!(weights.next().is_none(), "a bit a weight");
        Int::checked(self, cell, val, lo, hi)
    }

    /// Free bits of `v ∈ [0, 2^n)` with weights `unit · 2^i`: the integer `unit · v`.
    pub fn int_bits(&mut self, v: i128, n: usize, unit: i128) -> Int {
        assert!((0..1i128 << n).contains(&v), "{v} in {n} bits");
        let bits = self.bits_of(v as u64, n);
        self.int_from_bits(&bits, (0..n).map(|i| unit << i), 0)
    }

    /// Wires of `v ∈ [0, 2^n)` with weights `unit · 2^i`: the integer `unit · v`. Wire `i` is a root of
    /// `u² + u = r / (1 + r)²`, `r = g^{unit 2^i}` (the row `(u, r / (1 + r)², u)`, its output asserted `0`), so
    /// `u ∈ {1, r} / (1 + r)`: the cell is `Π u_i · Π (1 + r_i)`, two rows a bit.
    pub fn int_wires(&mut self, v: i128, n: usize, unit: i128) -> Int {
        assert!(unit > 0 && (0..1i128 << n).contains(&v), "{v} in {n} bits");
        let mut cell = Src::One;
        let mut denominator = F64::ONE;
        for i in 0..n {
            let w = unit << i;
            let (c, roots, one_r) = match self.roots.get(&w) {
                Some(&root) => root,
                None => {
                    let r = gexp(w);
                    let inverse = (r + F64::ONE).inv();
                    let root = (self.konst(r * inverse.square()), [inverse, r * inverse], r + F64::ONE);
                    self.roots.insert(w, root);
                    root
                }
            };
            let u = self.wire(roots[((v >> i) & 1) as usize]);
            let zero = self.row(u, c, u);
            self.assert_eq(zero, Src::Zero);
            cell = self.mul(cell, u);
            denominator = denominator * one_r;
        }
        let restore = self.konst(denominator);
        let cell = self.mul(cell, restore);
        Int::checked(self, cell, unit * v, 0, unit * ((1 << n) - 1))
    }

    pub fn add(&mut self, a: &Int, b: &Int) -> Int {
        let cell = self.mul(a.cell, b.cell);
        Int::checked(self, cell, a.val + b.val, a.lo + b.lo, a.hi + b.hi)
    }

    pub fn add_const(&mut self, a: &Int, c: i128) -> Int {
        let k = self.konst(gexp(c));
        let cell = self.mul(a.cell, k);
        Int::checked(self, cell, a.val + c, a.lo + c, a.hi + c)
    }

    /// `ζ · a` for a constant `ζ ≥ 0`: `Π_{i ∈ bits(ζ)} σ_i(g^a)`, the squares cached per cell.
    pub fn scale(&mut self, a: &Int, zeta: u64) -> Int {
        assert!(a.lo >= 0);
        if zeta == 0 {
            return Int {
                cell: Src::One,
                val: 0,
                lo: 0,
                hi: 0,
            };
        }
        let Src::Row(r) = a.cell else {
            panic!("a constant's power is a constant")
        };
        let top = 63 - zeta.leading_zeros() as usize;
        let mut sq = self.squares.remove(&r).unwrap_or_else(|| vec![a.cell]);
        while sq.len() <= top {
            let next = self.sqr(*sq.last().expect("the cell"));
            sq.push(next);
        }
        let cell = (0..=top)
            .filter(|i| (zeta >> i) & 1 == 1)
            .fold(Src::One, |acc, i| self.mul(acc, sq[i]));
        self.squares.insert(r, sq);
        let z = zeta as i128;
        Int::checked(self, cell, a.val * z, a.lo * z, a.hi * z)
    }

    /// Asserts `a = b` as integers: `g^a = g^b`, both bounded by `2^62` (checked when they were made).
    pub fn assert_int_eq(&mut self, a: &Int, b: &Int) {
        assert_eq!(a.val, b.val, "integer assertion fails");
        self.assert_eq(a.cell, b.cell);
    }

    /// `p = x + q k` with `k ≥ 0` free bits as many as `kmax` needs: asserts it, `k = (p − x) / q`.
    pub fn assert_multiple(&mut self, p: &Int, x: &Int, q: i128, kmax: i128) {
        let k = (p.val - x.val) / q;
        assert_eq!(p.val - x.val, q * k, "not a multiple");
        let qk = self.int_bits(k, bit_len(kmax), q);
        let sum = self.add(x, &qk);
        self.assert_int_eq(p, &sum);
    }

    /// `t ≡ ζ v (mod q)`, `t ∈ [0, 2^tbits)` from wires, for `ζ ≡ a / b` (`q` prime, `0 < b < q`, `v ≥ 0`):
    /// `a v + q M = b t + q k` if `a > 0` (`M = ⌈b t_max / q⌉`), `|a| v + b t = q k` if `a < 0`, `k ≥ 0` from wires.
    /// Either is `b t ≡ a v (mod q)`.
    pub fn scale_reduce(&mut self, v: &Int, zeta: i64, (a, b): (i64, i64), q: i128, tbits: usize) -> Int {
        let (zeta, a, b) = (zeta as i128, a as i128, b as i128);
        assert!(
            a != 0 && 0 < b && b < q && (b * zeta - a).rem_euclid(q) == 0,
            "ζ ≡ a / b"
        );
        let t = self.int_wires((zeta * v.val).rem_euclid(q), tbits, 1);
        let bt = self.scale(&t, b as u64);
        let av = self.scale(v, a.unsigned_abs() as u64);
        let (lhs, rhs) = if a > 0 {
            (self.add_const(&av, q * ((b * t.hi + q - 1) / q)), bt)
        } else {
            (self.add(&av, &bt), Int::ZERO)
        };
        let k = self.int_wires((lhs.val - rhs.val) / q, bit_len((lhs.hi - rhs.lo) / q), q);
        let sum = self.add(&rhs, &k);
        self.assert_int_eq(&lhs, &sum);
        t
    }

    /// `a + c − t` for a constant `c ≥ t.hi`, by a free cell `f` with `f · g^t = g^a · g^c`: three rows.
    pub fn sub_lazy(&mut self, a: &Int, t: &Int, c: i128) -> Int {
        let r_val = a.val + c - t.val;
        let ac = self.add_const(a, c);
        let f = self.free(gexp(r_val));
        let prod = self.mul(f, t.cell);
        self.assert_eq(prod, ac.cell);
        Int::checked(self, f, r_val, a.lo + c - t.hi, a.hi + c - t.lo)
    }

    /// Closes the circuit on `2^log_rows` rows, its public words the bits `public` (`Builder::finish`).
    pub fn finish(&mut self, log_rows: usize, public: &[Vec<Src>; PUBLIC_WORDS]) -> Circuit {
        let name = self.section.0.clone();
        self.section(&name);
        self.builder
            .take()
            .expect("a recording builder")
            .finish(log_rows, public)
    }
}

impl Int {
    const ZERO: Self = Self {
        cell: Src::One,
        val: 0,
        lo: 0,
        hi: 0,
    };

    /// The integer `val ∈ [lo, hi]` at `cell`, its bounds checked against `2^62`.
    fn checked(g: &Gb, cell: Src, val: i128, lo: i128, hi: i128) -> Self {
        assert!(lo <= val && val <= hi, "{val} in [{lo}, {hi}]");
        assert!(lo > -INT_BOUND && hi < INT_BOUND, "bounds [{lo}, {hi}]");
        debug_assert_eq!(g.val(cell), gexp(val));
        Self { cell, val, lo, hi }
    }
}

/// Every cell's value: the rows' and the wires' values from a witness pass ([`Gb::vals`], [`Gb::wires`]), then the
/// packing rows and the anchors evaluated over `K` (`Circuit::cells_from_outputs`).
pub(crate) fn cells(circuit: &Circuit, mut vals: Vec<F64>, wires: Vec<F64>) -> Vec<F64> {
    assert_eq!(circuit.packing.0, vals.len(), "the witness pass is the circuit's");
    vals.resize(circuit.rows.len(), F64::ZERO);
    vals.extend(wires);
    circuit.cells_from_outputs(vals)
}

#[cfg(test)]
mod tests {
    use primitives::field::F64;
    use quotient::circuit::{Src, WORD_BITS, gate_k};

    use crate::circuit::fractions;
    use crate::gadgets::{Gb, cells, gexp};
    use crate::mldsa::{N, Q, zetas};

    /// [`Gb::int_wires`] and [`Gb::scale_reduce`] against the integers, at the ends of their ranges and at
    /// pseudo-random points (powers of `g`): the cells are `g^{unit v}` and `g^{ζ v mod q}` (every twiddle, `ζ v mod q`
    /// at `0` and `q − 1`, `v` up to `2^28 − 1`), and the circuit holds on them. At each wire's row
    /// `(u, r / (1 + r)², u)` the other root `u + 1` holds too, and `0` and `u + 2` do not.
    #[test]
    fn wire_gadgets_agree_with_integers() {
        let q = Q as i128;
        let random = |i: i128, bits: usize| gexp(i).0 as i128 & ((1 << bits) - 1);
        let power = |x: i128, e: i128| {
            (0..24)
                .rev()
                .fold(1, |acc, i| acc * acc % q * [1, x][(e >> i) as usize & 1] % q)
        };
        let mut g = Gb::new(true, 1 << 19);
        for (n, unit) in [(1, 1), (23, 1), (16, q), (30, q)] {
            for v in [0, 1, (1 << n) - 1, random(n as i128, n)] {
                let x = g.int_wires(v, n, unit);
                assert_eq!(g.val(x.cell), gexp(unit * v), "{v} in {n} bits of {unit}");
            }
        }
        for m in 1..N {
            let zeta = zetas()[m] as i128;
            let top = (q - 1) * power(zeta, q - 2) % q;
            for v in [0, top, (1 << 28) - 1, random(m as i128, 28)] {
                let v = g.int_bits(v, 28, 1);
                let t = g.scale_reduce(&v, zetas()[m], fractions()[m], q, 23);
                assert_eq!(g.val(t.cell), gexp(zeta * v.val % q), "ζ_{m} {}", v.val);
            }
        }
        let circuit = g.finish(19, &std::array::from_fn(|_| vec![Src::Zero; WORD_BITS]));
        let cells = cells(&circuit, g.vals, g.wires);
        let gate = |r: usize| gate_k(cells[4 * r], cells[4 * r + 1], cells[4 * r + 2]);
        assert!(
            (0..circuit.rows.len()).all(|r| gate(r) == cells[4 * r + 3]),
            "a gate fails"
        );
        assert!(
            (0..cells.len()).all(|i| cells[circuit.sigma[i] as usize] == cells[i]),
            "a copy fails"
        );
        let roots: Vec<usize> = (0..circuit.rows.len())
            .filter(|&r| matches!(circuit.rows[r].x, Src::Wire(_)) && circuit.rows[r].x == circuit.rows[r].c)
            .collect();
        assert_eq!(roots.len(), circuit.wires);
        for r in roots {
            let at = |u: F64| gate_k(u, cells[4 * r + 1], u);
            assert_eq!(at(cells[4 * r] + F64::ONE), F64::ZERO, "the other root");
            assert!(
                at(F64::ZERO) != F64::ZERO && at(cells[4 * r] + F64(2)) != F64::ZERO,
                "off the roots"
            );
        }
    }
}
