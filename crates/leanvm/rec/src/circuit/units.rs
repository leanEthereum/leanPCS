// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The circuit's small units (docs/recursion.md), each a few consecutive roles of a row type, packed
//! as many to a row as fit:
//!
//! - **free bits**: a self-loop pushing `b²` to itself (so `b = b²`), alone, or with a slot copying `b` for a value that
//!   must end at a slot (a permutation's input);
//! - **packings**: `Σ_e b_e x^e`, Horner by windows of 7 bits from the top (`acc·x^7 + Σ_(i<7) b_(7t+i) x^i`), the top
//!   window of at most 3 bits;
//! - **`E` units** on `K`-limbs, `E = K[y]/(y³ + y + 1)`: a product, a square, a sum. The *slot operand*'s three limbs
//!   are the slots, read and ended there; the other operand is forwarded. When neither operand can end there (each
//!   value ends at one slot only), the slot operand's limbs are copied first (`Copies`) and the copies end there;
//! - **ports**: the limbs forwarded into a row whose last role pushes their fingerprint outside.

use leanvm_statement::field::K;

use super::keccak::Constants;
use super::layout::{Builder, PolyBuilder, Units, Value, forwards};
use super::spec::{Formula, Source};

/// Free bits.
pub struct Bools {
    /// A self-loop and its copy (a bit that needs no copy leaves it junk: one region, fewer selectors).
    copied: Units,
    /// A self-loop and a slot pushing the bit plus its own pull: the XOR of a later block's state bit with it
    /// ([`super::keccak::Sponge`] places the state bit there), made with the bit. `None` until first asked for.
    fused: Option<Units>,
}

impl Bools {
    pub fn new(b: &mut Builder) -> Self {
        let w = b.width();
        let square = |c: usize| Formula::Expr(PolyBuilder::new().quadratic(c, c, 1).build());
        let copied = b.region(
            "bit+copy",
            (0..w)
                .map(|c| {
                    if c % 2 == 0 {
                        square(c)
                    } else {
                        Formula::Expr(PolyBuilder::new().linear(c - 1, 1).build())
                    }
                })
                .collect(),
        );
        Self {
            copied: Units::new(copied, 2, w / 2),
            fused: None,
        }
    }

    /// A free bit with an XOR slot: `(b, (row, role))`, the slot at `role` pushing `b + c_role` once the sponge places
    /// a state bit `c_role` there ([`super::keccak::Sponge::fused`]: a later block's bit costs two positions, not
    /// four). The slot must be used, or given a zero ([`super::keccak::Sponge::close_fused`]).
    pub fn bit_fused(&mut self, b: &mut Builder, bit: bool) -> (Value, (u32, usize)) {
        let units = self.fused.get_or_insert_with(|| {
            let w = b.width();
            let square = |c: usize| Formula::Expr(PolyBuilder::new().quadratic(c, c, 1).build());
            let r = b.region(
                "bit+xor",
                (0..w)
                    .map(|c| {
                        if c % 2 == 0 {
                            square(c)
                        } else {
                            Formula::Expr(PolyBuilder::new().linear(c - 1, 1).linear(c, 1).build())
                        }
                    })
                    .collect(),
            );
            Units::new(r, 2, w / 2)
        });
        let (row, role) = units.next(b);
        let v = b.produce_given(row, role, K(bit as u64));
        b.place(row, role, v);
        (v, (row, role + 1))
    }

    /// A free bit: its value (ended at its own self-loop).
    pub fn bit(&mut self, b: &mut Builder, bit: bool) -> Value {
        let (v, _junk) = self.bit_and_copy(b, bit);
        v
    }

    /// A free bit and a copy of it: `(b, b')`; `b'` may end at another slot.
    pub fn bit_and_copy(&mut self, b: &mut Builder, bit: bool) -> (Value, Value) {
        let (row, role) = self.copied.next(b);
        let v = b.produce_given(row, role, K(bit as u64));
        b.place(row, role, v);
        (v, b.produce(row, role + 1))
    }
}

/// Copies: a slot pushing the forward beside it, so that a value placed at forwards only gets a copy that may end at
/// a slot (a permutation's input). Its own pull is a free end.
pub struct Copies {
    units: Units,
}

impl Copies {
    pub fn new(b: &mut Builder) -> Self {
        let w = b.width();
        let roles = (0..w)
            .map(|c| {
                if c % 2 == 0 {
                    Formula::Expr(PolyBuilder::new().linear(c + 1, 1).build())
                } else {
                    Formula::Forward
                }
            })
            .collect();
        let r = b.region("copy", roles);
        Self {
            units: Units::new(r, 2, w / 2),
        }
    }

    /// A copy of `v` (placed here at a forward), which may end at a slot.
    pub fn copy(&mut self, b: &mut Builder, v: Value) -> Value {
        let (row, base) = self.units.next(b);
        b.place(row, base + 1, v);
        b.produce(row, base)
    }
}

/// Packings of bits into a `K` word.
pub struct Packer {
    /// The top window of at most `top_bits` bits: `Σ_(i<top_bits) b_i x^i`.
    top: Units,
    next: Units,
    zero: Option<Value>,
    /// Horner's window ([`WINDOW`]) and the top window's width ([`TOP`]).
    window: usize,
    top_bits: usize,
}

/// Horner's window in rows of 8: 7 bits and the accumulator.
pub const WINDOW: usize = 7;

/// The top window's width (a 64-bit limb's top bits: `64 = 1 + 9·7`), its unit packed twice a row of 8. A wider top
/// window is a `pack` unit whose accumulator is a fresh zero.
pub const TOP: usize = 3;

impl Packer {
    pub fn new(b: &mut Builder) -> Self {
        let w = b.width();
        assert!(w.is_multiple_of(WINDOW + 1), "packings in rows of a multiple of 8");
        let (window, top_bits) = (WINDOW, TOP);
        let unit = window + 1;
        let mut roles = forwards(w);
        for u in 0..w / unit {
            let base = unit * u;
            let mut p = PolyBuilder::new().linear(base + window, 1 << window);
            for i in 0..window {
                p.add_linear(base + i, 1 << i);
            }
            roles[base + window] = Formula::Expr(p.build());
        }
        let next = b.region("pack", roles);
        let size = top_bits + 1;
        let mut roles = forwards(w);
        for u in 0..w / size {
            let base = size * u;
            let mut p = PolyBuilder::new();
            for i in 0..top_bits {
                p.add_linear(base + i, 1 << i);
            }
            roles[base + top_bits] = Formula::Expr(p.build());
        }
        let top = b.region(&format!("pack-top{top_bits}"), roles);
        Self {
            top: Units::new(top, size, w / size),
            next: Units::new(next, unit, w / unit),
            zero: None,
            window,
            top_bits,
        }
    }

    /// `Σ b x^e` over `(e, b)`, exponents distinct and below 64; absent exponents in a window read a shared zero.
    pub fn pack(&mut self, b: &mut Builder, consts: &mut Constants, bits: &[(usize, Value)]) -> Value {
        assert!(!bits.is_empty());
        let mut at: Vec<Option<Value>> = vec![None; 64];
        for &(e, v) in bits {
            assert!(e < 64 && at[e].is_none(), "distinct exponents below 64");
            at[e] = Some(v);
        }
        let (window, top_bits) = (self.window, self.top_bits);
        let top_e = bits.iter().map(|&(e, _)| e).max().expect("a bit");
        let t_top = top_e / window;
        let top_k = top_e - window * t_top + 1;
        // The windows' cells: absent exponents (and a short top window's) read a shared zero, at forwards.
        let k_of = |t: usize| {
            if t == t_top && top_k <= top_bits {
                top_bits
            } else {
                window
            }
        };
        if (0..=t_top).any(|t| (0..k_of(t)).any(|i| at.get(window * t + i).copied().flatten().is_none()))
            && self.zero.is_none()
        {
            self.zero = Some(consts.fresh(b, K(0)));
        }
        let mut acc: Option<Value> = None;
        for t in (0..=t_top).rev() {
            let lo = window * t;
            let k = k_of(t);
            let cells: Vec<Value> = (0..k)
                .map(|i| {
                    at.get(lo + i)
                        .copied()
                        .flatten()
                        .or(self.zero)
                        .expect("a zero when a bit is absent")
                })
                .collect();
            let (row, base, acc_role) = match acc {
                None if k == top_bits => {
                    let (row, base) = self.top.next(b);
                    (row, base, base + top_bits)
                }
                None => {
                    // A wide top window: a `pack` unit from a fresh zero (it ends at the accumulator's slot).
                    let (row, base) = self.next.next(b);
                    let zero = consts.fresh(b, K(0));
                    b.place(row, base + window, zero);
                    (row, base, base + window)
                }
                Some(prev) => {
                    let (row, base) = self.next.next(b);
                    b.place(row, base + window, prev);
                    (row, base, base + window)
                }
            };
            for (i, &v) in cells.iter().enumerate() {
                b.place(row, base + i, v);
            }
            acc = Some(b.produce(row, acc_role));
        }
        acc.expect("a window")
    }
}

/// An element of `E` as three limb values.
pub type Limbs = [Value; 3];

/// Which `E` operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Mul,
    Add,
    Square,
}

/// The limbs of `a·b`, `a + b`, `a²` as polynomials of the cells `a` at `ra[l]`, `b` at `rb[l]`.
fn op_polys(op: Op, ra: [usize; 3], rb: [usize; 3]) -> [PolyBuilder; 3] {
    let q = |p: &mut PolyBuilder, i: usize, j: usize| p.add_quadratic(ra[i], rb[j], 1);
    let mut c: [PolyBuilder; 3] = Default::default();
    match op {
        Op::Add => {
            for l in 0..3 {
                c[l].add_linear(ra[l], 1);
                c[l].add_linear(rb[l], 1);
            }
        }
        Op::Mul => {
            // y³ = y + 1: c0 = a0b0 + a1b2 + a2b1, c1 = a0b1 + a1b0 + a1b2 + a2b1 + a2b2, c2 = a0b2 + a1b1 + a2b0 + a2b2.
            for (i, j) in [(0, 0), (1, 2), (2, 1)] {
                q(&mut c[0], i, j);
            }
            for (i, j) in [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)] {
                q(&mut c[1], i, j);
            }
            for (i, j) in [(0, 2), (1, 1), (2, 0), (2, 2)] {
                q(&mut c[2], i, j);
            }
        }
        Op::Square => {
            // (a0 + a1 y + a2 y²)² = a0² + a2² y + (a1² + a2²) y².
            c[0].add_quadratic(ra[0], ra[0], 1);
            c[1].add_quadratic(ra[2], ra[2], 1);
            c[2].add_quadratic(ra[1], ra[1], 1);
            c[2].add_quadratic(ra[2], ra[2], 1);
        }
    }
    c
}

/// `E` units: products and sums (a square is the product with itself, so one region fewer).
pub struct Arith {
    /// Slot operand ended at the unit: product, sum.
    ended: [Units; 2],
    /// Copies of a slot operand that cannot end at the unit (a unit with both operands forwarded would take 9 roles,
    /// which rows of 8 do not have): the copies end there.
    copies: Copies,
    /// Units by op (mul, add, square), slot operand ended / copied first.
    pub counts: [[usize; 2]; 3],
}

fn op_index(op: Op) -> usize {
    match op {
        Op::Mul => 0,
        Op::Add => 1,
        Op::Square => 2,
    }
}

impl Arith {
    pub fn new(b: &mut Builder) -> Self {
        let w = b.width();
        let names = ["mul", "add"];
        let ops = [Op::Mul, Op::Add];
        // In rows of 32 or more, the block fold's layout (`pi2::verifier::Fold::Block`): a unit an aligned block of 8
        // cells, so that its products lie in one half of the row (a unit of 6 at cells 12 .. 18 would straddle them).
        let block = w >= 32;
        let ended = std::array::from_fn(|k| {
            let size = if block { 8 } else { 6 };
            let mut roles = forwards(w);
            for u in 0..w / size {
                let base = size * u;
                let (ra, rb) = ([base, base + 1, base + 2], [base + 3, base + 4, base + 5]);
                for (l, p) in op_polys(ops[k], ra, rb).into_iter().enumerate() {
                    roles[base + l] = Formula::Expr(p.build());
                }
            }
            Units::new(b.region(&format!("e-{}", names[k]), roles), size, w / size)
        });
        let copies = Copies::new(b);
        Self {
            ended,
            copies,
            counts: [[0; 2]; 3],
        }
    }

    /// `op(a, b)` (`b` ignored for a square, which is `a·a`). With `end_a`, `a`'s limbs end here (they must have no
    /// other slot); otherwise copies of them do, `a` and `b` forwarded.
    pub fn op(&mut self, bld: &mut Builder, op: Op, a: Limbs, b: Limbs, end_a: bool) -> Limbs {
        self.counts[op_index(op)][!end_a as usize] += 1;
        let (k, b) = match op {
            Op::Mul => (0, b),
            Op::Square => (0, a),
            Op::Add => (1, b),
        };
        let a = if end_a { a } else { a.map(|l| self.copies.copy(bld, l)) };
        let (row, base) = self.ended[k].next(bld);
        for l in 0..3 {
            bld.place(row, base + l, a[l]);
            bld.place(row, base + 3 + l, b[l]);
        }
        std::array::from_fn(|l| bld.produce(row, base + l))
    }
}

/// Ports: a row whose roles `0..L` forward the limbs and whose last role pushes `Σ γ^l limb_l` outside.
pub struct Ports {
    /// Ports of 3 and 4 limbs, made first; of 5 (a root, a frame payload), and of more (a hybrid cut's wide ports),
    /// made when first asked for.
    units: Vec<Option<Units>>,
}

impl Ports {
    pub fn new(b: &mut Builder) -> Self {
        let mut ports = Self {
            units: (0..b.width()).map(|_| None).collect(),
        };
        ports.units_of(b, 3);
        ports.units_of(b, 4);
        ports
    }

    fn units_of(&mut self, b: &mut Builder, limbs: usize) -> &mut Units {
        self.units[limbs].get_or_insert_with(|| {
            let w = b.width();
            let mut roles = forwards(w);
            roles[w - 1] = Formula::Port((0..limbs as u8).collect());
            Units::new(b.region(&format!("port{limbs}"), roles), w, 1)
        })
    }

    pub fn port(&mut self, b: &mut Builder, limbs: &[Value], source: Source) {
        assert_eq!(limbs.len(), source.limbs());
        let w = b.width();
        let (row, _) = self.units_of(b, limbs.len()).next(b);
        for (l, &v) in limbs.iter().enumerate() {
            b.place(row, l, v);
        }
        b.port(row, w - 1, source);
    }
}
