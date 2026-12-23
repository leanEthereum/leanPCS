// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in leanVM's
// `keccak256` (`primitives::hash`), with D8t's wiring (`keccak8`). MIT OR Apache-2.0; see AGENTS.md.
//! **D8t on two permutations at once** (`notes/x6h-arith.md`; an exploration: the circuit layer only, π2's PIOP does
//! not take its cubic χ yet). Every Keccak cell holds the same state bit of two independent permutations `A`, `B` as
//! an element of `GF(4) ⊂ K` (`pack4`): `a_A·ω + a_B` before a χ, `a_A + ω·a_B` after it (the instances swap at
//! every χ; 24 rounds, so a permutation's output is packed as its input).
//!
//! | region | rows | roles (pull: push) |
//! |---|---:|---|
//! | `keccak8/theta`, `keccak8/d` | D8t's | D8t's: sums of cells, which are the XOR of both instances |
//! | `keccak8p/chi`, a χ row `(·, y', z')` | `64 · planes` a round | 0–4: `χ'_x = ω(c_x² + c_(x+2)² + c_(x+1) c_(x+2)) + ω²(c_(x+1)² c_(x+2) + c_(x+1) c_(x+2)²)`, role 0 plus `ω² c_7`; 5–7: D8t's (`D`, a spare, ι's cell: a one or the spare's zero) |
//! | `keccak8p/pack` | 400 a pair at most | cells `2k`, `2k + 1`: the bits of `A` and `B`; role `2k`: `ω c_(2k) + c_(2k+1)`; role `2k + 1`: `c_(2k+1)² + c_(2k+1)`, to a zero port when `B`'s bit is a value |
//! | `keccak8p/unpack` | 16 a lane read | cells `k < 4`: packed outputs; role `k`: `c_k + c_k²` (`A`'s bit), role `4 + k`: `ω² c_k + ω c_k²` (`B`'s) |
//!
//! A pair of permutations takes D8t's rows of one (`24 · 640 · 8 = 122,880` positions) and its packing: one position
//! a bit packed or unpacked. **Correctness**: D8t's induction (`docs/recursion.md` §3) on cells of `GF(4)`: the packed
//! inputs are `GF(4)`-combinations of bits, sums and `χ'` keep `GF(4)` (their coefficients are in it), and on `GF(4)`
//! `χ'` is χ on both instances, swapped (`pack4`'s exhaustive test); ι's `ω²` sets the bit in both.
//!
//! **The second permutation's bits are checked.** A sponge pairs consecutive permutations, and the second's input
//! depends on the first's output, unpacked from the pair's own cells: a loop, on which "inputs are bits" is no
//! induction (a toy system of this shape has solutions outside `GF(4)`). So every input bit of `B` that is a value
//! pushes `c² + c` to a zero port: `B`'s bits are bits whatever they depend on, `A`'s are by induction on the pairs
//! (they depend on earlier pairs alone), the cells are in `GF(4)`, and the pair computes Keccak-f on both.

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value};
use super::pack4::omega;
use super::spec::Formula;

/// D8t's Keccak-f on two permutations a cell.
pub struct D8p {
    theta: u16,
    chi: u16,
    d: u16,
    pack: u16,
    unpack: u16,
    /// The booleanity checks of the second permutations' input bits (`c² + c` of each, pushed by its `pack` slot's odd
    /// role): values that must be zero, which the caller binds to zero ports ([`D8p::take_checks`]).
    checks: Vec<Value>,
    /// Free D units of `d` rows, as `keccak8::D8`'s.
    pool: Vec<(u32, usize)>,
    /// The `pack` row being filled and its next pair; the `unpack` row and its next cell.
    packing: Option<(u32, usize)>,
    unpacking: Option<(u32, usize)>,
}

/// `c_s + c_(s+1)`.
fn d_unit(s: usize) -> Formula {
    Formula::Expr(PolyBuilder::new().linear(s, 1).linear(s + 1, 1).build())
}

/// `χ'_x` on a χ row's cells `0..5` (`pack4::chi_swapped`), plus `ω² c_7` at `x = 0` (ι).
fn chi(x: usize, w: u64, w2: u64) -> Formula {
    let (x1, x2) = ((x + 1) % 5, (x + 2) % 5);
    let p = PolyBuilder::new()
        .quadratic(x, x, w)
        .quadratic(x2, x2, w)
        .quadratic(x1, x2, w)
        .cubic(x1, x1, x2, w2)
        .cubic(x1, x2, x2, w2);
    Formula::Expr(if x == 0 { p.linear(7, w2) } else { p }.build())
}

impl D8p {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 8, "D8t's rows are 8 positions");
        let w = omega();
        let (w, w2) = (w.0, (w * w).0);
        let column = || {
            let mut p = PolyBuilder::new();
            for y in 0..5 {
                p.add_linear(y, 1);
            }
            Formula::Expr(p.build())
        };
        let mut theta: Vec<Formula> = (0..5)
            .map(|y| Formula::Expr(PolyBuilder::new().linear(y, 1).linear(7, 1).build()))
            .collect();
        theta.extend([column(), column(), spare()]);
        let mut chi_roles: Vec<Formula> = (0..5).map(|x| chi(x, w, w2)).collect();
        chi_roles.extend([d_unit(5), spare(), Formula::Forward]);
        let d: Vec<Formula> = (0..8).map(|c| if c % 2 == 0 { d_unit(c) } else { spare() }).collect();
        let pack: Vec<Formula> = (0..8)
            .map(|c| {
                if c % 2 == 0 {
                    Formula::Expr(PolyBuilder::new().linear(c, w).linear(c + 1, 1).build())
                } else {
                    // `c² + c`: zero iff the second permutation's bit is one.
                    Formula::Expr(PolyBuilder::new().linear(c, 1).quadratic(c, c, 1).build())
                }
            })
            .collect();
        let unpack: Vec<Formula> = (0..8)
            .map(|c| {
                Formula::Expr(if c < 4 {
                    PolyBuilder::new().linear(c, 1).quadratic(c, c, 1).build()
                } else {
                    PolyBuilder::new().linear(c - 4, w2).quadratic(c - 4, c - 4, w).build()
                })
            })
            .collect();
        Self {
            theta: b.region("keccak8/theta", theta),
            chi: b.region("keccak8p/chi", chi_roles),
            d: b.region("keccak8/d", d),
            pack: b.region("keccak8p/pack", pack),
            unpack: b.region("keccak8p/unpack", unpack),
            pool: Vec::new(),
            checks: Vec::new(),
            packing: None,
            unpacking: None,
        }
    }

    fn unit(&mut self, b: &mut Builder) -> (u32, usize) {
        match self.pool.pop() {
            Some(unit) => unit,
            None => {
                let row = b.row(self.d);
                self.pool.extend((1..4).rev().map(|u| (row, 2 * u)));
                (row, 0)
            }
        }
    }

    /// The values that must be zero for the circuit to bind Keccak-f: the caller sends them to zero ports (three a
    /// port), once every pair is made.
    pub fn take_checks(&mut self) -> Vec<Value> {
        std::mem::take(&mut self.checks)
    }

    /// The cell `x_A·ω + x_B` of two bits. With `check`, `x_B² + x_B` is a value that must be zero ([`D8p::checks`]):
    /// the second permutation's input may depend on the first's output, which is unpacked from this pair's own cells,
    /// so it is no bit by induction and is checked.
    fn pack(&mut self, b: &mut Builder, xa: Value, xb: Value, check: bool) -> Value {
        let (row, k) = match self.packing.take() {
            Some(slot) => slot,
            None => (b.row(self.pack), 0),
        };
        b.place(row, 2 * k, xa);
        b.place(row, 2 * k + 1, xb);
        if k < 3 {
            self.packing = Some((row, k + 1));
        }
        if check {
            let zero = b.produce(row, 2 * k + 1);
            self.checks.push(zero);
        }
        b.produce(row, 2 * k)
    }

    /// The bits `(x_A, x_B)` of a cell `x_A·ω + x_B`; `x_A` is the reserved value `bound`, if any.
    fn unpack(&mut self, b: &mut Builder, cell: Value, bound: Option<Value>) -> (Value, Value) {
        let (row, k) = match self.unpacking.take() {
            Some(slot) => slot,
            None => (b.row(self.unpack), 0),
        };
        b.place(row, k, cell);
        if k < 3 {
            self.unpacking = Some((row, k + 1));
        }
        let xa = match bound {
            Some(v) => {
                b.bind(v, row, k);
                v
            }
            None => b.produce(row, k),
        };
        (xa, b.produce(row, 4 + k))
    }

    /// The permutations of `input_a` and `input_b` (index `64·lane + z`). Returns both outputs' 1600 values, of which
    /// the callers read lanes `0 .. lanes.0` and `0 .. lanes.1` only (the last round makes the larger's planes; the
    /// bits past it are [`UNMADE`]). `bound`: the first output's values, reserved before (`Builder::reserve`, their
    /// words the permutation's), which the unpacking binds.
    pub fn permute_pair(
        &mut self,
        b: &mut Builder,
        constants: &mut Constants,
        input_a: &[Bit],
        input_b: &[Bit],
        lanes: (usize, usize),
        bound: Option<&[Value]>,
    ) -> (Vec<Value>, Vec<Value>) {
        assert_eq!((input_a.len(), input_b.len()), (1600, 1600));
        let lanes = lanes.0.max(lanes.1);
        assert!((1..=25).contains(&lanes));
        let last_planes = lanes.div_ceil(5);
        let rounds: Vec<(Vec<u32>, Vec<u32>)> = (0..24)
            .map(|j| {
                let planes = if j == 23 { last_planes } else { 5 };
                let theta: Vec<u32> = (0..320).map(|_| b.row(self.theta)).collect();
                let chi: Vec<u32> = (0..64 * planes).map(|_| b.row(self.chi)).collect();
                (theta, chi)
            })
            .collect();
        for (theta, _) in rounds.iter().rev() {
            for &row in theta.iter().rev() {
                constants.offer(row, 7);
            }
        }
        // The packed input: a zero cell where both bits are the constant zero, else a `pack` slot.
        let bit = |b: &mut Builder, constants: &mut Constants, x: Bit| match x {
            Bit::V(v) => v,
            Bit::Zero => constants.fresh(b, K(0)),
            Bit::One => constants.fresh(b, K(1)),
        };
        let mut a: Vec<Value> = Vec::with_capacity(1600);
        for (&xa, &xb) in input_a.iter().zip(input_b) {
            a.push(if matches!((xa, xb), (Bit::Zero, Bit::Zero)) {
                constants.fresh(b, K(0))
            } else {
                let (va, vb) = (bit(b, constants, xa), bit(b, constants, xb));
                self.pack(b, va, vb, matches!(xb, Bit::V(_)))
            });
        }
        for (j, (theta, chi_rows)) in rounds.iter().enumerate() {
            let planes = chi_rows.len() / 64;
            let th = |x: usize, z: usize| theta[64 * x + z];
            for x in 0..5 {
                for z in 0..64 {
                    for y in 0..5 {
                        b.place(th(x, z), y, a[64 * (x + 5 * y) + z]);
                    }
                }
            }
            let mut c = [[0; 64]; 5];
            let mut c2 = [[0; 64]; 5];
            for x in 0..5 {
                for z in 0..64 {
                    c[x][z] = b.produce(th(x, z), 5);
                    c2[x][z] = b.produce(th(x, z), 6);
                }
            }
            for x in 0..5 {
                for z in 0..64 {
                    let k = 64 * x + z;
                    let (row, s) = if k < chi_rows.len() {
                        (chi_rows[k], 5)
                    } else {
                        self.unit(b)
                    };
                    b.place(row, s, c[(x + 4) % 5][z]);
                    b.place(row, s + 1, c2[(x + 1) % 5][(z + 63) % 64]);
                    let d = b.produce(row, s);
                    b.place(th(x, z), 7, d);
                }
            }
            for l in 0..25 {
                let (x, y) = (l % 5, l / 5);
                let (xp, yp) = (PI[l] % 5, PI[l] / 5);
                if yp >= planes {
                    continue;
                }
                for z in 0..64 {
                    let v = b.produce(th(x, z), y);
                    b.place(chi_rows[64 * yp + (z + RHO[l] as usize) % 64], xp, v);
                }
            }
            let mut out = vec![UNMADE; 1600];
            let rc = RC[j];
            for yp in 0..planes {
                for z in 0..64 {
                    let row = chi_rows[64 * yp + z];
                    // ι's cell 7, read by role 0 with the coefficient ω²: a one, or the row's own spare zero.
                    let iota = if yp == 0 && rc >> z & 1 == 1 {
                        constants.fresh(b, K(1))
                    } else {
                        b.produce(row, 6)
                    };
                    b.place(row, 7, iota);
                    for x in 0..5 {
                        out[64 * (x + 5 * yp) + z] = b.produce(row, x);
                    }
                }
            }
            a = out;
        }
        // 24 χ's: the outputs are packed as the inputs.
        let (mut out_a, mut out_b) = (vec![UNMADE; 1600], vec![UNMADE; 1600]);
        for i in 0..64 * lanes {
            let reserved = bound.map(|v| v[i]).filter(|&v| v != UNMADE);
            (out_a[i], out_b[i]) = self.unpack(b, a[i], reserved);
        }
        (out_a, out_b)
    }
}

#[cfg(test)]
mod tests {
    use leanvm_statement::transcript::keccak256;

    use super::super::spec::PublicInputs;
    use super::super::units::Bools;
    use super::*;

    fn xorshift(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    /// One block of Keccak-256's sponge on `message` (under 136 bytes): its bits free, the padding constant.
    fn block(b: &mut Builder, bools: &mut Bools, message: &[u8]) -> Vec<Bit> {
        assert!(message.len() < 136);
        let mut bytes = [0u8; 200];
        bytes[..message.len()].copy_from_slice(message);
        bytes[message.len()] ^= 0x01;
        bytes[135] ^= 0x80;
        (0..1600)
            .map(|i| {
                let bit = bytes[i / 8] >> (i % 8) & 1 == 1;
                if i / 8 < message.len() {
                    Bit::V(bools.bit_and_copy(b, bit).1)
                } else if bit {
                    Bit::One
                } else {
                    Bit::Zero
                }
            })
            .collect()
    }

    /// Pairs of messages hashed two a cell: every pull is its push, the digests are Keccak-256's, a changed word is
    /// caught; the positions a pair.
    #[test]
    fn packed_pairs_are_keccak256() {
        let mut seed = 0x1357_9bdf_0246_8aceu64;
        let lengths = [(0usize, 135usize), (32, 1), (80, 80), (135, 17)];
        let messages: Vec<(Vec<u8>, Vec<u8>)> = lengths
            .iter()
            .map(|&(la, lb)| {
                let mut m = |len: usize| (0..len).map(|_| xorshift(&mut seed) as u8).collect::<Vec<u8>>();
                (m(la), m(lb))
            })
            .collect();
        let mut b = Builder::new(3);
        let mut constants = Constants::new();
        let mut bools = Bools::new(&mut b);
        let mut keccak = D8p::new(&mut b);
        let mut digests = Vec::new();
        let mut rows = Vec::new();
        for (ma, mb) in &messages {
            let before = b.rows();
            let (ia, ib) = (block(&mut b, &mut bools, ma), block(&mut b, &mut bools, mb));
            let free = b.rows() - before;
            let (oa, ob) = keccak.permute_pair(&mut b, &mut constants, &ia, &ib, (4, 4), None);
            rows.push(b.rows() - before - free);
            digests.push((oa[..256].to_vec(), ob[..256].to_vec()));
        }
        constants.close(&mut b);
        let f = b.finish();
        let public = PublicInputs {
            statement: [0; 32],
            roots: vec![],
            elements: vec![],
            claim_hashes: vec![],
        };
        assert_eq!(
            f.circuit.check(&f.witness, &public),
            Ok(()),
            "every pull equals its push"
        );
        let bytes = |digest: &[Value]| {
            let mut out = [0u8; 32];
            for (i, &v) in digest.iter().enumerate() {
                let w = f.words[v as usize];
                assert!(w == K(0) || w == K(1), "a digest bit is a bit");
                out[i / 8] |= (w.0 as u8) << (i % 8);
            }
            out
        };
        for ((ma, mb), (da, db)) in messages.iter().zip(&digests) {
            assert_eq!(bytes(da), keccak256(ma));
            assert_eq!(bytes(db), keccak256(mb));
        }
        // Every Keccak cell is in GF(4): w⁴ = w on the whole witness (bits, packed cells, zeros).
        assert!(f.witness.iter().all(|&w| w.square().square() == w));
        println!(
            "rows a pair (a digest's lanes, packing included): {rows:?}; {:?}",
            f.stats
        );
        let wired: Vec<usize> = (0..f.stats.positions_used)
            .filter(|&i| f.circuit.sigma[i] as usize != i)
            .collect();
        for k in 0..40 {
            let mut w = f.witness.clone();
            let i = wired[(xorshift(&mut seed) as usize) % wired.len()];
            // Another element of GF(4) half of the time, any word otherwise.
            w[i] = w[i] + if k % 2 == 0 { omega() } else { K(2 + k) };
            assert!(f.circuit.check(&w, &public).is_err(), "a change at {i} is caught");
        }
    }
}
