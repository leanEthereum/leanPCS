// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in this
// repository's crates/vendor/leanvm-c445e3d5/primitives/src/hash.rs (vendored from leanVM) and used by crates/membership/quotient/src/circuit.rs, whose
// Keccak-f wiring (lane `x + 5y`, bit `z` at index `z`, lane `i` rotated by `RHO[i]` to `PI[i]`) this follows. MIT OR
// Apache-2.0; see AGENTS.md.
//! D16v's Keccak-f\[1600\] (SPEC-REC.md §2.4.1): rows of 16 positions, one χ row per `(round, plane y', z')`.
//!
//! A round `j` takes `A_(j−1)` and `D_j`. Its χ row for plane `y'` and slice `z'` pulls, for each `x'`, the source
//! lane `l` with `π(l) = (x', y')` at bit `z = z' − ρ_l`: `A_(j−1)[l][z]` at cell `x'` and `D_j[x(l)][z]` at cell
//! `5 + x'`, so `b_(x') = c_(x') + c_(5+x')`, and `χ_(x') = b_(x') + b_(x'+2) + b_(x'+1)·b_(x'+2)`.
//!
//! | region | rows a round | roles |
//! |---|---:|---|
//! | `k0` (plane 0) | 64 | 0–4: `A_j[x', 0] = χ_(x')` (+`RC` by `κ` at role 0); 5–9: `P_0[x'] = χ_(x')` (+`RC` at 5), the `D_j` cells ending here; 10–15: three D units |
//! | `k1` (planes 1–3, and 4 in round 23) | 192 | 0–4: `A_j[x', y'] = χ_(x')`; 5–9: forwards of `D_j`; 10–14: `P_(y') = P_(y'−1) + χ_(x')`, ending `P_(y'−1)`; 15: a spare slot (a constant, or dead) |
//! | `k4` (plane 4, rounds 0–22) | 64 | `k1`'s, and 15: `D_(j+1)[0][z'] = P_4[4] + c_15`, its own row's `C_(j+1)[4][z']` and the pulled `C_(j+1)[1][z'−1]` |
//! | `kd` | 160 a permutation | eight D units |
//! | `kprep` | 160 a permutation | two `C_0` units (5 forwards of the input's column, a slot pushing their sum, its pull a free end); two D units |
//!
//! A **D unit** (2 roles): a slot pulling one `C` operand (its end) and pushing `D[x][z] = C[x−1][z] + C[x+1][z−1]`,
//! and a forward of the other. `C_(j+1) = P_4` of round `j`, `C_0` is `kprep`'s. `D_(j+1)[0][·]` is the `k4` rows'
//! (a fifth of the D values, in rows that exist anyway); the others come from a pool of units kept across
//! permutations: the `k0` rows' (all made first), `kprep`'s, then new `kd` rows. Round 23's `P_4` is junk (the
//! framework ends it at free ends). A constant input bit (the first block's padding and capacity) is a fresh constant,
//! in a `k1` row's spare role 15: the round-0 χ slot ends it, a `kprep` forward reads it.
//!
//! The chains balance: `A_(j−1)` ends at its χ row (fan-out 1, the partial sums recompute χ where it is produced);
//! `D_j[x][z]` feeds the 5 lanes `(x, y)`, whose planes `2x + 3y` are distinct, so it is forwarded through four `k1`
//! rows and ends in one `k0` row; `C[x][z]` ends once and is forwarded once (`C_(j+1)[1][z]` ends at the `k4` row of
//! `z + 1`, `C_(j+1)[4][z]`, read in its own `k4` row, ends at a unit alone); the input ends at round 0's χ and is
//! forwarded through `kprep`. Per permutation (steady state) `1,536 + 6,144 + 160 + 160 = 8,000` rows, 128,000
//! positions.
//!
//! **The last round makes the lanes read alone** (`docs/leanvm/rec/SPEC-REC.md` §2.4.1): a permutation whose caller reads
//! its output's lanes `0 .. lanes` (a Keccak-256 digest: 4; a wide draw's rate: up to 17) makes round 23's χ rows of
//! planes `0 .. ⌈lanes/5⌉` only, so a digest's permutation drops 256 `k1` rows (123,904 positions). The other planes'
//! outputs are not made ([`super::keccak::UNMADE`]); their inputs `A_22` end at free ends (nothing reads them), and
//! `D_23[x][z]`, whose one plane-0 lane every last round makes, ends at its `k0` row as before. Rounds 0 … 22 are whole
//! (`C_23` needs every lane of `A_22`), so the lanes made are Keccak-f's exactly as in a whole permutation.

use std::collections::VecDeque;

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value, forwards};
use super::spec::Formula;

/// D16v's Keccak-f.
pub struct D16 {
    k0: u16,
    k1: u16,
    k4: u16,
    kd: u16,
    kprep: u16,
    /// Free D units: `(row, slot role)`, the forward at the next role.
    pool: VecDeque<(u32, usize)>,
}

/// `χ_(x')` on a χ row's cells: `b_i = c_i + c_(5+i)`.
fn chi(x: usize) -> PolyBuilder {
    let (x1, x2) = ((x + 1) % 5, (x + 2) % 5);
    let mut p = PolyBuilder::new()
        .linear(x, 1)
        .linear(5 + x, 1)
        .linear(x2, 1)
        .linear(5 + x2, 1);
    for a in [x1, 5 + x1] {
        for c in [x2, 5 + x2] {
            p.add_quadratic(a, c, 1);
        }
    }
    p
}

/// A D unit's slot at `s`: `c_s + c_(s+1)`.
fn d_unit(s: usize) -> Formula {
    Formula::Expr(PolyBuilder::new().linear(s, 1).linear(s + 1, 1).build())
}

impl D16 {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 16, "D16v's rows are 16 positions");
        let mut k0 = forwards(16);
        for x in 0..5 {
            k0[x] = Formula::Expr(chi(x).build());
            k0[5 + x] = Formula::Expr(chi(x).build());
        }
        for u in 0..3 {
            k0[10 + 2 * u] = d_unit(10 + 2 * u);
        }
        let mut k1 = forwards(16);
        for x in 0..5 {
            k1[x] = Formula::Expr(chi(x).build());
            let mut p = chi(x);
            p.add_linear(10 + x, 1);
            k1[10 + x] = Formula::Expr(p.build());
        }
        k1[15] = spare();
        // Plane 4 of rounds 0 … 22: `k1`'s roles, and at role 15 `D_(j+1)[0][z'] = C_(j+1)[4][z'] + c_15`, the row's own
        // `P_4[4]` (role 14's push) plus the pulled `C_(j+1)[1][z' − 1]`.
        let mut k4 = k1.clone();
        let mut d0 = chi(4);
        d0.add_linear(14, 1);
        d0.add_linear(15, 1);
        k4[15] = Formula::Expr(d0.build());
        let mut kd = forwards(16);
        for u in 0..8 {
            kd[2 * u] = d_unit(2 * u);
        }
        let mut kprep = forwards(16);
        for u in 0..2 {
            let base = 6 * u;
            let mut p = PolyBuilder::new();
            for i in 0..5 {
                p.add_linear(base + i, 1);
            }
            kprep[base + 5] = Formula::Expr(p.build());
        }
        kprep[12] = d_unit(12);
        kprep[14] = d_unit(14);
        Self {
            k0: b.region("keccak16/k0", k0),
            k1: b.region("keccak16/k1", k1),
            k4: b.region("keccak16/k4", k4),
            kd: b.region("keccak16/kd", kd),
            kprep: b.region("keccak16/kprep", kprep),
            pool: VecDeque::new(),
        }
    }

    /// A round's rows: 64 `k0` (their D units to the pool), `(planes − 1)` × 64 `k1` (their spare role to the
    /// constants): the χ rows of planes `0 .. planes`. With `k4`, plane 4's rows are `k4`'s, whose role 15 makes one
    /// of the next round's D values.
    fn round_rows(
        &mut self,
        b: &mut Builder,
        constants: &mut Constants,
        planes: usize,
        k4: bool,
    ) -> (Vec<u32>, Vec<Vec<u32>>) {
        let k0: Vec<u32> = (0..64).map(|_| b.row(self.k0)).collect();
        let k1: Vec<Vec<u32>> = (1..planes)
            .map(|plane| {
                let region = if k4 && plane == 4 { self.k4 } else { self.k1 };
                (0..64).map(|_| b.row(region)).collect()
            })
            .collect();
        for &row in &k0 {
            self.pool.extend((0..3).map(|u| (row, 10 + 2 * u)));
        }
        for (plane, rows) in (1..planes).zip(&k1) {
            if !(k4 && plane == 4) {
                for &row in rows {
                    constants.offer(row, 15);
                }
            }
        }
        (k0, k1)
    }

    /// A unit from the pool, or a new `kd` row's.
    fn unit(&mut self, b: &mut Builder) -> (u32, usize) {
        match self.pool.pop_front() {
            Some(unit) => unit,
            None => {
                let row = b.row(self.kd);
                self.pool.extend((1..8).map(|u| (row, 2 * u)));
                (row, 0)
            }
        }
    }

    /// `D[x][z]` for every `(x, z)` of `C = P_4` made in the `k4` rows `k4` (one a slice): `D[0][z]` at each row's role
    /// 15 (its own `C[4][z]` plus the pulled `C[1][z − 1]`), the others in units. Each `C[x][z]` ends once: `C[1][z]` at
    /// the `k4` row of slice `z + 1`, the others at the unit of `D[x − 1][z + 1]`; it is forwarded through the unit
    /// of `D[x + 1][z]` (`C[4][z]`, read in its own row, through none).
    fn d_k4(&mut self, b: &mut Builder, c: &[[Value; 64]; 5], k4: &[u32]) -> [[Value; 64]; 5] {
        let mut d = [[0; 64]; 5];
        for z in 0..64 {
            let row = k4[z];
            b.place(row, 15, c[1][(z + 63) % 64]);
            d[0][z] = b.produce(row, 15);
        }
        for x in 1..5 {
            for z in 0..64 {
                let (row, s) = self.unit(b);
                b.place(row, s, c[(x + 1) % 5][(z + 63) % 64]);
                b.place(row, s + 1, c[x - 1][z]);
                d[x][z] = b.produce(row, s);
            }
        }
        d
    }

    /// `D[x][z] = C[x−1][z] + C[x+1][z−1]` for every `(x, z)`, in units from the pool.
    fn d(&mut self, b: &mut Builder, c: &[[Value; 64]; 5]) -> [[Value; 64]; 5] {
        let mut d = [[0; 64]; 5];
        for x in 0..5 {
            for z in 0..64 {
                let (row, s) = self.unit(b);
                b.place(row, s, c[(x + 4) % 5][z]);
                b.place(row, s + 1, c[(x + 1) % 5][(z + 63) % 64]);
                d[x][z] = b.produce(row, s);
            }
        }
        d
    }
}

impl D16 {
    /// The permutation of `input` (index `64·lane + z`), whose constant bits it makes from `constants` (after
    /// offering its rows' spare slots to it). Returns the output's 1600 values, of which the caller reads lanes
    /// `0 .. lanes` only: the last round makes the planes of those lanes alone, the others' bits are [`UNMADE`].
    pub fn permute(&mut self, b: &mut Builder, constants: &mut Constants, input: &[Bit], lanes: usize) -> Vec<Value> {
        assert_eq!(input.len(), 1600);
        assert!((1..=25).contains(&lanes));
        // The last round's planes: those of the lanes read (lane `x + 5y` is plane `y`'s). The other planes' χ rows of
        // round 23 are not made: their outputs are unread, and so are their inputs `A_22` (which end at free ends) and
        // `D_23` (whose chain ends at plane 0's row).
        let last_planes = lanes.div_ceil(5);
        // Every round's rows first: their k1 rows' spare role 15 holds the input's constants, their k0 rows' D units
        // are in the pool from the start.
        let mut rounds: Vec<(Vec<u32>, Vec<Vec<u32>>)> =
            (0..24).map(|j| self.round_rows(b, constants, if j == 23 { last_planes } else { 5 }, j < 23)).collect();
        rounds.reverse();
        let mut a: Vec<Value> = input
            .iter()
            .map(|&x| match x {
                Bit::V(v) => v,
                Bit::Zero => constants.fresh(b, K(0)),
                Bit::One => constants.fresh(b, K(1)),
            })
            .collect();

        // C_0: two column sums a kprep row, and its two D units into the pool.
        let mut c = [[0; 64]; 5];
        let mut row = 0;
        for u in 0..320 {
            let (x, z) = (u % 5, u / 5);
            if u % 2 == 0 {
                row = b.row(self.kprep);
                self.pool.extend([(row, 12), (row, 14)]);
            }
            let base = 6 * (u % 2);
            for y in 0..5 {
                b.place(row, base + y, a[64 * (x + 5 * y) + z]);
            }
            c[x][z] = b.produce(row, base + 5);
        }
        let mut d = self.d(b, &c);

        // Where lane `l`'s bit `z` is read: plane `π(l) / 5`, cell `π(l) mod 5`, slice `z + ρ_l`.
        for (j, &rc) in RC.iter().enumerate() {
            let (k0, k1) = rounds.pop().expect("a round's rows");
            let planes = 1 + k1.len();
            let row_of = |plane: usize, z: usize| if plane == 0 { k0[z] } else { k1[plane - 1][z] };
            for l in 0..25 {
                let (xp, yp) = (PI[l] % 5, PI[l] / 5);
                if yp >= planes {
                    continue;
                }
                for z in 0..64 {
                    let row = row_of(yp, (z + RHO[l] as usize) % 64);
                    b.place(row, xp, a[64 * l + z]);
                    b.place(row, 5 + xp, d[l % 5][z]);
                }
            }
            let mut out = vec![UNMADE; 1600];
            let mut p = [[0; 64]; 5];
            for (z, &row) in k0.iter().enumerate() {
                if rc >> z & 1 == 1 {
                    b.set_kappa(row, 0, K(1));
                    b.set_kappa(row, 5, K(1));
                }
                for x in 0..5 {
                    out[64 * x + z] = b.produce(row, x);
                    // Without plane 1's rows, P_0 is read by none: its slot pushes junk.
                    if planes > 1 {
                        p[x][z] = b.produce(row, 5 + x);
                    }
                }
            }
            for (yp, rows) in k1.iter().enumerate().map(|(i, r)| (i + 1, r)) {
                for (z, &row) in rows.iter().enumerate() {
                    for x in 0..5 {
                        b.place(row, 10 + x, p[x][z]);
                    }
                    for x in 0..5 {
                        out[64 * (x + 5 * yp) + z] = b.produce(row, x);
                        p[x][z] = b.produce(row, 10 + x);
                    }
                }
            }
            a = out;
            if j < 23 {
                c = p;
                d = self.d_k4(b, &c, &k1[3]);
            }
        }
        a
    }
}
