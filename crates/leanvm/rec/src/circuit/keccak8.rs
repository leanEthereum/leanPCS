// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in leanVM's
// `keccak256` (`primitives::hash`), with SPEC-REC.md §2.4.1's wiring (lane `x + 5y`, bit `z` at index `z`, lane `i`
// rotated by `RHO[i]` to `PI[i]`). MIT OR Apache-2.0; see AGENTS.md.
//! D8t's Keccak-f\[1600\] (`docs/night/rd8t.md`): rows of 8 positions, two row arrays a round, each aligned with one
//! layer: a **Θ row** is a θ column `(x, ·, z)`, a **Χ row** a χ row `(·, y', z')`; ρπ, which is wiring anyway, joins
//! them.
//!
//! | region | rows a round | roles (pull: push) |
//! |---|---:|---|
//! | `theta` | 320 | 0–4 (`A_(j−1)[x, y, z]`): `b = c_y + c_7`, to the Χ row of `ρπ(x, y, z)`; 5, 6 (a free end): `C_j[x][z] = Σ_(y<5) c_y`, to two D slots; 7 (`D_j[x][z]`): a spare slot (a constant, or junk) |
//! | `chi` | `64 · planes` | 0–4 (`b`): `χ_x = c_x + c_(x+2) + c_(x+1) c_(x+2)` (role 0: `+ c_7`, ι), to round `j + 1`'s Θ row; 5 (`C_j[x−1][z]`): `D_j[x][z] = c_5 + c_6`, to its Θ row's role 7; 6 (`C_j[x+1][z−1]`): a spare slot, pushing 0 to role 7 (but where `RC` is 1); 7 (`RC_j[z']` at plane 0, else 0): a forward, `RC`'s one from the `one` region (`docs/night/rgas2.md`: no setup constant) |
//! | `d` | the last round's D values no Χ row holds | four D units: `2u` (`C[x−1][z]`): `D = c_(2u) + c_(2u+1)`; `2u + 1` (`C[x+1][z−1]`): a spare slot |
//!
//! **Every value has fan-out one**, so no forward carries a Keccak value: `A_(j−1)` ends at its Θ row (the column's
//! sum `C_j` is the row's own), `D_j[x][z]` at its Θ row's role 7 (read by the row's five `b`), each `b` at its Χ row,
//! `C_j[x][z]` is pushed twice (roles 5 and 6) and each copy ends at the D slot of one of its two consumers
//! (`D[x+1][z]` reads `C[x][z]` at role 5, `D[x−1][z+1]` at role 6). Every formula has degree ≤ 2 in its row's cells;
//! every placed cell is read by a formula of its row (role 7 by roles 0–4, role 6 of a Χ row by role 5).
//!
//! **Positions**: `24 · 640 · 8 = 122,880` a permutation. The D values of round `j` are made in round
//! `j`'s Χ rows (one a row: 320 rows, 320 values), so no `kprep` nor `kd` rows.
//!
//! **The last round makes the lanes read alone** (`SPEC-REC.md` §2.4.1): a permutation whose caller reads
//! lanes `0 .. lanes` makes round 23's Χ rows of planes `0 .. ⌈lanes/5⌉` only; its Θ rows are all made (`C_23`
//! reads every lane of `A_22`, and each column holds one lane of plane 0), their pushes to planes not made are junk,
//! and the D values the missing Χ rows would hold are made in `d` rows (four a row): a digest's permutation is
//! `23 · 5,120 + 320 · 8 + 64 · 8 + 64 · 8 = 121,344` positions.

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value};
use super::spec::Formula;

/// D8t's Keccak-f.
pub struct D8 {
    theta: u16,
    chi: u16,
    d: u16,
    /// Free D units of `d` rows: `(row, slot role)`, the other operand's slot at the next role.
    pool: Vec<(u32, usize)>,
}

/// `χ_x` on a Χ row's cells `0..5`.
fn chi(x: usize) -> Formula {
    let (x1, x2) = ((x + 1) % 5, (x + 2) % 5);
    Formula::Expr(
        PolyBuilder::new()
            .linear(x, 1)
            .linear(x2, 1)
            .quadratic(x1, x2, 1)
            .build(),
    )
}

/// `c_s + c_(s+1)`.
fn d_unit(s: usize) -> Formula {
    Formula::Expr(PolyBuilder::new().linear(s, 1).linear(s + 1, 1).build())
}

/// The ones ι takes in a permutation: `RC`'s set bits over the 24 rounds (86).
pub fn iota_ones() -> usize {
    RC.iter().map(|rc| rc.count_ones() as usize).sum()
}

impl D8 {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 8, "D8t's rows are 8 positions");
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
        let mut chi_roles: Vec<Formula> = (0..5).map(chi).collect();
        // ι: `χ_0 + c_7`, the cell 7 holding `RC_j[z']` (plane 0), else 0.
        chi_roles[0] = Formula::Expr(
            PolyBuilder::new()
                .linear(0, 1)
                .linear(2, 1)
                .quadratic(1, 2, 1)
                .linear(7, 1)
                .build(),
        );
        chi_roles.extend([d_unit(5), spare(), Formula::Forward]);
        let d: Vec<Formula> = (0..8).map(|c| if c % 2 == 0 { d_unit(c) } else { spare() }).collect();
        Self {
            theta: b.region("keccak8/theta", theta),
            chi: b.region("keccak8/chi", chi_roles),
            d: b.region("keccak8/d", d),
            pool: Vec::new(),
        }
    }

    /// A D unit of a `d` row.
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

    /// The permutation of `input` (index `64·lane + z`), whose constant bits it makes from `constants` (after
    /// offering its Θ rows' spare role 7 to it). Returns the output's 1600 values, of which the caller reads lanes
    /// `0 .. lanes` only: the last round makes the Χ rows of those lanes' planes alone, the others' bits are
    /// [`UNMADE`].
    pub fn permute(&mut self, b: &mut Builder, constants: &mut Constants, input: &[Bit], lanes: usize) -> Vec<Value> {
        assert_eq!(input.len(), 1600);
        assert!((1..=25).contains(&lanes));
        let last_planes = lanes.div_ceil(5);
        // Every round's rows first: their Θ rows' spare role 7 holds the input's constants.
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
        let mut a: Vec<Value> = input
            .iter()
            .map(|&x| match x {
                Bit::V(v) => v,
                Bit::Zero => constants.fresh(b, K(0)),
                Bit::One => constants.fresh(b, K(1)),
            })
            .collect();
        for (j, (theta, chi_rows)) in rounds.iter().enumerate() {
            let planes = chi_rows.len() / 64;
            // Θ row of column (x, z): `theta[64 x + z]`; Χ row of (y', z'): `chi_rows[64 y' + z']`.
            let th = |x: usize, z: usize| theta[64 * x + z];
            for x in 0..5 {
                for z in 0..64 {
                    for y in 0..5 {
                        b.place(th(x, z), y, a[64 * (x + 5 * y) + z]);
                    }
                }
            }
            // C, twice a column.
            let mut c = [[0; 64]; 5];
            let mut c2 = [[0; 64]; 5];
            for x in 0..5 {
                for z in 0..64 {
                    c[x][z] = b.produce(th(x, z), 5);
                    c2[x][z] = b.produce(th(x, z), 6);
                }
            }
            // D[x][z] = C[x−1][z] + C[x+1][z−1], at a Χ row's role 5 (or a `d` unit), to its Θ row's role 7.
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
            // b = A + D, to the Χ row of its lane's plane π(l) / 5, cell π(l) mod 5, slice z + ρ_l.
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
                    // ι's bit at cell 7, read by role 0: a one, or the row's own spare zero (role 6).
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
        a
    }
}
