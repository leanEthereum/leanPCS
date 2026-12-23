// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in leanVM's
// `keccak256` (`primitives::hash`), with D8t's wiring (lane `x + 5y`, bit `z` at index `64·lane + z`, lane `i` rotated
// by `RHO[i]` to `PI[i]`). MIT OR Apache-2.0; see AGENTS.md.
//! S64's Keccak-f\[1600\] (`docs/night/s64.md`): rows of 64 positions, **one row two adjacent slices** `(·, ·, 2r)`
//! and `(·, ·, 2r + 1)` of χ's output: S32's slice row (`keccak32`) twice, the second slice's θ reading the first's
//! column sums inside the row, so a row pulls only the previous row's five sums.
//!
//! | region | rows a permutation | cells (pulls) | roles (pushes) |
//! |---|---:|---|---|
//! | `theta` | 32 (round 0's θ) | `25s + x + 5y`: the input `A[x, y, 2r + s]`; `50 + x`: `C[x][2r − 1]` | `25s + x + 5y`: θ's output, to round 0's row of `ρπ(x, y, 2r + s)`; `50 + x`: `C[x][2r + 1]`, to row `r + 1`; 55 … 63: spare |
//! | `slice` | `23 · 32` (rounds 0 … 22) | `25s + x + 5y`: `B_j[x, y, 2r + s]`; `50 + x`: `C_(j+1)[x][2r − 1]`; `55 + s`: `RC_j[2r + s]` at lane 0 | `25s + x + 5y`: `χ_s[x, y] + Σ_y' χ_s[x−1, y'] + C_(j+1)[x+1][2r + s − 1]` (slice 1's last term `Σ_y' χ_0[x+1, y']`, in the row); `50 + x`: `Σ_y χ_1[x, y]`, to row `r + 1`; 55 … 63: spare |
//! | `chi` | `⌈64 · planes / 10⌉` (round 23) | ten plane-rows `k`: `5k + x`: `B_23`; `50 + k`: plane-row `k`'s ι bit | `5k + x`: `χ_x` (+ ι), the output; `50 … 64`: spare |
//!
//! **Positions**: `(1 + 23) · 32 · 64 = 49,152` a permutation, exactly S32's: a row of 64 holds two slices (57 cells
//! used), never three (`3 · 25 + 5 > 64`). The rows halve, the positions do not.

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value};
use super::spec::Formula;

/// S64's Keccak-f.
pub struct S64 {
    theta: u16,
    slice: u16,
    chi: u16,
}

/// The cell of `(x, y)` (lane `x + 5y`) in slice `s` of the row.
fn cell(s: usize, x: usize, y: usize) -> usize {
    25 * s + x % 5 + 5 * y
}

/// The cells of the previous slice's column sums, and of slice `s`'s ι bit.
const SUMS: usize = 50;
const IOTA: usize = 55;
/// Plane-rows a `chi` row (their ι bits at `50 + k`).
const CHI_PLANES: usize = 10;

/// `χ_s[x, y]` on a slice row's cells (`+` slice `s`'s ι cell at `(0, 0)`), or the cell alone for the linear θ row.
fn chi(s: usize, x: usize, y: usize, linear: bool) -> PolyBuilder {
    let x = x % 5;
    if linear {
        return PolyBuilder::new().linear(cell(s, x, y), 1);
    }
    let p = PolyBuilder::new()
        .linear(cell(s, x, y), 1)
        .linear(cell(s, x + 2, y), 1)
        .quadratic(cell(s, x + 1, y), cell(s, x + 2, y), 1);
    if (x, y) == (0, 0) { p.linear(IOTA + s, 1) } else { p }
}

/// `Σ_y χ_s[x, y]` (or `Σ_y c` for the linear θ row).
fn column(s: usize, x: usize, linear: bool) -> PolyBuilder {
    let mut p = PolyBuilder::new();
    for y in 0..5 {
        p.add(&chi(s, x, y, linear));
    }
    p
}

impl S64 {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 64, "S64's rows are 64 positions");
        let rows = |linear: bool| -> Vec<Formula> {
            let mut roles = Vec::with_capacity(64);
            for s in 0..2 {
                for y in 0..5 {
                    for x in 0..5 {
                        let mut p = chi(s, x, y, linear);
                        p.add(&column(s, x + 4, linear));
                        if s == 0 {
                            p.add_linear(SUMS + (x + 1) % 5, 1);
                        } else {
                            p.add(&column(0, x + 1, linear));
                        }
                        roles.push(Formula::Expr(p.build()));
                    }
                }
            }
            for x in 0..5 {
                roles.push(Formula::Expr(column(1, x, linear).build()));
            }
            roles.extend((IOTA..64).map(|_| spare()));
            roles
        };
        let mut chi_roles: Vec<Formula> = Vec::with_capacity(64);
        for k in 0..CHI_PLANES {
            for x in 0..5 {
                let (x1, x2) = (5 * k + (x + 1) % 5, 5 * k + (x + 2) % 5);
                let mut p = PolyBuilder::new()
                    .linear(5 * k + x, 1)
                    .linear(x2, 1)
                    .quadratic(x1, x2, 1);
                if x == 0 {
                    p.add_linear(5 * CHI_PLANES + k, 1);
                }
                chi_roles.push(Formula::Expr(p.build()));
            }
        }
        chi_roles.extend((5 * CHI_PLANES..64).map(|_| spare()));
        Self {
            theta: b.region("keccak64/theta", rows(true)),
            slice: b.region("keccak64/slice", rows(false)),
            chi: b.region("keccak64/chi", chi_roles),
        }
    }

    /// The permutation of `input` (index `64·lane + z`), its constant bits made from `constants` (after offering its
    /// spare roles to it). Returns the output's 1600 values, of which the caller reads lanes `0 .. lanes` only: the
    /// last round makes those lanes' planes alone, the others' bits are [`UNMADE`].
    pub fn permute(&mut self, b: &mut Builder, constants: &mut Constants, input: &[Bit], lanes: usize) -> Vec<Value> {
        assert_eq!(input.len(), 1600);
        assert!((1..=25).contains(&lanes));
        let planes = lanes.div_ceil(5);
        // Every row first (consecutive, `Sponge::absorb`); their spare roles are offered to the input's constants.
        let theta: Vec<u32> = (0..32).map(|_| b.row(self.theta)).collect();
        let slices: Vec<Vec<u32>> = (0..23).map(|_| (0..32).map(|_| b.row(self.slice)).collect()).collect();
        // The last round's plane-rows `(y', z')`, ten a `chi` row: plane-row `64 y' + z'` at row `/ 10`, `k = % 10`.
        let chi_rows: Vec<u32> = (0..(64 * planes).div_ceil(CHI_PLANES))
            .map(|_| b.row(self.chi))
            .collect();
        let plane_row = |yp: usize, z: usize| (chi_rows[(64 * yp + z) / CHI_PLANES], (64 * yp + z) % CHI_PLANES);
        // Spare roles: ι's zero sources and the rest, offered (the last offered is taken first).
        for (j, rows) in slices.iter().enumerate() {
            for (r, &row) in rows.iter().enumerate() {
                for s in 0..2 {
                    // Role `55 + s`'s push is the cell's zero (a self-loop) unless ι puts a one there.
                    if RC[j] >> (2 * r + s) & 1 == 1 {
                        constants.offer(row, IOTA + s);
                    }
                }
                for role in IOTA + 2..64 {
                    constants.offer(row, role);
                }
            }
        }
        for (i, &row) in chi_rows.iter().enumerate() {
            for k in 0..CHI_PLANES {
                // A plane-row slot past the last is dead (its cells and pushes unused); a one at ι frees the role.
                let n = CHI_PLANES * i + k;
                if n < 64 * planes && n / 64 == 0 && RC[23] >> (n % 64) & 1 == 1 {
                    constants.offer(row, 5 * CHI_PLANES + k);
                }
            }
            for role in 6 * CHI_PLANES..64 {
                constants.offer(row, role);
            }
        }
        for &row in theta.iter().rev() {
            for role in IOTA..64 {
                constants.offer(row, role);
            }
        }
        let a: Vec<Value> = input
            .iter()
            .map(|&x| match x {
                Bit::V(v) => v,
                Bit::Zero => constants.fresh(b, K(0)),
                Bit::One => constants.fresh(b, K(1)),
            })
            .collect();
        // Round 0's θ: the input in, the sums along the rows' cycle, then the outputs.
        for z in 0..64 {
            for l in 0..25 {
                b.place(theta[z / 2], 25 * (z % 2) + l, a[64 * l + z]);
            }
        }
        let mut rows = theta;
        for j in 0..24 {
            // ι of round j − 1 (a `slice` row's cells 55, 56, which its sums read): a one, or the role's own zero.
            if j > 0 {
                for z in 0..64 {
                    let (row, role) = (rows[z / 2], IOTA + z % 2);
                    let iota = if RC[j - 1] >> z & 1 == 1 {
                        constants.fresh(b, K(1))
                    } else {
                        b.produce(row, role)
                    };
                    b.place(row, role, iota);
                }
            }
            // `rows`' sums (slice 1's, read off the `B` cells and ι alone), to the next row's cells `50 + x`.
            let sums: Vec<[Value; 5]> = (0..32)
                .map(|r| std::array::from_fn(|x| b.produce(rows[r], SUMS + x)))
                .collect();
            for r in 0..32 {
                for x in 0..5 {
                    b.place(rows[(r + 1) % 32], SUMS + x, sums[r][x]);
                }
            }
            // The outputs before ρπ: lane `l = x + 5y` to lane `PI[l]`, slice `z + RHO[l]`.
            for z in 0..64 {
                for l in 0..25 {
                    let (xp, yp, zp) = (PI[l] % 5, PI[l] / 5, (z + RHO[l] as usize) % 64);
                    if j < 23 {
                        let v = b.produce(rows[z / 2], 25 * (z % 2) + l);
                        b.place(slices[j][zp / 2], cell(zp % 2, xp, yp), v);
                    } else if yp < planes {
                        let v = b.produce(rows[z / 2], 25 * (z % 2) + l);
                        let (row, k) = plane_row(yp, zp);
                        b.place(row, 5 * k + xp, v);
                    }
                }
            }
            if j < 23 {
                rows = slices[j].clone();
            }
        }
        // Round 23's χ and ι.
        let mut out = vec![UNMADE; 1600];
        for yp in 0..planes {
            for z in 0..64 {
                let (row, k) = plane_row(yp, z);
                let role = 5 * CHI_PLANES + k;
                let iota = if yp == 0 && RC[23] >> z & 1 == 1 {
                    constants.fresh(b, K(1))
                } else {
                    // The slot's own zero: a self-loop of its spare role.
                    b.produce(row, role)
                };
                b.place(row, role, iota);
                for x in 0..5 {
                    out[64 * (x + 5 * yp) + z] = b.produce(row, 5 * k + x);
                }
            }
        }
        out
    }
}
