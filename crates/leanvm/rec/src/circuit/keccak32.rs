// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in leanVM's
// `keccak256` (`primitives::hash`), with D8t's wiring (lane `x + 5y`, bit `z` at index `64·lane + z`, lane `i` rotated
// by `RHO[i]` to `PI[i]`). MIT OR Apache-2.0; see AGENTS.md.
//! S32's Keccak-f\[1600\] (`docs/recursion.md`): rows of 32 positions, **one row a slice** `(·, ·, z)` of χ's
//! output, where χ (round `j`, plane-rows `(·, y, z)`) and θ (round `j + 1`, columns `(x, ·, z)`) meet: the row
//! pulls χ's 25 inputs and the previous slice's column sums, and pushes θ's 25 outputs (before ρπ, which is wiring)
//! and its own column sums.
//!
//! | region | rows a permutation | cells (pulls) | roles (pushes) |
//! |---|---:|---|---|
//! | `theta` | 64 (round 0's θ) | `x + 5y`: the input `A[x, y, z]`; `25 + x`: `C[x][z−1]` | `x + 5y`: `A[x, y] + Σ_y' A[x−1, y'] + C[x+1][z−1]`, to round 0's row of `ρπ(x, y, z)`; `25 + x`: `C[x][z] = Σ_y A[x, y]`, to slice `z + 1`; 30, 31: spare |
//! | `slice` | `23 · 64` (rounds 0 … 22) | `x + 5y`: `B_j[x, y, z]` (after ρπ); `25 + x`: `C_(j+1)[x][z−1]`; 30: `RC_j[z]` at lane 0 | `x + 5y`: `χ[x, y] + Σ_y' χ[x−1, y'] + C_(j+1)[x+1][z−1]` (θ of round `j + 1` on χ's output), to round `j + 1`'s row of `ρπ(x, y, z)`; `25 + x`: `C_(j+1)[x][z] = Σ_y χ[x, y]`, to slice `z + 1`; 30, 31: spare |
//! | `chi` | `⌈64 · planes / 5⌉` (round 23) | five plane-rows `k`: `5k + x`: `B_23`; `25 + k`: plane-row `k`'s ι bit | `5k + x`: `χ_x` (+ ι), the output; `25 .. 32`: spare |
//!
//! with `χ[x, y] = c_(x,y) + c_(x+2,y) + c_(x+1,y) c_(x+2,y)` (+ `c_30` at `(0, 0)`, ι). The table's cells are placed
//! in the row by [`at`] (the block fold's layout: every product in one half of the row). Every value has fan-out one:
//! `C_(j+1)[·][z]` is pushed once (to slice `z + 1`, which reads it for `D[x+1]`, and its own copy of it for `D[x−1]`
//! is the row's own sum). The slices' chain is a cycle of rows, not of values: a row's sums read its `B` cells only, so
//! they are produced before any row's outputs (the witness in value order).
//!
//! **Positions**: `(1 + 23) · 64 · 32 = 49,152` a permutation and the last round's `chi` rows (a digest's, plane 0
//! only: 13 rows, 416; every plane: 2,048), against D8t's 122,880 (−60%).

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value};
use super::spec::Formula;

/// S32's Keccak-f.
pub struct S32 {
    theta: u16,
    slice: u16,
    chi: u16,
}

/// Where the table's cell (or role) `i` is in the row: the block fold's layout (`pi2::verifier::Fold::Block`,
/// `docs/recursion.md`), which puts every product (χ's, inside a plane-row) in one half of the row: plane-rows 0, 1, 2
/// at `0 .. 15`, cell 30 (ι, or a spare) at 15, plane-rows 3, 4 at `16 .. 26`, cells `25 .. 30` (the sums, or the last
/// round's ι bits) at `26 .. 31`, 31 itself.
fn at(i: usize) -> usize {
    match i {
        0..=14 | 31 => i,
        15..=29 => i + 1,
        30 => 15,
        _ => unreachable!("a row of 32"),
    }
}

/// The table's roles (in its order) at their places in the row.
fn placed(roles: Vec<Formula>) -> Vec<Formula> {
    let mut out: Vec<Option<Formula>> = (0..roles.len()).map(|_| None).collect();
    for (i, role) in roles.into_iter().enumerate() {
        out[at(i)] = Some(role);
    }
    out.into_iter().map(|r| r.expect("a permutation")).collect()
}

/// The cell of `(x, y)` (lane `x + 5y`).
fn cell(x: usize, y: usize) -> usize {
    at(x % 5 + 5 * y)
}

/// `χ[x, y]` on a slice row's cells (`+ c_30` at `(0, 0)`, ι).
fn chi(x: usize, y: usize) -> PolyBuilder {
    let x = x % 5;
    let p = PolyBuilder::new()
        .linear(cell(x, y), 1)
        .linear(cell(x + 2, y), 1)
        .quadratic(cell(x + 1, y), cell(x + 2, y), 1);
    if (x, y) == (0, 0) { p.linear(at(30), 1) } else { p }
}

/// `Σ_y χ[x, y]`, or `Σ_y c_(x,y)` for the linear θ row.
fn column(x: usize, linear: bool) -> PolyBuilder {
    let mut p = PolyBuilder::new();
    for y in 0..5 {
        if linear {
            p.add_linear(cell(x, y), 1);
        } else {
            p.add(&chi(x, y));
        }
    }
    p
}

impl S32 {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 32, "S32's rows are 32 positions");
        let rows = |linear: bool| -> Vec<Formula> {
            let mut roles = Vec::with_capacity(32);
            for y in 0..5 {
                for x in 0..5 {
                    let mut p = if linear {
                        PolyBuilder::new().linear(cell(x, y), 1)
                    } else {
                        chi(x, y)
                    };
                    p.add(&column(x + 4, linear));
                    p.add_linear(at(25 + (x + 1) % 5), 1);
                    roles.push(Formula::Expr(p.build()));
                }
            }
            for x in 0..5 {
                roles.push(Formula::Expr(column(x, linear).build()));
            }
            roles.extend([spare(), spare()]);
            placed(roles)
        };
        let mut chi_roles: Vec<Formula> = Vec::with_capacity(32);
        for k in 0..5 {
            for x in 0..5 {
                let (x1, x2) = (at(5 * k + (x + 1) % 5), at(5 * k + (x + 2) % 5));
                let mut p = PolyBuilder::new()
                    .linear(at(5 * k + x), 1)
                    .linear(x2, 1)
                    .quadratic(x1, x2, 1);
                if x == 0 {
                    p.add_linear(at(25 + k), 1);
                }
                chi_roles.push(Formula::Expr(p.build()));
            }
        }
        chi_roles.extend((25..32).map(|_| spare()));
        let chi_roles = placed(chi_roles);
        Self {
            theta: b.region("keccak32/theta", rows(true)),
            slice: b.region("keccak32/slice", rows(false)),
            chi: b.region("keccak32/chi", chi_roles),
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
        let theta: Vec<u32> = (0..64).map(|_| b.row(self.theta)).collect();
        let slices: Vec<Vec<u32>> = (0..23).map(|_| (0..64).map(|_| b.row(self.slice)).collect()).collect();
        // The last round's plane-rows `(y', z')`, five a `chi` row: plane-row `64 y' + z'` at row `/ 5`, `k = % 5`.
        let chi_rows: Vec<u32> = (0..(64 * planes).div_ceil(5)).map(|_| b.row(self.chi)).collect();
        let plane_row = |yp: usize, z: usize| (chi_rows[(64 * yp + z) / 5], (64 * yp + z) % 5);
        // Spare roles: ι's zero sources and the rest, offered (the last offered is taken first).
        for (j, rows) in slices.iter().enumerate() {
            for (z, &row) in rows.iter().enumerate() {
                // Role 30's push is the cell's zero (a self-loop) unless ι puts a one there.
                if RC[j] >> z & 1 == 1 {
                    constants.offer(row, at(30));
                }
                constants.offer(row, at(31));
            }
        }
        for (i, &row) in chi_rows.iter().enumerate() {
            for k in 0..5 {
                // A plane-row slot past the last is dead (its cells and pushes unused); a one at ι frees the role.
                let n = 5 * i + k;
                if n < 64 * planes && n / 64 == 0 && RC[23] >> (n % 64) & 1 == 1 {
                    constants.offer(row, at(25 + k));
                }
            }
            constants.offer(row, at(30));
            constants.offer(row, at(31));
        }
        for &row in theta.iter().rev() {
            constants.offer(row, at(30));
            constants.offer(row, at(31));
        }
        let a: Vec<Value> = input
            .iter()
            .map(|&x| match x {
                Bit::V(v) => v,
                Bit::Zero => constants.fresh(b, K(0)),
                Bit::One => constants.fresh(b, K(1)),
            })
            .collect();
        // Round 0's θ: the input in, the sums along the slices' cycle, then the outputs.
        for z in 0..64 {
            for l in 0..25 {
                b.place(theta[z], at(l), a[64 * l + z]);
            }
        }
        let mut rows = theta;
        for j in 0..24 {
            // ι of round j − 1 (a `slice` row's cell 30, which its sums read): a one, or role 30's own zero.
            if j > 0 {
                for z in 0..64 {
                    let iota = if RC[j - 1] >> z & 1 == 1 {
                        constants.fresh(b, K(1))
                    } else {
                        b.produce(rows[z], at(30))
                    };
                    b.place(rows[z], at(30), iota);
                }
            }
            // `rows`' sums (they read the `B` cells and ι alone), to the next slice's cells `25 + x`.
            let sums: Vec<[Value; 5]> = (0..64)
                .map(|z| std::array::from_fn(|x| b.produce(rows[z], at(25 + x))))
                .collect();
            for z in 0..64 {
                for x in 0..5 {
                    b.place(rows[(z + 1) % 64], at(25 + x), sums[z][x]);
                }
            }
            // The outputs before ρπ: lane `l = x + 5y` to lane `PI[l]`, slice `z + RHO[l]`.
            for z in 0..64 {
                for l in 0..25 {
                    let (xp, yp, zp) = (PI[l] % 5, PI[l] / 5, (z + RHO[l] as usize) % 64);
                    if j < 23 {
                        let v = b.produce(rows[z], at(l));
                        b.place(slices[j][zp], cell(xp, yp), v);
                    } else if yp < planes {
                        let v = b.produce(rows[z], at(l));
                        let (row, k) = plane_row(yp, zp);
                        b.place(row, at(5 * k + xp), v);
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
                let iota = if yp == 0 && RC[23] >> z & 1 == 1 {
                    constants.fresh(b, K(1))
                } else {
                    // The slot's own zero: a self-loop of its spare role.
                    b.produce(row, at(25 + k))
                };
                b.place(row, at(25 + k), iota);
                for x in 0..5 {
                    out[64 * (x + 5 * yp) + z] = b.produce(row, at(5 * k + x));
                }
            }
        }
        out
    }
}
