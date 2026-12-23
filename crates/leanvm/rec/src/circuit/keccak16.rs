// Part of this repository. The round constants, rotations and lane permutation are Keccak's (FIPS 202), as in leanVM's
// `keccak256` (`primitives::hash`), with D8t's wiring (lane `x + 5y`, bit `z` at index `64·lane + z`, lane `i` rotated
// by `RHO[i]` to `PI[i]`). MIT OR Apache-2.0; see AGENTS.md.
//! S16's Keccak-f\[1600\] (`docs/night/s16.md`): rows of 16 positions, **four rows a slice** `(·, ·, z)` of χ's
//! output, where χ (round `j`) and θ (round `j + 1`) meet as in S32 (`keccak32`), the slice's 25 bits split by planes
//! because a row of 16 cannot hold them:
//!
//! | region | row | cells (pulls) | roles (pushes) |
//! |---|---|---|---|
//! | `keccak16/a` | `a1` (planes 0, 1), `a2` (planes 2, 3) | `5k + x`: `B_j[x, y_k, z]`; `10 + x`: `D[x]`; 15: ι's bit (`a1`), zero (`a2`) | `5k + x`: `χ_k[x] + D[x]` (θ's output), to round `j + 1`'s cell of `ρπ(x, y_k, z)`; `10 + x`: `P[x] = Σ_k χ_k[x]`, to the `b` row; 15: spare |
//! | `keccak16/b` | `b` (plane 4) | `x`: `B_j[x, 4, z]`; `5 + x`: `a1`'s `P`; `10 + x`: `a2`'s `P` | `x` and `5 + x`: `C[x] = χ_4[x] + P_01[x] + P_23[x]`, to this slice's and the next slice's `c` rows; `10 + x`: `χ_4[x]`, to the `c` row; 15: spare |
//! | `keccak16/c` | `c` | `x`: `χ_4[x]`; `5 + x`: `C[x][z]`; `10 + x`: `C[x][z−1]` | `x`: `χ_4[x] + D[x]` (θ's output of plane 4); `5 + x`: `D[x + 1]`, to `a1`; `10 + x`: `D[x − 1]`, to `a2` (`D[x] = C[x−1][z] + C[x+1][z−1]`); 15: spare |
//!
//! `keccak16/theta_a`, `keccak16/theta_b` are their linear versions for round 0's θ on the input (`χ` the identity, no
//! ι), with the `c` row unchanged; `keccak16/chi` holds round 23's χ, two plane-rows a row (`5k + x`, ι's bit at
//! `10 + k`). `χ_k[x] = c_(5k+x) + c_(5k+x+2) + c_(5k+x+1) c_(5k+x+2)` (`+ c_15` at `k = x = 0`, ι).
//!
//! Every value has fan-out one: the slice's column sums `C[·][z]` are pushed twice (roles `x` and `5 + x` of `b`), one
//! copy for this slice's `D`, one for the next slice's; `D[x]` is pushed twice (`c`'s roles `5 + (x − 1)` and
//! `10 + (x + 1)`, each reading its own cell), one copy for each row of two planes, and plane 4's own `D[x]` is `c`'s
//! role `x`. No value is read before it is made: the partial sums read the `B` cells and ι alone, the sums the partial
//! sums, `D` the sums (the slices' chain of `C` is a cycle of rows, not of values), the outputs `D`. Every role but the
//! partial sums and plane 4's χ reads its own cell, so an empty (padding) row is no cycle of slots.
//!
//! **Positions**: `(1 + 23) · 64 · 4 · 16 = 98,304` a permutation, and the last round's `chi` rows (a digest's, plane
//! 0 only: 32 rows, 512; every plane: 160 rows, 2,560), against D8t's 122,880 and S32's 49,152. A row of 16 holds at
//! most two planes and the five `D` its θ outputs need, so a slice takes at least three rows and the column sums
//! another (`docs/night/s16.md` §1): π2 at 8 signatures (117 permutations) needs `2^24` positions in rows of 16, as in
//! D8t's rows of 8, for 16 values at `t` instead of 8.

use leanvm_statement::field::K;

use primitives::hash::{PI, RC, RHO};

use super::keccak::{Bit, Constants, UNMADE, spare};
use super::layout::{Builder, PolyBuilder, Value};
use super::spec::Formula;

/// S16's Keccak-f.
pub struct S16 {
    theta_a: u16,
    theta_b: u16,
    a: u16,
    b: u16,
    c: u16,
    chi: u16,
}

/// `χ` of a plane-row on the cells `base .. base + 5` (`+ c_iota` at `x = 0`, ι, if given).
fn chi(base: usize, x: usize, iota: Option<usize>) -> PolyBuilder {
    let (c0, c1, c2) = (base + x % 5, base + (x + 1) % 5, base + (x + 2) % 5);
    let p = PolyBuilder::new().linear(c0, 1).linear(c2, 1).quadratic(c1, c2, 1);
    match iota {
        Some(cell) if x.is_multiple_of(5) => p.linear(cell, 1),
        _ => p,
    }
}

/// A plane-row's bit `x` on the cells `base .. base + 5`: `χ`, or the identity in round 0's linear rows.
fn bit(base: usize, x: usize, linear: bool, iota: Option<usize>) -> PolyBuilder {
    if linear {
        PolyBuilder::new().linear(base + x % 5, 1)
    } else {
        chi(base, x, iota)
    }
}

impl S16 {
    pub fn new(b: &mut Builder) -> Self {
        assert_eq!(b.width(), 16, "S16's rows are 16 positions");
        // Two planes (`5k + x`), the five `D` (`10 + x`), ι's bit at 15 (read by plane-row 0's χ_0 only).
        let a_roles = |linear: bool| -> Vec<Formula> {
            let iota = (!linear).then_some(15);
            let mut roles = Vec::with_capacity(16);
            for k in 0..2 {
                for x in 0..5 {
                    let mut p = bit(5 * k, x, linear, if k == 0 { iota } else { None });
                    p.add_linear(10 + x, 1);
                    roles.push(Formula::Expr(p.build()));
                }
            }
            for x in 0..5 {
                let mut p = PolyBuilder::new();
                for k in 0..2 {
                    p.add(&bit(5 * k, x, linear, if k == 0 { iota } else { None }));
                }
                roles.push(Formula::Expr(p.build()));
            }
            roles.push(spare());
            roles
        };
        // Plane 4 (`x`), the two partial sums (`5 + x`, `10 + x`).
        let b_roles = |linear: bool| -> Vec<Formula> {
            let column = |x: usize| {
                let mut p = bit(0, x, linear, None);
                p.add_linear(5 + x, 1);
                p.add_linear(10 + x, 1);
                Formula::Expr(p.build())
            };
            let mut roles: Vec<Formula> = (0..5).map(column).collect();
            roles.extend((0..5).map(column));
            roles.extend((0..5).map(|x| Formula::Expr(bit(0, x, linear, None).build())));
            roles.push(spare());
            roles
        };
        // Plane 4's bits (`x`), this slice's sums (`5 + x`), the previous slice's (`10 + x`).
        let d = |x: usize| {
            PolyBuilder::new()
                .linear(5 + (x + 4) % 5, 1)
                .linear(10 + (x + 1) % 5, 1)
        };
        let mut c_roles: Vec<Formula> = (0..5)
            .map(|x| {
                let mut p = d(x);
                p.add_linear(x, 1);
                Formula::Expr(p.build())
            })
            .collect();
        // The two copies of `D`: role `5 + x` makes `D[x + 1]` and role `10 + x` makes `D[x − 1]`, so that each reads
        // its own cell (`C[x]`, `C[x][z−1]`): an empty (padding) row is then no cycle of slots.
        c_roles.extend((0..5).map(|x| Formula::Expr(d((x + 1) % 5).build())));
        c_roles.extend((0..5).map(|x| Formula::Expr(d((x + 4) % 5).build())));
        c_roles.push(spare());
        // Round 23: two plane-rows `k` (`5k + x`), each with ι's bit at `10 + k`.
        let mut chi_roles: Vec<Formula> = Vec::with_capacity(16);
        for k in 0..2 {
            for x in 0..5 {
                chi_roles.push(Formula::Expr(chi(5 * k, x, Some(10 + k)).build()));
            }
        }
        chi_roles.extend((10..16).map(|_| spare()));
        Self {
            theta_a: b.region("keccak16/theta_a", a_roles(true)),
            theta_b: b.region("keccak16/theta_b", b_roles(true)),
            a: b.region("keccak16/a", a_roles(false)),
            b: b.region("keccak16/b", b_roles(false)),
            c: b.region("keccak16/c", c_roles),
            chi: b.region("keccak16/chi", chi_roles),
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
        // A slice's rows: `a1` (planes 0, 1), `a2` (planes 2, 3), `b` (plane 4), `c`.
        let group =
            |b: &mut Builder, a: u16, bb: u16, c: u16| -> [u32; 4] { [b.row(a), b.row(a), b.row(bb), b.row(c)] };
        let theta: Vec<[u32; 4]> = (0..64).map(|_| group(b, self.theta_a, self.theta_b, self.c)).collect();
        let slices: Vec<Vec<[u32; 4]>> = (0..23)
            .map(|_| (0..64).map(|_| group(b, self.a, self.b, self.c)).collect())
            .collect();
        // The last round's plane-rows `(y', z')`, two a `chi` row: plane-row `64 y' + z'` at row `/ 2`, `k = % 2`.
        let chi_rows: Vec<u32> = (0..(64 * planes).div_ceil(2)).map(|_| b.row(self.chi)).collect();
        let plane_row = |yp: usize, z: usize| (chi_rows[(64 * yp + z) / 2], (64 * yp + z) % 2);
        // Spare roles: ι's zero sources and the rest, offered (the last offered is taken first).
        for (j, rows) in slices.iter().enumerate() {
            for (z, g) in rows.iter().enumerate() {
                // `a1`'s role 15 pushes its cell's zero (a self-loop) unless ι puts a one there; `a2`'s always does.
                if RC[j] >> z & 1 == 1 {
                    constants.offer(g[0], 15);
                }
                constants.offer(g[2], 15);
                constants.offer(g[3], 15);
            }
        }
        for (i, &row) in chi_rows.iter().enumerate() {
            for k in 0..2 {
                // A plane-row slot past the last is dead (its cells and pushes unused); a one at ι frees the role.
                let n = 2 * i + k;
                if n < 64 * planes && n / 64 == 0 && RC[23] >> (n % 64) & 1 == 1 {
                    constants.offer(row, 10 + k);
                }
            }
            for role in 12..16 {
                constants.offer(row, role);
            }
        }
        for g in theta.iter().rev() {
            for &row in g {
                constants.offer(row, 15);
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
        // The cell of lane `(x, y)` in a slice's rows.
        let cell_of = |g: &[u32; 4], x: usize, y: usize| -> (u32, usize) {
            match y {
                0 | 1 => (g[0], 5 * y + x),
                2 | 3 => (g[1], 5 * (y - 2) + x),
                _ => (g[2], x),
            }
        };
        // The role pushing θ's output of lane `(x, y)`.
        let role_of = |g: &[u32; 4], x: usize, y: usize| -> (u32, usize) {
            match y {
                0 | 1 => (g[0], 5 * y + x),
                2 | 3 => (g[1], 5 * (y - 2) + x),
                _ => (g[3], x),
            }
        };
        // Round 0's θ: the input in.
        for z in 0..64 {
            for l in 0..25 {
                let (row, c) = cell_of(&theta[z], l % 5, l / 5);
                b.place(row, c, a[64 * l + z]);
            }
        }
        let mut rows = theta;
        for j in 0..24 {
            // ι of round j − 1 (an `a1` row's cell 15, which χ_0 reads): a one, or role 15's own zero; `a2`'s zero.
            if j > 0 {
                for (z, g) in rows.iter().enumerate() {
                    let iota = if RC[j - 1] >> z & 1 == 1 {
                        constants.fresh(b, K(1))
                    } else {
                        b.produce(g[0], 15)
                    };
                    b.place(g[0], 15, iota);
                    let zero = b.produce(g[1], 15);
                    b.place(g[1], 15, zero);
                }
            }
            // The partial sums (they read the `B` cells and ι alone), to the `b` row.
            for g in &rows {
                for x in 0..5 {
                    let p01 = b.produce(g[0], 10 + x);
                    b.place(g[2], 5 + x, p01);
                    let p23 = b.produce(g[1], 10 + x);
                    b.place(g[2], 10 + x, p23);
                }
            }
            // The column sums, to this slice's `c` row and the next slice's; plane 4's χ, to the `c` row.
            for z in 0..64 {
                for x in 0..5 {
                    let here = b.produce(rows[z][2], x);
                    b.place(rows[z][3], 5 + x, here);
                    let next = b.produce(rows[z][2], 5 + x);
                    b.place(rows[(z + 1) % 64][3], 10 + x, next);
                    let chi4 = b.produce(rows[z][2], 10 + x);
                    b.place(rows[z][3], x, chi4);
                }
            }
            // `D`, to the rows of two planes.
            for g in &rows {
                for x in 0..5 {
                    let d1 = b.produce(g[3], 5 + (x + 4) % 5);
                    b.place(g[0], 10 + x, d1);
                    let d2 = b.produce(g[3], 10 + (x + 1) % 5);
                    b.place(g[1], 10 + x, d2);
                }
            }
            // The outputs before ρπ: lane `l = x + 5y` to lane `PI[l]`, slice `z + RHO[l]`.
            for z in 0..64 {
                for l in 0..25 {
                    let (xp, yp, zp) = (PI[l] % 5, PI[l] / 5, (z + RHO[l] as usize) % 64);
                    let (row, role) = role_of(&rows[z], l % 5, l / 5);
                    if j < 23 {
                        let v = b.produce(row, role);
                        let (to, c) = cell_of(&slices[j][zp], xp, yp);
                        b.place(to, c, v);
                    } else if yp < planes {
                        let v = b.produce(row, role);
                        let (to, k) = plane_row(yp, zp);
                        b.place(to, 5 * k + xp, v);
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
                    b.produce(row, 10 + k)
                };
                b.place(row, 10 + k, iota);
                for x in 0..5 {
                    out[64 * (x + 5 * yp) + z] = b.produce(row, 5 * k + x);
                }
            }
        }
        out
    }
}
