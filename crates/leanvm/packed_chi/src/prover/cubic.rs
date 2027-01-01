// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The row rounds of the joint sumcheck on the χ terms, `Σ_row Σ_x L_x B(x) + H'_x B(x + 1) B(x + 2)`, cubic in each
//! row variable, the pack bits first.
//!
//! On pack `p` and row `q`, `L_x = u^p L_x(q)` and `H'_x = M(u^p H_x(q))`, `M(a) = Σ_k f_k m_k φ^k(a)` a `GF(2)`-linear
//! map of `E`. So after the rounds of the low pack bits, `L` is a fold of the powers of `u` times `L_x(q)`, and `H'` is
//! the same form with a map of other coefficients. The first round's message is [`crate::prover::fold::BitSums`]'s.
//! The next rounds read the committed words and project them on the point, and the later ones fold a table of the rows.

use crate::prover::load;
use crate::prover::weights::Weights;
use crate::{PACK_ROWS, Table, USED_ROWS, dual};
use gf2_linear::Linear;
use leanvm_statement::field::{E, ONE, ZERO};
use leanvm_statement::multilinear::eq_kernel;
use leanvm_statement::scalar::powers;
use primitives::field::{F64, F64x8, F192, F192x8, Prod8};
use std::array::from_fn;
use std::iter::successors;

/// Maximum number of rounds that read the committed words. Four such rounds leave `2^(row_vars - 4)` rows.
const STREAMED: usize = 4;

/// A table row holds `B(x)`, `H'_x` and `L_x`.
#[derive(Clone, Copy)]
struct Row {
    b: [E; 5],
    h: [E; 5],
    l: [E; 5],
}

pub struct Cubic<'a> {
    table: Table,
    words: &'a [F64],
    weights: &'a Weights,
    /// The coefficients of `M`, times `Π_i (1 + r_i (1 + φ^k(u)^(2^i)))` for the rounds so far.
    map: Vec<F192>,
    /// `u^(2^j)` after `j` rounds.
    u: E,
    /// The powers of `u`, folded by the rounds so far.
    linear: Vec<E>,
    point: Vec<E>,
    /// Each used row `q` has a tile for the remaining packs. Its first `live` rows hold the fold.
    tiles: Vec<[Row; 8]>,
    live: usize,
    /// One row remains for each pack row `q` of each page after the pack folds.
    rows: Vec<Row>,
    /// The next round's message, made with the fold.
    next: Option<[E; 3]>,
    /// The rows of the last group, the table's last four row variables at 1, and their next message. After the other
    /// rounds they are one row, which takes the place of that group's row of `rows`.
    nested: Vec<Row>,
    nested_next: [E; 3],
}

impl<'a> Cubic<'a> {
    /// The rounds of `table`, its pack `p` weighed by `u^(first + p)`.
    pub fn new(table: Table, words: &'a [F64], weights: &'a Weights, u: E, factors: &[E]) -> Self {
        let offset = u.pow(table.first as u64);
        let nested = nested_rows(table, words, weights, u, factors);
        Self {
            table,
            words,
            weights,
            map: factors
                .iter()
                .zip(dual().decode)
                .zip(successors(Some(offset), |c| Some(c.square())))
                .map(|((&f, m), c)| F192::from(f * m * c))
                .collect(),
            u,
            linear: powers(u, table.count()).into_iter().map(|x| offset * x).collect(),
            point: Vec::new(),
            tiles: Vec::new(),
            live: 0,
            rows: Vec::new(),
            next: None,
            nested_next: pairs(&nested),
            nested,
        }
    }

    /// The nested group's part of the first round's message, which [`crate::prover::fold::BitSums`] leaves out.
    pub fn nested_message(&self) -> [E; 3] {
        self.nested_next
    }

    fn streamed(&self) -> usize {
        STREAMED.min(self.table.page_log - 3)
    }

    /// The round's `c_0, c_2, c_3`.
    pub fn message(&mut self) -> [E; 3] {
        add(self.table_message(), self.nested_next)
    }

    fn table_message(&mut self) -> [E; 3] {
        if let Some(message) = self.next.take() {
            return message;
        }
        if self.point.len() < self.streamed() {
            return self.read_message();
        }
        self.tiles = self.read_tiles();
        self.live = self.table.count() >> self.point.len();
        let rows = self.tiles.as_flattened();
        parallel::map_reduce(
            USED_ROWS,
            || [ZERO; 3],
            |q| pairs(&rows[q * self.live..][..self.live]),
            add,
        )
    }

    /// Binding the variable to `r` folds the tiles or table and computes the next message from the resulting rows.
    pub fn bind(&mut self, r: E) {
        self.point.push(r);
        if self.nested.len() > 1 {
            self.nested_next = fold_rows(&mut self.nested, r);
            self.nested.truncate(self.nested.len() / 2);
        }
        self.bind_table(r);
        if self.nested.len() == 1 && self.point.len() == self.table.row_vars() - 4 {
            let last = self.rows.last_mut().expect("the rows of the groups");
            assert!(
                last.b.iter().chain(&last.h).chain(&last.l).all(|&w| w == ZERO),
                "an empty last group"
            );
            *last = self.nested.pop().expect("one nested row");
            self.next = Some(pairs(&self.rows));
        }
    }

    fn bind_table(&mut self, r: E) {
        if !self.rows.is_empty() {
            self.next = Some(fold_rows(&mut self.rows, r));
            self.rows.truncate(self.rows.len() / 2);
        } else if !self.tiles.is_empty() {
            let (stride, live) = (self.table.count() >> self.streamed(), self.live);
            let rows = self.tiles.as_flattened_mut();
            let fold = |_: &mut (), sum: &mut [E; 3], _, [tile]: [&mut [Row]; 1]| {
                *sum = add(*sum, fold_rows(&mut tile[..live], r))
            };
            self.next = Some(parallel::map_reduce_chunks_mut(
                [rows],
                [stride],
                || (),
                || [ZERO; 3],
                fold,
                add,
            ));
            self.live /= 2;
            let pages = self.table.count() >> self.table.page_log;
            if self.live == pages {
                let zero = Row {
                    b: [ZERO; 5],
                    h: [ZERO; 5],
                    l: [ZERO; 5],
                };
                let tiles = self.tiles.as_flattened();
                self.rows = (0..pages * PACK_ROWS)
                    .map(|i| {
                        let (page, q) = (i / PACK_ROWS, i % PACK_ROWS);
                        if q < USED_ROWS { tiles[q * stride + page] } else { zero }
                    })
                    .collect();
                self.tiles = Vec::new();
                self.next = Some(pairs(&self.rows));
            }
        } else {
            let mut conjugate = self.u;
            for c in &mut self.map {
                *c *= F192::from(ONE + r * (conjugate + ONE));
                conjugate = conjugate.square();
            }
            self.u = self.u.square();
            self.linear = fold(&self.linear, r);
        }
    }

    /// `B(x)` at the point, after every round.
    pub fn values(&self) -> [E; 5] {
        assert_eq!(self.rows.len(), 1, "every round bound");
        self.rows[0].b
    }

    /// A pack round that reads the words uses the left packs' powers of `u`, the fold of `L`, the map `M` and the
    /// point's projection weights.
    fn state(&self) -> (Vec<F192>, Vec<F192>, Linear<1>, Vec<F192>) {
        let left = self.table.count() >> self.point.len();
        let wide = |v: Vec<E>| v.into_iter().map(F192::from).collect::<Vec<_>>();
        (
            wide(powers(self.u, left)),
            wide(self.linear.clone()),
            Linear::new([&self.map[..]]),
            wide(eq_kernel(&self.point)),
        )
    }

    /// The message from the committed words, row by row of a pack, the packs eight pairs at a time.
    fn read_message(&self) -> [E; 3] {
        let (up, linear, map, eq) = self.state();
        let left = up.len();
        let (cubic, square) = parallel::fold_reduce(
            USED_ROWS,
            || ([Prod8::ZERO; 3], [ZERO; 2]),
            |(cubic, square), q| {
                let mut sums = Sums::default();
                for at in (0..left).step_by(16) {
                    let h = from_fn(|x| {
                        F192x8::even_odd(
                            map_at(&map, &up[at..], self.weights.product[q][x]),
                            map_at(&map, &up[at + 8..], self.weights.product[q][x]),
                        )
                    });
                    let l = F192x8::even_odd(load(&linear[at..]), load(&linear[at + 8..]));
                    let pairs: [_; 5] =
                        from_fn(|x| F192x8::even_odd(self.project(x, q, &eq, at), self.project(x, q, &eq, at + 8)));
                    sums.add(pairs.map(|p| p.0), pairs.map(|p| p.1), &h, l);
                }
                for i in 0..3 {
                    cubic[i] ^= sums.cubic[i];
                }
                for (x, &weight) in self.weights.linear[q].iter().enumerate() {
                    for i in 0..2 {
                        square[i] += weight * E::from(sums.linear[x][i].reduce());
                    }
                }
            },
            |(mut a, b), (c, d)| {
                for i in 0..3 {
                    a[i] ^= c[i];
                }
                (a, [b[0] + d[0], b[1] + d[1]])
            },
        );
        let [c0, c2, c3] = cubic.map(|c| E::from(c.reduce()));
        [c0 + square[0], c2 + square[1], c3]
    }

    /// Each used pack row `q` gives a tile of partial folds from the committed words, eight rows at a time.
    fn read_tiles(&self) -> Vec<[Row; 8]> {
        let (up, linear, map, eq) = self.state();
        let eights = up.len() / 8;
        parallel::map_collect(USED_ROWS * eights, |task| {
            let (q, at) = (task / eights, 8 * (task % eights));
            let b: [[F192; 8]; 5] = from_fn(|x| self.project(x, q, &eq, at).to_array());
            let h: [[F192; 8]; 5] = from_fn(|x| map_at(&map, &up[at..], self.weights.product[q][x]).to_array());
            from_fn(|i| Row {
                b: from_fn(|x| E::from(b[x][i])),
                h: from_fn(|x| E::from(h[x][i])),
                l: from_fn(|x| E::from(linear[at + i]) * self.weights.linear[q][x]),
            })
        })
    }

    /// The projection of column `x` on row `q` at the eight left packs from `at`, which one page holds.
    fn project(&self, x: usize, q: usize, eq: &[F192], at: usize) -> F192x8 {
        let table = self.table;
        let page_left = table.page_log - eq.len().trailing_zeros() as usize;
        let page = at >> page_left;
        let start = table.column(x) + table.word(page << table.page_log, q);
        project(
            &self.words[start..][..1 << table.page_log],
            eq,
            at - (page << page_left),
        )
    }
}

/// The rows of the last group of a table of one page, `2^(log + 9)` words of each column. Row `p + 2^log q` holds the
/// table's pack `p` on pack row `7680 + q`, which is row `q + 512 g` of nested pack `e` for `p = e + g 2^log / 16`.
fn nested_rows(table: Table, words: &[F64], weights: &Weights, u: E, factors: &[E]) -> Vec<Row> {
    let nested = table.nested_packs();
    if nested == 0 {
        return Vec::new();
    }
    let offset = u.pow(table.nested.expect("nested packs") as u64);
    let up: Vec<E> = powers(u, nested).into_iter().map(|x| offset * x).collect();
    let coefficients: Vec<E> = factors.iter().zip(dual().decode).map(|(&f, m)| f * m).collect();
    let map = |a: E| {
        coefficients
            .iter()
            .fold((ZERO, a), |(sum, a), &c| (sum + c * a, a.square()))
            .0
    };
    parallel::map_collect(1 << (table.log + 9), |i| {
        let (p, q) = (i % table.count(), i >> table.log);
        let (e, g) = (p % nested, p / nested);
        let b = from_fn(|x| E::new(words[table.column(x) + table.word(p, USED_ROWS + q)].0, 0, 0));
        if g >= 15 {
            return Row {
                b,
                h: [ZERO; 5],
                l: [ZERO; 5],
            };
        }
        let q = q + 512 * g;
        Row {
            b,
            h: from_fn(|x| map(up[e] * weights.product[q][x])),
            l: from_fn(|x| up[e] * weights.linear[q][x]),
        }
    })
}

/// The cubic sums and, for each column, the sums of `L`'s fold times `B` (`c_0` and `c_2`), unreduced.
#[derive(Clone, Copy)]
struct Sums {
    cubic: [Prod8; 3],
    linear: [[Prod8; 2]; 5],
}

impl Default for Sums {
    fn default() -> Self {
        Self {
            cubic: [Prod8::ZERO; 3],
            linear: [[Prod8::ZERO; 2]; 5],
        }
    }
}

impl Sums {
    /// Eight pairs of rows `s, t` of the five columns, with `H'` and the fold of `L` on each.
    fn add(&mut self, s: [F192x8; 5], t: [F192x8; 5], h: &[(F192x8, F192x8); 5], (l0, l1): (F192x8, F192x8)) {
        for x in 0..5 {
            let (a, b) = ((x + 1) % 5, (x + 2) % 5);
            let p0 = s[a] * s[b];
            let p2 = (s[a] + t[a]) * (s[b] + t[b]);
            let p1 = p0 + p2 + t[a] * t[b];
            let (h0, dh) = (h[x].0, h[x].0 + h[x].1);
            self.cubic[0] ^= h0.mul_unreduced(p0);
            self.cubic[1] ^= h0.mul_unreduced(p2) ^ dh.mul_unreduced(p1);
            self.cubic[2] ^= dh.mul_unreduced(p2);
            self.linear[x][0] ^= l0.mul_unreduced(s[x]);
            self.linear[x][1] ^= (l0 + l1).mul_unreduced(s[x] + t[x]);
        }
    }
}

/// `M(u^p H)` for eight packs `p`, from their powers `up`.
fn map_at(map: &Linear<1>, up: &[F192], h: E) -> F192x8 {
    let [image] = map.at8(&(load(up) * F192x8::splat(F192::from(h))).to_array());
    F192x8::from_array(&image)
}

/// Each of the eight projected values `p` equals `Σ_low eq[low] words[low + 2^j p]`.
fn project(words: &[F64], eq: &[F192], first: usize) -> F192x8 {
    let n = eq.len();
    let mut sum = Prod8::ZERO;
    for (low, &e) in eq.iter().enumerate() {
        let lanes = F64x8::from_array(&from_fn(|i| words[low + n * (first + i)]));
        sum ^= F192x8::splat(e).mul_base_unreduced(lanes);
    }
    sum.reduce_lanes()
}

/// `c_0, c_2, c_3` of `Σ_x L_x B(x) + H'_x B(x + 1) B(x + 2)` on the pairs of rows.
fn pairs(rows: &[Row]) -> [E; 3] {
    let chunks = rows.len().div_ceil(2 * CHUNK);
    let chunk = |i: usize| {
        let pairs = rows[2 * CHUNK * i..rows.len().min(2 * CHUNK * (i + 1))]
            .as_chunks::<2>()
            .0
            .iter();
        pairs.fold([ZERO; 3], |mut c, pair| {
            terms(&pair[0], &pair[1], &mut c);
            c
        })
    };
    if chunks == 1 {
        chunk(0)
    } else {
        parallel::map_reduce(chunks, || [ZERO; 3], chunk, add)
    }
}

/// Folds rows in place into the first half at `r` and returns the message for the resulting pairs.
fn fold_rows(rows: &mut [Row], r: E) -> [E; 3] {
    let mut message = [ZERO; 3];
    for i in 0..rows.len() / 2 {
        rows[i] = mix(&rows[2 * i], &rows[2 * i + 1], r);
        if i % 2 == 1 {
            terms(&rows[i - 1], &rows[i], &mut message);
        }
    }
    message
}

fn add(a: [E; 3], b: [E; 3]) -> [E; 3] {
    from_fn(|i| a[i] + b[i])
}

/// Number of row pairs per task.
const CHUNK: usize = 1 << 10;

fn terms(s: &Row, t: &Row, c: &mut [E; 3]) {
    let delta: [E; 5] = from_fn(|x| s.b[x] + t.b[x]);
    for x in 0..5 {
        let (a, b) = ((x + 1) % 5, (x + 2) % 5);
        let p0 = s.b[a] * s.b[b];
        let p2 = delta[a] * delta[b];
        let p1 = p0 + p2 + t.b[a] * t.b[b];
        let dh = s.h[x] + t.h[x];
        c[0] += s.h[x] * p0 + s.l[x] * s.b[x];
        c[1] += s.h[x] * p2 + dh * p1 + (s.l[x] + t.l[x]) * delta[x];
        c[2] += dh * p2;
    }
}

fn mix(s: &Row, t: &Row, r: E) -> Row {
    let line = |a: &[E; 5], b: &[E; 5]| from_fn(|x| a[x] + r * (a[x] + b[x]));
    Row {
        b: line(&s.b, &t.b),
        h: line(&s.h, &t.h),
        l: line(&s.l, &t.l),
    }
}

/// The multilinear fold of the low variable by `r`.
pub fn fold(values: &[E], r: E) -> Vec<E> {
    values
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&[a, b]| a + r * (a + b))
        .collect()
}
