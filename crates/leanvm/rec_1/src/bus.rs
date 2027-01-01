// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The identities at `t` give pairs of affine forms of reads with `Σ_s X_s Y_s = 0`.
//!
//! A read is the multilinear extension of one column of `K` at a point, its weight on the column `eq` at the point or
//! 1 on each word. Reads share their points. The identities are `I_0` (gate, masks and lanes
//! with `Q_W`), one `I_X` a copy block, `I_T` of the shuffle and `I_glob` of the copy argument, batched by `η`.

use crate::domain::{coordinates, digits, ratio, tag};
use crate::setup::{Column, Layout};
use leanvm_statement::field::E;
use leanvm_statement::multilinear::eq_kernel;
use leanvm_statement::scalar::{Scalar, powers};
use std::collections::BTreeMap;

/// Where a read takes its column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum At {
    /// The digits `w_(<v)(t)` of the evaluation point.
    T,
    /// The coordinates `y(t)` of a column of values.
    Y,
    /// The pull coordinates `w_(<v)(α + ω_o)` of a block.
    Pulls(u64),
    /// The second half of the records evaluated at `(w_(<m)(t + β_m), 1)`.
    Upper,
    /// The first half of the records evaluated at `(w_(<m)(α + ω_(o_sh)), 0)`.
    Lower,
    /// The sum of the words.
    Sum,
}

/// The weight of a read on a column, low variable first.
#[derive(Clone, Debug)]
pub enum Point<S> {
    /// `eq` at the coordinates.
    Eq(Vec<S>),
    /// 1 on each word.
    Sum,
}

impl<S: Scalar> Point<S> {
    /// The weight's multilinear extension at `r`.
    pub fn at(&self, r: &[S]) -> S {
        match self {
            Point::Eq(p) => p
                .iter()
                .zip(r)
                .fold(S::one(), |product, (&p, &x)| product * (S::one() + p + x)),
            Point::Sum => S::one(),
        }
    }

    /// The weight's table on the variables `from .. to`, as a tensor factor.
    pub fn table(&self, from: usize, to: usize) -> Vec<S> {
        match self {
            Point::Eq(p) => eq_kernel(&p[from..to]),
            Point::Sum => vec![S::one(); 1 << (to - from)],
        }
    }
}

/// The column to read and the index of its evaluation point.
#[derive(Clone, Copy, Debug)]
pub struct Read {
    pub column: Column,
    pub point: usize,
}

/// A constant plus a combination of reads, by their index.
#[derive(Clone, Debug)]
pub struct Aff<S> {
    pub constant: S,
    pub terms: BTreeMap<usize, S>,
}

impl<S: Scalar> Aff<S> {
    pub fn constant(constant: S) -> Self {
        Self {
            constant,
            terms: BTreeMap::new(),
        }
    }

    fn add(&mut self, other: &Self, k: S) {
        self.constant += k * other.constant;
        other
            .terms
            .iter()
            .for_each(|(&read, &x)| *self.terms.entry(read).or_insert_with(S::zero) += k * x);
    }

    fn scaled(&self, k: S) -> Self {
        let mut out = Self::constant(S::zero());
        out.add(self, k);
        out
    }

    /// The form at the reads' values.
    pub fn at(&self, values: &[S]) -> S {
        self.constant + S::sum(self.terms.iter().map(|(&read, &k)| k * values[read]))
    }
}

/// The draws the identities take.
#[derive(Clone, Copy, Debug)]
pub struct Draws<S> {
    pub alpha: S,
    pub zeta: S,
    pub gamma: S,
    pub t: S,
    pub eta: S,
}

/// The points, the reads and the pairs, at most 128.
pub struct Bus<S> {
    pub points: Vec<Point<S>>,
    pub reads: Vec<Read>,
    pub pairs: Vec<(Aff<S>, Aff<S>)>,
}

/// The rounds of the bus that share the folds, on the low bits of the pair index. The last bit stays.
pub const BUS_ROUNDS: usize = packed_chi::FOLDS.len();
pub(crate) const PAIRS: usize = 1 << (BUS_ROUNDS + 1);

pub(crate) const fn mask_power(operand: usize) -> usize {
    1 + 2 * operand
}

pub(crate) const fn lane_power(lane: usize) -> usize {
    9 + lane
}

struct Builder<'a, S> {
    layout: &'a Layout,
    draws: Draws<S>,
    w: Vec<S>,
    index: BTreeMap<(Column, At), usize>,
    points: BTreeMap<(At, usize), usize>,
    list: Vec<Point<S>>,
    pulls: BTreeMap<u64, Vec<S>>,
    reads: Vec<Read>,
}

impl<S: Scalar> Builder<'_, S> {
    /// `w_0 … w_v` at `α + ω_o`.
    fn pulls(&mut self, o: u64, v: usize) -> Vec<S> {
        let alpha = self.draws.alpha;
        self.pulls
            .entry(o)
            .or_insert_with(|| digits(alpha + constant(tag(o)), v + 1))
            .clone()
    }

    fn point(&mut self, at: At, v: usize) -> usize {
        if let Some(&point) = self.points.get(&(at, v)) {
            return point;
        }
        let m = self.layout.records.vars;
        let point = match at {
            At::T => Point::Eq(self.w[..v].to_vec()),
            At::Y => Point::Eq(coordinates(self.draws.t, v)),
            At::Pulls(o) => Point::Eq(self.pulls(o, v)[..v].to_vec()),
            At::Upper => Point::Eq([digits(self.draws.t + constant(tag(1 << m)), m), vec![S::one()]].concat()),
            At::Lower => Point::Eq([self.pulls(self.layout.records.offset, m)[..m].to_vec(), vec![S::zero()]].concat()),
            At::Sum => Point::Sum,
        };
        self.list.push(point);
        self.points.insert((at, v), self.list.len() - 1);
        self.list.len() - 1
    }

    fn read(&mut self, column: Column, at: At) -> Aff<S> {
        let next = self.reads.len();
        let read = *self.index.entry((column, at)).or_insert(next);
        if read == next {
            let point = self.point(at, column.vars);
            self.reads.push(Read { column, point });
        }
        let mut aff = Aff::constant(S::zero());
        aff.terms.insert(read, S::one());
        aff
    }

    /// `Σ_j y^j limbs[j]`.
    fn limbs(&mut self, limbs: &[Column], at: At) -> Aff<S> {
        let mut aff = Aff::constant(S::zero());
        for (j, &column) in limbs.iter().enumerate() {
            let read = self.read(column, at);
            aff.add(&read, constant(Y_POWERS[j]));
        }
        aff
    }
}

const Y_POWERS: [E; 3] = [E::new(1, 0, 0), E::new(0, 1, 0), E::new(0, 0, 1)];

fn constant<S: Scalar>(x: impl Into<E>) -> S {
    S::constant(x.into())
}

/// The bus of `layout` with the public values `ports` (in the order of the ports) and the draws.
pub fn bus<S: Scalar>(layout: &Layout, ports: &[S], draws: Draws<S>) -> Bus<S> {
    let Draws {
        alpha,
        zeta,
        gamma,
        t,
        eta,
    } = draws;
    let (gate_vars, h, records) = (layout.gate_vars, layout.packs.call_vars(), &layout.records);
    let max_height = gate_vars.max(records.vars + 1);
    let mut b = Builder {
        layout,
        draws,
        w: digits(t, max_height + 1),
        index: BTreeMap::new(),
        points: BTreeMap::new(),
        list: Vec::new(),
        pulls: BTreeMap::new(),
        reads: Vec::new(),
    };
    let (w, one) = (b.w.clone(), S::one());
    let eta = powers(eta, layout.blocks.len() + 3);
    let gammas = powers(gamma, lane_power(layout.lanes.len()));
    let mut pairs = Vec::new();
    let mut linear = Aff::constant(S::zero());

    // The gate, masks, lanes and Q_W contribute to I_0.
    let [a, operand_b, c, d] = layout.operands.map(|x| b.limbs(&x, At::T));
    pairs.push((a, operand_b));
    linear.add(&c, one);
    linear.add(&d, one);
    for (x, (mask, operand)) in layout.masks.iter().zip(&layout.operands).enumerate() {
        let mut right = b.read(operand[1], At::T).scaled(gammas[mask_power(x)]);
        right.add(&b.read(operand[2], At::T), gammas[mask_power(x) + 1]);
        pairs.push((b.read(*mask, At::T), right));
    }
    let lanes = ratio(&w, h, gate_vars);
    for (l, (&lane, &raw)) in layout.lanes.iter().zip(&layout.raw).enumerate() {
        let k = gammas[lane_power(l)] * lanes;
        linear.add(&b.read(lane, At::T), k);
        linear.add(&b.read(raw, At::Y), k);
    }
    linear.add(&b.limbs(&layout.quotient, At::T), w[gate_vars]);

    // The copy term I_X pairs σ_X with b_X in b_X (α + σ_X) + w_X + w_r q_X.
    for (x, block) in layout.blocks.iter().enumerate() {
        let k = eta[1 + x];
        let push = b.limbs(&block.b, At::T);
        pairs.push((b.read(block.sigma, At::T), push.scaled(k)));
        linear.add(&push, k * alpha);
        linear.add(&b.limbs(&block.value, At::T), k);
        linear.add(&b.limbs(&block.q, At::T), k * w[block.vars]);
    }

    // The shuffle term I_T reads the second half on its coset for b_T (α + ord) + N_T + w_m q_T.
    let k = eta[1 + layout.blocks.len()];
    let field_form = |b: &mut Builder<S>, at: At| {
        let mut form = Aff::constant(one);
        form.add(&b.read(records.lev, at), zeta);
        form.add(&b.limbs(&records.fields[0], at), zeta.square());
        form.add(&b.limbs(&records.fields[1], at), zeta.square() * zeta);
        form
    };
    let push = b.limbs(&records.b, At::T);
    pairs.push((b.read(records.ord, At::T), push.scaled(k)));
    linear.add(&push, k * alpha);
    linear.add(&field_form(&mut b, At::Upper), k);
    linear.add(&b.limbs(&records.q, At::T), k * w[records.vars]);

    // Clearing the denominators of I_glob gives the weighted pulls, pushes and ports.
    let mut pulls: Vec<(Aff<S>, S)> = layout
        .blocks
        .iter()
        .map(|block| {
            let denominator = b.pulls(block.offset, block.vars)[block.vars];
            (b.limbs(&block.value, At::Pulls(block.offset)), denominator)
        })
        .collect();
    let denominator = b.pulls(records.offset, records.vars)[records.vars];
    pulls.push((field_form(&mut b, At::Lower), denominator));
    let port_tags: Vec<(S, S)> = layout
        .ports
        .iter()
        .enumerate()
        .map(|(j, &sigma)| (alpha + constant(tag(layout.public + j as u64)), alpha + constant(sigma)))
        .collect();
    let denominators: Vec<S> = pulls
        .iter()
        .map(|&(_, x)| x)
        .chain(port_tags.iter().flat_map(|&(a, b)| [a, b]))
        .collect();
    let others = others(&denominators);
    let k = eta[2 + layout.blocks.len()];
    let all = others[0] * denominators[0];
    for ((form, _), &other) in pulls.iter().zip(&others) {
        linear.add(form, k * other);
    }
    for block in &layout.blocks {
        linear.add(&b.limbs(&block.b, At::Sum), k * all);
    }
    linear.add(&b.limbs(&records.b, At::Sum), k * all);
    let ports_terms = others[pulls.len()..]
        .chunks(2)
        .zip(ports)
        .map(|(pair, &value)| value * (pair[0] + pair[1]));
    linear.constant += k * S::sum(ports_terms);

    pairs.push((linear, Aff::constant(one)));
    assert!(pairs.len() <= PAIRS, "at most 128 pairs");
    Bus {
        points: b.list,
        reads: b.reads,
        pairs,
    }
}

/// For each entry, the product of the others.
fn others<S: Scalar>(values: &[S]) -> Vec<S> {
    let mut out = vec![S::one(); values.len()];
    let mut prefix = S::one();
    for (o, &x) in out.iter_mut().zip(values) {
        *o = prefix;
        prefix *= x;
    }
    let mut suffix = S::one();
    for (o, &x) in out.iter_mut().zip(values).rev() {
        *o *= suffix;
        suffix *= x;
    }
    out
}

impl<S: Scalar> Bus<S> {
    /// At `rb`, the sent factors `a_i = X̃(rb, i)` give the affine form
    /// `ρ a_0 + ρ^2 a_1 + ρ^3 (a_0 Ỹ(rb, 0) + a_1 Ỹ(rb, 1))`.
    ///
    /// The bytecode's term `ρ^4 Σ_i eq(p_bc, i) bc_i` joins it as one more read.
    pub fn combine(&mut self, rb: &[S], a: &[S], rho: S, bytecode: Column, point: &[S]) -> Aff<S> {
        let eq = eq_kernel(rb);
        let half = eq.len();
        let mut form = Aff::constant(S::zero());
        for (i, (x, y)) in self.pairs.iter().enumerate() {
            let (j, k) = (i / half, eq[i % half] * rho);
            form.add(x, if j == 0 { k } else { k * rho });
            form.add(y, k * rho.square() * a[j]);
        }
        self.points.push(Point::Eq(point.to_vec()));
        self.reads.push(Read {
            column: bytecode,
            point: self.points.len() - 1,
        });
        form.terms.insert(self.reads.len() - 1, rho.square().square());
        form
    }

    /// The form weighs each zero-extended stack at the common point `r`. Each point weight and each column selector
    /// is evaluated once.
    pub fn weights(&self, form: &Aff<S>, r: &[S]) -> [S; 3] {
        let at: Vec<S> = self.points.iter().map(|point| point.at(r)).collect();
        let mut columns: BTreeMap<Column, S> = BTreeMap::new();
        for (&read, &k) in &form.terms {
            let Read { column, point } = self.reads[read];
            *columns.entry(column).or_insert_with(S::zero) += k * at[point];
        }
        let mut places = BTreeMap::new();
        let mut out = [S::zero(); 3];
        for (column, sum) in columns {
            out[column.stack] += sum * selector(&mut places, column.offset, column.vars, r);
        }
        out
    }
}

/// The selector `Π_(l ≥ from) eq(bit_l(offset), r_l)` locates an aligned block. Its suffixes share partial products.
fn selector<S: Scalar>(places: &mut BTreeMap<(usize, usize), S>, offset: usize, from: usize, r: &[S]) -> S {
    if from == r.len() {
        return S::one();
    }
    if let Some(&place) = places.get(&(from, offset >> from)) {
        return place;
    }
    let factor = if offset >> from & 1 == 1 {
        r[from]
    } else {
        S::one() + r[from]
    };
    let place = factor * selector(places, offset, from + 1, r);
    places.insert((from, offset >> from), place);
    place
}
