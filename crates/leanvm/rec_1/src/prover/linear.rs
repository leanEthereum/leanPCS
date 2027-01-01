// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The reads' part of the joint sumcheck, `Σ W_Γ Γ` on the three stacks, and the raw lanes' weights of the χ terms.
//!
//! A read weighs an aligned column by a tensor. Its first seven variables are a tile of 128 words. Before the rounds,
//! each read's partial `Σ_hi high(hi) Γ(tile + hi, ·)` gives its value. The first seven rounds run on the reads'
//! tiles alone. Then each stack's tiles are folded once by the seven challenges, and the rounds go on with one weight
//! a tile.

use crate::bus::{Point, Read};
use crate::prover::quadratic::Quadratic;
use crate::setup::C1;
use leanvm_statement::field::{E, ZERO};
use leanvm_statement::multilinear::{dot, eq_kernel};
use primitives::field::{F64, F192, Prod8, Weights8, dot_base, mul_base_splat8};

/// Variables of a tile.
pub const LOW: usize = 7;
const TILE: usize = 1 << LOW;
/// Number of tiles per task when summing a read.
const TASK: usize = 256;

/// A tiled read carries the weights within a tile, the weights across tiles and its partial sum.
pub struct Piece {
    stack: usize,
    tile: usize,
    low: Vec<E>,
    high: Vec<E>,
    partial: Vec<E>,
}

impl Piece {
    pub fn value(&self) -> E {
        dot(&self.low, &self.partial)
    }
}

/// The pieces of `reads` at `points` on the stacks' words.
pub fn pieces(reads: &[Read], points: &[Point<E>], stacks: [&[F64]; 3]) -> Vec<Piece> {
    let mut pieces: Vec<Piece> = reads
        .iter()
        .map(|&Read { column, point }| {
            let split = column.vars.min(LOW);
            let mut low = vec![ZERO; TILE];
            let at = column.offset % TILE;
            let table = points[point].table(0, split);
            low[at..at + table.len()].copy_from_slice(&table);
            Piece {
                stack: column.stack,
                tile: column.offset / TILE,
                low,
                high: points[point].table(split, column.vars),
                partial: Vec::new(),
            }
        })
        .collect();
    let tasks: Vec<(usize, usize)> = pieces
        .iter()
        .enumerate()
        .flat_map(|(i, piece)| (0..piece.high.len()).step_by(TASK).map(move |first| (i, first)))
        .collect();
    let sums: Vec<[Prod8; TILE / 8]> = parallel::map_collect(tasks.len(), |task| {
        let (i, first) = tasks[task];
        let piece = &pieces[i];
        let mut sum = [Prod8::ZERO; TILE / 8];
        for (hi, &a) in piece.high.iter().enumerate().skip(first).take(TASK) {
            let row = &stacks[piece.stack][(piece.tile + hi) * TILE..][..TILE];
            let a = F192::from(a);
            sum.iter_mut()
                .zip(row.as_chunks::<8>().0)
                .for_each(|(s, words)| *s ^= mul_base_splat8(a, words));
        }
        sum
    });
    let mut totals: Vec<[Prod8; TILE / 8]> = (0..pieces.len()).map(|_| [Prod8::ZERO; TILE / 8]).collect();
    for (&(i, _), sum) in tasks.iter().zip(sums) {
        totals[i].iter_mut().zip(sum).for_each(|(t, s)| *t ^= s);
    }
    for (piece, total) in pieces.iter_mut().zip(totals) {
        piece.partial = total
            .into_iter()
            .flat_map(|s| s.reduce_lanes().to_array().map(E::from))
            .collect();
    }
    pieces
}

/// After `ρ`, the read coefficients weigh the pieces alongside the raw lane term.
pub struct ReadSum<'a> {
    pieces: Vec<Piece>,
    coefficients: Vec<E>,
    stacks: [&'a [F64]; 3],
    /// Tiles a stack, and the tiles of `B` at the start of `C1`, which the χ terms weigh.
    tiles: usize,
    skip: usize,
    low: Vec<E>,
    product: Quadratic,
    raw: Option<Quadratic>,
}

impl<'a> ReadSum<'a> {
    /// `tiles` tiles a stack, `B` the first `skip` of `C1`, and `raw` the raw lanes' term at the tile after them.
    pub fn new(
        pieces: Vec<Piece>,
        coefficients: Vec<E>,
        stacks: [&'a [F64]; 3],
        tiles: usize,
        skip: usize,
        raw: Quadratic,
    ) -> Self {
        let weights = pieces
            .iter()
            .zip(&coefficients)
            .flat_map(|(p, &k)| p.low.iter().map(move |&x| k * x))
            .collect();
        let values = pieces.iter().flat_map(|p| p.partial.iter().copied()).collect();
        Self {
            pieces,
            coefficients,
            stacks,
            tiles,
            skip,
            low: Vec::with_capacity(LOW),
            product: Quadratic::new(weights, values),
            raw: Some(raw),
        }
    }

    pub fn message(&self) -> [E; 2] {
        let [a, b] = self.product.message();
        self.raw.as_ref().map_or([a, b], |raw| {
            let [c, d] = raw.message();
            [a + c, b + d]
        })
    }

    pub fn bind(&mut self, r: E) {
        self.product.bind(r);
        if let Some(raw) = &mut self.raw {
            raw.bind(r);
        }
        self.low.push(r);
        if self.low.len() == LOW {
            self.product = self.tiles();
            self.raw = None;
        }
    }

    /// Each stack's tiles folded at the seven challenges, the reads' and the raw lanes' weights on them.
    fn tiles(&self) -> Quadratic {
        let eq = eq_kernel(&self.low);
        let packed: Vec<Weights8> = eq
            .as_chunks::<8>()
            .0
            .iter()
            .map(|w| Weights8::new(&w.map(F192::from)))
            .collect();
        let tiles = self.tiles;
        let values = parallel::map_collect(3 * tiles, |i| {
            let (stack, tile) = (i / tiles, i % tiles);
            let words = self.stacks[stack];
            if (stack == C1 && tile < self.skip) || (tile + 1) * TILE > words.len() {
                ZERO
            } else {
                E::from(dot_base(&packed, &words[tile * TILE..][..TILE]).reduce())
            }
        });
        let mut weights = vec![ZERO; 3 * tiles];
        for (piece, &k) in self.pieces.iter().zip(&self.coefficients) {
            let k = k * dot(&eq, &piece.low);
            let at = piece.stack * tiles + piece.tile;
            weights[at..]
                .iter_mut()
                .zip(&piece.high)
                .for_each(|(w, &h)| *w += k * h);
        }
        let raw = self.raw.as_ref().expect("the raw lanes' term");
        weights[C1 * tiles + self.skip..]
            .iter_mut()
            .zip(&raw.weights)
            .for_each(|(w, &x)| *w += x);
        Quadratic::new(weights, values)
    }

    /// Each stack's words at the row point so far, on the variables left.
    pub fn slots(&mut self) -> &mut Quadratic {
        assert!(self.raw.is_none(), "the tiles folded");
        &mut self.product
    }
}
