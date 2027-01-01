// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The pi1 prover commits two stacks, writes the stream for [`crate::verifier::verify`] and opens three claims.

pub mod copy;
pub mod linear;
pub mod quadratic;
pub mod relations;
pub mod tables;

use crate::bus::{Bus, Draws, PAIRS, bus};
use crate::prover::linear::{LOW, ReadSum, pieces};
use crate::prover::quadratic::Quadratic;
use crate::prover::tables::Tables;
use crate::setup::{C1, C2, F, INPUT_PORTS, Layout, Setup, Stack, stack_words, to_cosets, words_mut};
use crate::verifier::{Claim, FOLDS, Proof, seed};
use leanvm_statement::field::{E, ONE, ZERO};
use leanvm_statement::multilinear::extend;
use leanvm_statement::transcript::{ChainWriter, root_halves};
use packed_chi::prover::cubic::Cubic;
use packed_chi::prover::fold::{BitSums, halve, raw_terms, raw_weights, upper};
use packed_chi::prover::weights::Weights;
use packed_chi::{cover, factors, terminal};
use pcs_claim::{Words, lean_pcs};
use primitives::field::{F64, F192};
use std::array::from_fn;
use std::mem;
use std::time::Instant;

pub use crate::stack::Memory;

/// Each phase's time in seconds.
pub type Phases = Vec<(&'static str, f64)>;

/// Proves the circuit of `setup` on its tables ([`Tables::new`] of a witness). `on_stream` is called with the stream,
/// before the openings.
pub fn prove(setup: &Setup, mut tables: Tables, on_stream: impl FnOnce(&[u8])) -> (Proof, Phases) {
    let mut clock = Clock(Instant::now(), Vec::new());
    let layout = &setup.layout;
    let mut words = mem::replace(&mut tables.words, Words::Heap(Vec::new()));
    let lanes = mem::take(&mut tables.lanes);
    tables.write(setup, &lanes, words_mut(&mut words));
    clock.lap("tables");
    let first = Stack::commit(words, layout.stacks[C1], setup.memory == Memory::Fast);
    clock.lap("first commitment");

    let ports = &tables.ports;
    let input: Vec<u8> = ports[..INPUT_PORTS].iter().flat_map(|p| p.c0.to_be_bytes()).collect();
    let mut writer = ChainWriter::new(seed(&setup.iv, &input.try_into().expect("32 bytes")));
    writer.send_root(&first.root());
    ports[INPUT_PORTS..].iter().for_each(|&x| writer.send(x));
    let [alpha, zeta, gamma, u, v] = writer.sample_wide(5).try_into().expect("five challenges");
    let second = second_stack(setup, &tables, lanes, [alpha, zeta, gamma], &mut clock);
    writer.send_root(&second.root());
    let [t, eta] = writer.sample_wide(2).try_into().expect("two challenges");

    // The bus combines the reads in pairs and folds the Frobenius form of the χ terms.
    let bus = bus(
        layout,
        ports,
        Draws {
            alpha,
            zeta,
            gamma,
            t,
            eta,
        },
    );
    let stacks = [first.words(), second.words(), setup.fixed.words()];
    let point = &ports[INPUT_PORTS..ports.len() - 1];
    let (r, values) = sumcheck(layout, stacks, bus, point, [u, v], &mut writer, &mut clock);
    on_stream(&writer.stream);
    let claim = |stack: &Stack, g: usize| {
        Claim {
            root: root_halves(&stack.root()),
            point: r[..layout.stacks[g]].to_vec(),
            value: values[g],
        }
        .pcs()
    };
    let claims = [claim(&first, C1), claim(&second, C2), claim(&setup.fixed, F)];
    let openings = [
        first.open_once(&claims[0]),
        second.open_once(&claims[1]),
        setup.fixed.open(&claims[2]),
    ];
    clock.lap("openings");
    let proof = Proof {
        stream: writer.stream,
        openings,
    };
    (proof, clock.1)
}

fn second_stack(
    setup: &Setup,
    tables: &Tables,
    lanes: Vec<Vec<F64>>,
    [alpha, zeta, gamma]: [E; 3],
    clock: &mut Clock,
) -> Stack {
    let mut words = stack_words(setup.ends[C2], setup.memory);
    let mut cosets = to_cosets(
        &tables
            .operands
            .as_flattened()
            .iter()
            .map(Vec::as_slice)
            .collect::<Vec<_>>(),
    )
    .into_iter();
    let operands: [[Vec<F64>; 3]; 4] = from_fn(|_| from_fn(|_| cosets.next().expect("twelve limbs")));
    clock.lap("operands on the coset");
    copy::write(setup, tables, &lanes, &operands, alpha, zeta, words_mut(&mut words));
    clock.lap("copy argument");
    relations::write(setup, &operands, &lanes, gamma, words_mut(&mut words));
    drop((lanes, operands));
    clock.lap("relations");
    let second = Stack::commit(words, setup.layout.stacks[C2], false);
    clock.lap("second commitment");
    second
}

fn sumcheck(
    layout: &Layout,
    stacks: [&[F64]; 3],
    mut bus: Bus<E>,
    point: &[E],
    [u, v]: [E; 2],
    writer: &mut ChainWriter,
    clock: &mut Clock,
) -> (Vec<E>, [E; 3]) {
    let (packs, rows, slots) = (layout.packs, layout.rows(), layout.slots());
    let mut pieces = pieces(&bus.reads, &bus.points, stacks);
    let reads: Vec<E> = pieces.iter().map(|piece| piece.value()).collect();
    let mut pairs = Quadratic::new(vec![ZERO; PAIRS], vec![ZERO; PAIRS]);
    for (i, (x, y)) in bus.pairs.iter().enumerate() {
        (pairs.weights[i], pairs.values[i]) = (x.at(&reads), y.at(&reads));
    }
    clock.lap("bus");
    let weights = Weights::new(v);
    let tables = packs.tables();
    let sums: Vec<BitSums> = tables
        .iter()
        .map(|&t| BitSums::new(t, stacks[C1], &weights, u))
        .collect();
    let raw_start = packs.b_words();
    let raw_lanes = &stacks[C1][raw_start..];
    let mut terms = raw_terms(packs, raw_lanes, &weights, u).to_vec();
    for table_terms in sums.iter().map(|s| s.terms(u)) {
        terms.iter_mut().zip(table_terms).for_each(|(t, x)| *t += x);
    }
    clock.lap("bit sums");
    let (rb, factors) = fold_rounds(&mut pairs, &mut terms, writer);
    pairs.weights.iter().for_each(|&a| writer.send(a));
    let rho = writer.sample();
    let form = bus.combine(&rb, &pairs.weights, rho, layout.bytecode, point);
    pieces.extend(linear::pieces(&bus.reads[pieces.len()..], &bus.points, stacks));
    let coefficients: Vec<E> = (0..bus.reads.len())
        .map(|read| form.terms.get(&read).copied().unwrap_or(ZERO))
        .collect();
    let mut cubics: Vec<Cubic> = tables
        .iter()
        .map(|&t| Cubic::new(t, stacks[C1], &weights, u, &factors))
        .collect();
    let raw_words = stacks[C1][raw_start..][..64 * packs.calls()]
        .iter()
        .map(|w| E::new(w.0, 0, 0))
        .collect();
    let raw = Quadratic::new(raw_weights(packs, &weights, u, &factors), raw_words);
    let tiles = 1 << (rows + slots - LOW);
    let mut linear = ReadSum::new(pieces, coefficients, stacks, tiles, raw_start >> LOW, raw);
    clock.lap("shared rounds");

    // The joint sumcheck folds the rows, checks the cover of each table after its rows and folds the slots.
    let first = sums
        .iter()
        .map(|s| s.message(u, &factors))
        .chain(cubics.iter().map(Cubic::nested_message))
        .fold([ZERO; 3], add);
    let mut r = Vec::with_capacity(rows + slots);
    for _ in 0..rows {
        let [c0, c2, c3] = if r.is_empty() {
            first
        } else {
            cubics
                .iter_mut()
                .zip(&tables)
                .filter(|(_, t)| t.row_vars() > r.len())
                .map(|(cubic, _)| cubic.message())
                .fold([ZERO; 3], add)
        };
        let [d0, d2] = linear.message();
        [c0 + d0, c2 + d2, c3].into_iter().for_each(|c| writer.send(c));
        let x = writer.sample();
        for (cubic, _) in cubics.iter_mut().zip(&tables).filter(|(_, t)| t.row_vars() > r.len()) {
            cubic.bind(x);
        }
        linear.bind(x);
        r.push(x);
        if r.len() == LOW {
            clock.lap("row rounds on the reads' tiles");
        }
        if let Some(t) = tables.iter().position(|t| t.row_vars() == r.len()) {
            let b = cubics[t].values();
            let even = [b[0], b[2], b[4]];
            even.iter().for_each(|&x| writer.send(x));
            let xi = writer.sample();
            let end = terminal(tables[t], u, v, &factors, &r);
            let at = tables[t].start >> r.len();
            let slot = linear.slots();
            slot.values[at..][..5].copy_from_slice(&b);
            slot.weights[at..][..5].copy_from_slice(&end.linear);
            cover(&mut slot.weights[at..][..5], &end.product, &even, xi);
        }
    }
    clock.lap("row rounds");
    let slot = linear.slots();
    for _ in 0..slots {
        slot.message().into_iter().for_each(|c| writer.send(c));
        let x = writer.sample();
        slot.bind(x);
        r.push(x);
    }
    let values: [E; 3] = from_fn(|g| {
        let outside = extend(ONE, &r[layout.stacks[g]..]);
        if outside == ZERO {
            let point: Vec<F192> = r[..layout.stacks[g]].iter().map(|&x| F192::from(x)).collect();
            E::from(lean_pcs::evaluate(stacks[g], &point))
        } else {
            slot.values[g] * outside.inv()
        }
    });
    values.iter().for_each(|&x| writer.send(x));
    clock.lap("slots");
    (r, values)
}

fn fold_rounds(pairs: &mut Quadratic, terms: &mut Vec<E>, writer: &mut ChainWriter) -> (Vec<E>, Vec<E>) {
    let (mut rb, mut lambdas) = (Vec::with_capacity(FOLDS.len()), Vec::with_capacity(FOLDS.len()));
    for _ in FOLDS {
        pairs
            .message()
            .into_iter()
            .chain([upper(terms)])
            .for_each(|x| writer.send(x));
        let [r, lambda] = writer.sample_wide(2).try_into().expect("two challenges");
        pairs.bind(r);
        halve(terms, lambda);
        rb.push(r);
        lambdas.push(lambda);
    }
    (rb, factors(&lambdas))
}

fn add(a: [E; 3], b: [E; 3]) -> [E; 3] {
    from_fn(|i| a[i] + b[i])
}

struct Clock(Instant, Phases);

impl Clock {
    fn lap(&mut self, name: &'static str) {
        let now = Instant::now();
        self.1.push((name, (now - self.0).as_secs_f64()));
        self.0 = now;
    }
}
