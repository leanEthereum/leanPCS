// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The stacking of random classes of random ranges: the derived sizes and the weights of the stack and of the bus
//! sides are upstream's, the classes of a range share one circuit, and no cell of the witness is a free choice.

#[path = "support/program.rs"]
mod guest;
use guest::program;
use leanvm_rec_1::circuit::Circuit;
use leanvm_verifier::layout::{BusBlock, GLOBAL_COLUMN_BASES, Layout, N_TABLES, QKECCAK, TABLE_LOG_FLOORS};
use leanvm_verifier::{E, MAX_STACKED_LOG, Placement, eq_eval, stack_offsets};
use leanvm_verifier_circuit::builder::{Val, record};
use leanvm_verifier_circuit::bus::ColumnClaim;
use leanvm_verifier_circuit::class::{Counts, OneHot};
use leanvm_verifier_circuit::multilinear::Placements;
use leanvm_verifier_circuit::{Range, Shape};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::collections::BTreeMap;

/// `length` random coordinates, then zeros up to `top`, in public cells: the circuit's point and upstream's.
fn point(rng: &mut StdRng, length: usize, top: usize) -> (Vec<Val>, Vec<E>) {
    let stock: Vec<E> = (0..length).map(|_| E::new(rng.random(), rng.random(), 0)).collect();
    let circuit: Vec<Val> = (stock.iter().copied())
        .chain(vec![E::ZERO; top - length])
        .map(Val::free)
        .collect();
    circuit
        .iter()
        .for_each(|value| value.limbs().iter().for_each(|word| word.public()));
    (circuit, stock)
}

/// The blocks of a bus side of `class` as upstream lays them out.
fn side(framework: &[usize], blocks: &[usize]) -> Vec<Placement> {
    let sizes = [framework, blocks].concat();
    let (offsets, _) = stack_offsets(&sizes);
    sizes
        .into_iter()
        .zip(offsets)
        .map(|(variables, index)| Placement { variables, index })
        .collect()
}

/// Records the stacking of `class` in `range` and checks each value against upstream's layout of `class`.
fn stacking(range: &Range, top: &Layout, class: &Shape, rng: &mut StdRng) -> (Circuit, Vec<u64>) {
    let stock = class.layout(program().bytecode()).expect("an admitted class");
    let framework = [0, 1, stock.log_memory, stock.log_bytecode];
    let log_rows = |blocks: &[BusBlock]| blocks.iter().map(|block| block.log_rows).collect::<Vec<_>>();
    let (push, count) = (
        side(&framework, &log_rows(&stock.push)),
        side(&[], &log_rows(&stock.count)),
    );
    let depth = stack_offsets(&[&framework[..], &log_rows(&stock.push)].concat()).1;
    let ((), circuit, witness) = record(|| {
        let one_hot = |low: usize, high: usize, value: usize| OneHot::new(low, high, value);
        let memory = one_hot(
            range.low.log_memory as usize,
            range.high.log_memory as usize,
            stock.log_memory,
        );
        let heights: Vec<OneHot> = (0..N_TABLES)
            .map(|t| {
                one_hot(
                    range.low.table_log_heights[t],
                    range.high.table_log_heights[t],
                    class.table_log_heights[t],
                )
            })
            .collect();
        let rate = one_hot(
            range.low.log_inv_rate as usize,
            range.high.log_inv_rate as usize,
            class.log_inv_rate as usize,
        );
        let counts = Counts::new(memory, heights, rate, top);
        let placements = Placements::new(&counts, top);
        let public = |value: Val| value.limbs().iter().for_each(|word| word.public());
        for (one_hot, value) in [
            (&counts.stacking.stack, stock.stack_log),
            (&counts.stacking.lanes, stock.stack_lanes),
            (&counts.stacking.depth, depth),
        ] {
            let hot: Vec<E> = (one_hot.low..=one_hot.high())
                .map(|k| E::new(u64::from(k == value), 0, 0))
                .collect();
            assert_eq!(
                one_hot.entries.iter().map(|entry| entry.value()).collect::<Vec<_>>(),
                hot
            );
            one_hot.entries.iter().copied().for_each(public);
        }

        // The memory columns share their claim point, and the columns of one table share theirs, as in the walk.
        let (x, stock_x) = point(rng, stock.stack_log, counts.stacking.stack.high());
        let owner = |column: usize| match column {
            0..4 => 0,
            4..6 => column,
            _ => {
                6 + GLOBAL_COLUMN_BASES
                    .iter()
                    .rposition(|&base| base <= column)
                    .expect("a table column")
            }
        };
        let mut points: BTreeMap<usize, (Vec<Val>, Vec<E>)> = BTreeMap::new();
        let (claims, stock_weights): (Vec<ColumnClaim>, Vec<E>) = (stock.placements.iter().enumerate())
            .filter_map(|(column, placement)| Some((column, (*placement)?)))
            .map(|(column, placement)| {
                let length = top.placements[column].expect("a column of the range").variables;
                let (claim_point, stock_point) = (points.entry(owner(column)))
                    .or_insert_with(|| point(rng, placement.variables, length))
                    .clone();
                let stock_point = placement.stack_point(&stock_point, stock.stack_log);
                let claim = ColumnClaim {
                    column,
                    point: claim_point,
                    value: Val::ZERO,
                };
                (claim, eq_eval(&stock_point, &stock_x))
            })
            .unzip();
        let at = placements.at_stack(&x);
        let weights = placements.on_stack(&claims, &at);
        assert_eq!(
            weights.iter().map(|weight| weight.value()).collect::<Vec<_>>(),
            stock_weights
        );
        weights.into_iter().for_each(public);
        let above = placements.above(QKECCAK, &at);
        assert_eq!(
            above.value(),
            stock.placements[QKECCAK].expect("q_keccak").eq_above(&stock_x)
        );
        public(above);

        let (zeta, stock_zeta) = point(rng, depth, counts.stacking.depth.high());
        for (index, blocks) in [&push, &push, &count].into_iter().enumerate() {
            let selectors = placements.bus_selectors(index, &zeta).concat();
            let stock: Vec<E> = blocks.iter().map(|block| block.eq_above(&stock_zeta)).collect();
            assert_eq!(
                selectors.iter().map(|selector| selector.value()).collect::<Vec<_>>(),
                stock
            );
            selectors.into_iter().for_each(public);
        }
    });
    (circuit, witness)
}

/// For a capacity, the benchmark range, a range from the floors and random ranges: the least class and classes between
/// the bounds that the capacity admits share one circuit, and each witness satisfies it. A change of one cell of the
/// least class's witness to its value for another class breaks the circuit.
#[test]
fn stacking_follows_upstream() {
    let mut rng = StdRng::seed_from_u64(5);
    let bytecode = program().bytecode();
    let shape = |log_memory: u64, table_log_heights: Vec<usize>| Shape {
        log_memory,
        table_log_heights,
        log_inv_rate: 2,
    };
    let mut ranges = vec![
        Range::capacity(bytecode, 19).expect("a capacity"),
        Range {
            low: shape(16, vec![12, 12, 12, 12, 11, 11]),
            high: shape(22, vec![17, 17, 17, 17, 16, 16]),
            capacity: MAX_STACKED_LOG,
        },
        Range {
            low: shape(1, vec![0, 0, 0, 0, 0, 9]),
            high: shape(4, vec![4, 4, 4, 4, 4, 11]),
            capacity: MAX_STACKED_LOG,
        },
    ];
    while ranges.len() < 8 {
        let low = shape(
            rng.random_range(1..=20),
            (0..N_TABLES)
                .map(|t| rng.random_range(TABLE_LOG_FLOORS[t]..=16))
                .collect(),
        );
        let mut high = shape(
            low.log_memory + rng.random_range(0..=5),
            low.table_log_heights
                .iter()
                .map(|&h| h + rng.random_range(0..=4))
                .collect(),
        );
        high.log_inv_rate = rng.random_range(2..=4);
        let range = Range {
            low,
            high,
            capacity: MAX_STACKED_LOG,
        };
        if range.layout(bytecode).is_ok() {
            ranges.push(range);
        }
    }
    for range in ranges {
        let top = range.layout(bytecode).expect("an admitted range");
        let between = |rng: &mut StdRng| {
            let pick = |rng: &mut StdRng, low: u64, high: u64| rng.random_range(low..=high);
            let mut class = range.low.clone();
            class.log_memory = pick(rng, range.low.log_memory, range.high.log_memory);
            class.log_inv_rate = pick(rng, range.low.log_inv_rate, range.high.log_inv_rate);
            for (t, height) in class.table_log_heights.iter_mut().enumerate() {
                *height = pick(rng, *height as u64, range.high.table_log_heights[t] as u64) as usize;
            }
            class
        };
        // The classes with one size at its largest value reach the capacity of a range from the floors.
        let largest = (0..=N_TABLES).map(|size| {
            let mut class = range.low.clone();
            match size {
                N_TABLES => class.log_memory = range.high.log_memory,
                table => class.table_log_heights[table] = range.high.table_log_heights[table],
            }
            class
        });
        let admitted = |class: &Shape| {
            class
                .layout(bytecode)
                .is_ok_and(|layout| layout.stack_log <= range.capacity)
        };
        let classes: Vec<Shape> = [range.low.clone(), range.high.clone()]
            .into_iter()
            .chain(largest)
            .chain((0..20).map(|_| between(&mut rng)))
            .filter(admitted)
            .take(5)
            .collect();
        let runs: Vec<_> = classes
            .iter()
            .map(|class| stacking(&range, &top, class, &mut rng))
            .collect();
        let public = |witness: &[u64]| {
            runs[0]
                .0
                .public
                .iter()
                .map(|&cell| witness[cell as usize])
                .collect::<Vec<_>>()
        };
        for (circuit, witness) in &runs {
            assert_eq!(circuit, &runs[0].0);
            assert_eq!(circuit.check(witness, &public(witness)), Ok(()));
        }
        let ((circuit, least), (_, largest)) = (&runs[0], &runs[runs.len() - 1]);
        let changed: Vec<usize> = (0..least.len()).filter(|&cell| least[cell] != largest[cell]).collect();
        for &cell in changed.iter().step_by(changed.len() / 300 + 1) {
            let mut witness = least.clone();
            witness[cell] = largest[cell];
            assert!(
                circuit.check(&witness, &public(least)).is_err(),
                "cell {cell} of {range:?}"
            );
        }
    }
}
