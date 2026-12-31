// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The bus phase of three classes of one program, with bus depths 19, 20 and 21, table sumchecks of 14, 15 and 16
//! rounds and KECCAK heights 9, 10 and 11, in the range from the floors to the largest of them. The classes share one
//! circuit, each class's values are those of the circuit of its class alone with zeros past its sizes, and a changed
//! scalar of an active unit breaks it.

#[path = "support/classes.rs"]
mod classes;
use classes::{input, program, proof};
use lean_vm_core::cpu::public_input_bytes;
use leanvm_middle::circuit::Circuit;
use leanvm_verifier::layout::{BUS_BITS, Layout, MIN_LOG_MEMORY, N_TABLES, TABLE_LOG_FLOORS};
use leanvm_verifier::{E, MAX_STACKED_LOG, Summary, VerifierError, n_xi_powers, verify_execution, xi_form_base};
use leanvm_verifier_circuit::builder::{Val, record};
use leanvm_verifier_circuit::bus::{table_sumcheck, verify_bus_balance};
use leanvm_verifier_circuit::class::{Counts, OneHot};
use leanvm_verifier_circuit::multilinear::{Placements, dot, powers};
use leanvm_verifier_circuit::transcript::Transcript;
use leanvm_verifier_circuit::{Range, Shape, public_words, row_count};

/// The walk before the bus reads the announced sizes as one-hots of `class` in `range` with the bits of the row counts,
/// then the root and the OOD sample.
fn front(transcript: &mut Transcript, layout: &Layout, range: &Range, class: &Shape) -> (Counts, Vec<Vec<Val>>) {
    let announced = transcript.next_scalars(2 + N_TABLES);
    let size = |low: u64, high: u64, value: u64| OneHot::new(low as usize, high as usize, value as usize);
    let memory = size(range.low.log_memory, range.high.log_memory, class.log_memory);
    let heights: Vec<OneHot> = (0..N_TABLES)
        .map(|t| {
            let [low, high, value] = [&range.low, &range.high, class].map(|shape| shape.table_log_heights[t] as u64);
            size(low, high, value)
        })
        .collect();
    let rows = (announced[1..=N_TABLES].iter().zip(&heights).zip(TABLE_LOG_FLOORS))
        .map(|((&count, height), floor)| row_count(count, height, floor))
        .collect();
    let rate = size(range.low.log_inv_rate, range.high.log_inv_rate, class.log_inv_rate);
    let counts = Counts::new(memory, heights, rate, layout);
    transcript.next_digest();
    for sel in counts.stacking.stack.mask() {
        transcript.switched(sel, Val::ZERO, |t| t.sample());
    }
    transcript.next_scalar();
    (counts, rows)
}

/// Records the walk through the table sumcheck of `bytes`, a proof of `class`, in `range`. Returns the circuit, whether
/// the witness satisfies it, and the values of the bus phase. These are zeta, the bytecode point, the bytecode value and
/// the next challenge, the totals, each column claim's point and value, and each table's point and evaluations.
fn bus_phase(range: &Range, class: &Shape, bytes: &[u8]) -> (Circuit, bool, Vec<Vec<E>>) {
    let bytecode = program().bytecode();
    let layout = range.layout(bytecode).expect("an admitted range");
    let (values, circuit, witness) = record(|| {
        let input = public_words(&public_input_bytes(&input()));
        let mut transcript = Transcript::new(bytes, bytecode.fiat_shamir_iv(), input);
        let (counts, rows) = front(&mut transcript, &layout, range, class);
        let placements = Placements::new(&counts, &layout);
        let bus = verify_bus_balance(&layout, &counts, &placements, &rows, &mut transcript);
        let xi_powers = powers(transcript.sample(), n_xi_powers(&layout.tables));
        let (constraint_powers, form_powers) = xi_powers.split_at(xi_form_base(&layout.tables));
        let target = dot(form_powers, &bus.totals);
        let tables = table_sumcheck(
            &layout.tables,
            &counts,
            &bus.forms,
            constraint_powers,
            form_powers,
            &bus.point,
            target,
            &mut transcript,
        );
        let next = transcript.sample();
        let claims = (bus.claims.iter()).flat_map(|claim| [claim.point.clone(), vec![claim.value]]);
        let tables = tables.into_iter().flat_map(|(point, values)| [point, values]);
        [
            bus.point,
            bus.bytecode_point,
            vec![bus.bytecode_value, next],
            bus.totals,
        ]
        .into_iter()
        .chain(claims)
        .chain(tables)
        .map(|values| values.iter().map(|value| value.value()).collect())
        .collect()
    });
    let public: Vec<u64> = (public_input_bytes(&input()).as_chunks::<8>().0.iter())
        .map(|word| u64::from_be_bytes(*word))
        .collect();
    let satisfied = circuit.check(&witness, &public).is_ok();
    (circuit, satisfied, values)
}

/// The root layer's first child, the last layer's last round coefficient and its last child, and the first coefficient
/// of the table sumcheck. Each is a scalar of an active unit, with the stock error when it changes.
fn tampers(summary: &Summary) -> [(usize, VerifierError); 4] {
    let layout = Shape::of(summary).layout(program().bytecode()).expect("the class");
    let rounds = layout.table_log_heights.iter().max().expect("a table");
    let width: usize = layout.tables.iter().map(|table| table.width()).sum();
    let bytecode_value = summary.keccak_scalars.start - width - 3 * rounds - 1;
    let last_child = bytecode_value - 2 * BUS_BITS - 7;
    [
        (13, VerifierError::GkrLayer(0)),
        (last_child - 12, VerifierError::GkrLayer(0)),
        (last_child, VerifierError::GkrLayer(0)),
        (bytecode_value + 1, VerifierError::TableSumcheckTerminal),
    ]
}

#[test]
fn the_bus_phase_follows_each_class_of_a_range() {
    let proofs = [(1024, 1), (2048, 300), (4096, 600)].map(|counts| proof(counts, 1));
    let high = Shape::of(&proofs[2].1);
    let low = Shape {
        log_memory: MIN_LOG_MEMORY as u64,
        table_log_heights: TABLE_LOG_FLOORS.to_vec(),
        log_inv_rate: high.log_inv_rate,
    };
    let range = Range {
        low,
        high,
        capacity: MAX_STACKED_LOG,
    };
    let mut circuits = Vec::new();
    for (bytes, summary) in &proofs {
        let class = Shape::of(summary);
        let alone = Range {
            low: class.clone(),
            high: class.clone(),
            capacity: MAX_STACKED_LOG,
        };
        let (_, satisfied_alone, want) = bus_phase(&alone, &class, bytes);
        let (circuit, satisfied, values) = bus_phase(&range, &class, bytes);
        assert!(satisfied_alone && satisfied, "{class:?}");
        let padded = |(values, want): (&Vec<E>, &Vec<E>)| {
            let (head, tail) = values.split_at(want.len());
            head == want && tail.iter().all(|&value| value == E::ZERO)
        };
        assert!(
            values.len() == want.len() && values.iter().zip(&want).all(padded),
            "{class:?}"
        );
        for (position, error) in tampers(summary) {
            let mut tampered = bytes.clone();
            tampered[24 * position] ^= 1;
            let stock = verify_execution(program().bytecode(), &public_input_bytes(&input()), &tampered);
            let same = |found: &VerifierError| match (found, error) {
                (VerifierError::GkrLayer(_), VerifierError::GkrLayer(_)) => true,
                (found, error) => *found == error,
            };
            assert!(
                stock.as_ref().is_err_and(same),
                "{error} at {position}: {:?}",
                stock.err()
            );
            assert!(!bus_phase(&range, &class, &tampered).1, "{error} at {position}");
        }
        circuits.push(circuit);
    }
    assert!(circuits.windows(2).all(|pair| pair[0] == pair[1]));
}
