// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Keccak reduction and the ring switch at a range of KECCAK heights. One stock proof runs in ranges that hold its
//! height at the bottom, in the middle and at the top. A bound below the stock floor only moves the class in the range.

#[path = "support/program.rs"]
mod guest;
use guest::program;
use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_middle::circuit::{Circuit, Violation};
use leanvm_verifier::keccak::{INPUT_WORDS, KeccakShape, OUTPUT_WORDS, PRODUCT_BITS};
use leanvm_verifier::layout::{K_BITS, KECCAK_INW, KECCAK_OUT, Layout, N_TABLES, OP_KECCAK, TABLE_LOG_FLOORS};
use leanvm_verifier::{
    E, KECCAK_INPUT_BASE, KECCAK_WORD_BITS, Summary, VerifierError, n_xi_powers, verify_execution, xi_form_base,
};
use leanvm_verifier_circuit::builder::{Val, record};
use leanvm_verifier_circuit::bus::{table_sumcheck, verify_bus_balance};
use leanvm_verifier_circuit::class::{Counts, OneHot};
use leanvm_verifier_circuit::keccak::{output_weights, verify_keccak};
use leanvm_verifier_circuit::multilinear::{Placements, dot, eq_kernel, powers};
use leanvm_verifier_circuit::ring_switch::ring_switch;
use leanvm_verifier_circuit::transcript::Transcript;
use leanvm_verifier_circuit::{Shape, public_words, row_count};
use primitives::field::F192;

struct Proof {
    public_input: [u8; 32],
    bytes: Vec<u8>,
    summary: Summary,
}

/// The walk at the proof's own class up to the Keccak reduction: the KECCAK table's point, and the claims on its output
/// words and on its input words.
fn keccak_inputs(transcript: &mut Transcript, layout: &Layout, shape: &Shape) -> (Vec<Val>, [(Vec<Val>, Val); 2]) {
    let size = |value: usize| OneHot::new(value, value, value);
    let announced = transcript.next_scalars(2 + N_TABLES);
    let heights: Vec<OneHot> = shape.table_log_heights.iter().map(|&h| size(h)).collect();
    let rows: Vec<Vec<Val>> = (announced[1..].iter().zip(&heights).zip(TABLE_LOG_FLOORS))
        .map(|((&count, height), floor)| row_count(count, height, floor))
        .collect();
    let counts = Counts::new(
        size(layout.log_memory),
        heights,
        size(shape.log_inv_rate as usize),
        layout,
    );
    transcript.next_digest();
    transcript.samples(layout.stack_log);
    transcript.next_scalar();
    let bus = verify_bus_balance(layout, &counts, &Placements::new(&counts, layout), &rows, transcript);
    let xi_powers = powers(transcript.sample(), n_xi_powers(&layout.tables));
    let (constraint_powers, form_powers) = xi_powers.split_at(xi_form_base(&layout.tables));
    let target = dot(form_powers, &bus.totals);
    let evaluations = table_sumcheck(
        &layout.tables,
        &counts,
        &bus.forms,
        constraint_powers,
        form_powers,
        &bus.point,
        target,
        transcript,
    );
    transcript.sample();
    let (point, values) = &evaluations[OP_KECCAK];
    let weights = eq_kernel(&transcript.samples(KECCAK_WORD_BITS));
    let (w_out, w_in) = (&weights[..OUTPUT_WORDS], &weights[KECCAK_INPUT_BASE..][..INPUT_WORDS]);
    let output = (output_weights(w_out), dot(w_out, &values[KECCAK_OUT..][..OUTPUT_WORDS]));
    let inputs = (w_in.to_vec(), dot(w_in, &values[KECCAK_INW..][..INPUT_WORDS]));
    (point.clone(), [output, inputs])
}

/// Records the reduction and the ring switch of `bytes` with the KECCAK height `hint` in `low..=high`, the instance
/// zero padded to `high`. Returns the circuit, its check of the witness, the opening point, the slices, the target and
/// the weight at a fixed stack point.
fn run(proof: &Proof, bytes: &[u8], low: usize, high: usize, hint: usize) -> (Circuit, Result<(), Violation>, Vec<E>) {
    let bytecode = program().bytecode();
    let shape = Shape::of(&proof.summary);
    let layout = shape.layout(bytecode).unwrap();
    let (values, circuit, witness) = record(|| {
        let input = public_words(&proof.public_input);
        let mut transcript = Transcript::new(bytes, bytecode.fiat_shamir_iv(), input);
        let (point, [output, inputs]) = keccak_inputs(&mut transcript, &layout, &shape);
        let instance = [point.clone(), vec![Val::ZERO; high - point.len()]].concat();
        let height = OneHot::new(low, high, hint);
        let keccak = KeccakShape {
            log_steps: high,
            ..layout.keccak
        };
        let (at, slices) = verify_keccak(
            &mut transcript,
            &height,
            keccak,
            &instance,
            (&output.0, output.1),
            (&inputs.0, inputs.1),
        );
        let (target, weight) = ring_switch(at.clone(), &slices, &mut transcript, &height);
        let x: Vec<Val> = (1..32).map(|k| Val::free(E::new(k, 3 * k, k << 40))).collect();
        let weight = weight(&x);
        [target, weight]
            .iter()
            .for_each(|value| value.limbs().iter().for_each(|word| word.public()));
        (at.iter().chain(&slices).chain([&target, &weight]))
            .map(|value| value.value())
            .collect()
    });
    let public: Vec<u64> = circuit.public.iter().map(|&cell| witness[cell as usize]).collect();
    let check = circuit.check(&witness, &public);
    (circuit, check, values)
}

/// Each range records one circuit for each height of it. The honest height satisfies it with the values of its own
/// class, the inactive step coordinates zero, and each other height fails. In the first layer and in the last
/// sumcheck, a changed message fails in the first round after the inactive ones (the class at the bottom) and in an
/// active round with a selector cell (the class at the top).
#[test]
fn the_reduction_follows_the_keccak_height() {
    let half = |k: u64| F192::new(k, k << 7, 0);
    let (bytes, _) = prove(program(), &[], [half(1), half(2)], 1).expect("the stock prover");
    let public_input = public_input_bytes(&[half(1), half(2)]);
    let summary = verify_execution(program().bytecode(), &public_input, &bytes).expect("an honest proof");
    let proof = Proof {
        public_input,
        bytes,
        summary,
    };
    let h = Shape::of(&proof.summary).table_log_heights[OP_KECCAK];
    let (_, check, own) = run(&proof, &proof.bytes, h, h, h);
    assert_eq!(check, Ok(()));
    for (low, high) in [(h, h + 2), (h - 1, h + 1), (h - 2, h)] {
        let padded = [&own[..h], &vec![E::ZERO; high - h], &own[h..]].concat();
        let circuits: Vec<Circuit> = (low..=high)
            .map(|hint| {
                let (circuit, check, values) = run(&proof, &proof.bytes, low, high, hint);
                assert_eq!(check.is_ok(), hint == h, "height {hint} in {low}..={high}: {check:?}");
                assert!(
                    hint != h || values == padded,
                    "the values of height {h} in {low}..={high}"
                );
                circuit
            })
            .collect();
        assert!(circuits.windows(2).all(|pair| pair[0] == pair[1]));
    }

    // The first layer reads the committed value and the product before its first sumcheck. The last sumcheck has
    // `h + 6` rounds before the slices. A round reads two scalars, a scalar takes 24 bytes and the root 32 bytes for
    // two positions.
    let keccak = &proof.summary.keccak_scalars;
    let layer_round = |round: usize| keccak.start + 1 + PRODUCT_BITS + 2 * round;
    let last_round = |round: usize| keccak.end - K_BITS - 2 * (h + 6 - round);
    for (position, error, low, high) in [
        (layer_round(h - 4), VerifierError::KeccakLayer, h, h + 2),
        (layer_round(h - 5), VerifierError::KeccakLayer, h - 2, h),
        (last_round(h), VerifierError::KeccakOpening, h, h + 2),
        (last_round(h - 1), VerifierError::KeccakOpening, h - 2, h),
    ] {
        let mut bytes = proof.bytes.clone();
        bytes[24 * position - 16] ^= 1;
        assert_eq!(
            verify_execution(program().bytecode(), &proof.public_input, &bytes).err(),
            Some(error)
        );
        assert!(
            run(&proof, &bytes, low, high, h).1.is_err(),
            "scalar {position} in {low}..={high}"
        );
    }
}
