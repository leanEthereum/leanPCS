// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Proofs that the circuit of a range must reject: one flipped byte in each region of an honest proof, the honest
//! proof in a range of another height class and the honest proof on another public input.

use leanvm_verifier::{Bytecode, E, Summary, VerifierError, derive_config, verify_execution};
use leanvm_verifier_circuit::builder::record;
use leanvm_verifier_circuit::transcript::Transcript;
use leanvm_verifier_circuit::whir::verify_whir;
use leanvm_verifier_circuit::{Range, Shape, public_words, walk};

pub struct Case {
    pub name: &'static str,
    pub range: Range,
    pub public_input: [u8; 32],
    pub proof: Vec<u8>,
    /// The error of the stock verifier, or `None` when it accepts a proof of another class.
    pub stock: Option<VerifierError>,
}

/// What the builder of the case's range reads from the case's proof: whether the cursors meet, whether its witness
/// satisfies the circuit, and the witness.
pub struct Verdict {
    #[allow(dead_code, reason = "only the replay tool reads it")]
    pub read: bool,
    pub satisfied: bool,
    #[allow(dead_code, reason = "only the replay tool reads it")]
    pub witness: Vec<u64>,
}

/// The cases of the honest `proof` of `bytecode` in `range` on `public_input`.
pub fn cases(bytecode: &Bytecode, range: &Range, public_input: [u8; 32], proof: &[u8], summary: &Summary) -> Vec<Case> {
    let shape = Shape::of(summary);
    let stack_log = shape.layout(bytecode).expect("the class").stack_log;
    let config = derive_config(stack_log, shape.log_inv_rate as usize).expect("the ladder");
    // The front cursor reads 24 bytes per scalar and 32 bytes per root, which the scalars record as two halves. The
    // final level reads its polynomial, its grind nonce and its sumcheck of two scalars per round after the last root.
    // The nonce follows the polynomial in the sponge, so a changed polynomial fails the grind first.
    let scalars = summary.read.scalars.len();
    let meet = 24 * scalars - 16 * config.folds.len();
    let mu = config.log_n - config.folds.iter().sum::<usize>();
    let scalar = |position: usize| meet - 24 * (scalars - position);
    let nonce = scalars - 2 * mu - 1;
    let back = &proof[meet..];
    let sibling = summary.read.openings[0]
        .iter()
        .flat_map(|path| &path.siblings)
        .find_map(|digest| back.windows(32).position(|w| w == digest))
        .expect("a sibling in the proof");
    let flipped = |name, at: usize, error| {
        let mut proof = proof.to_vec();
        proof[at] ^= 1;
        Case {
            name,
            range: range.clone(),
            public_input,
            proof,
            stock: Some(error),
        }
    };
    let mut other = shape.clone();
    other.table_log_heights[0] += 1;
    let other = Range {
        low: other.clone(),
        high: other,
        capacity: range.capacity,
    };
    let mut wrong_input = public_input;
    wrong_input[0] ^= 1;
    vec![
        flipped("sumcheck", scalar(scalars - 1), VerifierError::WhirTerminal),
        flipped("sibling", meet + sibling, VerifierError::MerkleRootMismatch),
        flipped("leaf", proof.len() - 1, VerifierError::MerkleRootMismatch),
        flipped("nonce", scalar(nonce), VerifierError::GrindingNonce),
        flipped("final", scalar(nonce - 1), VerifierError::GrindingNonce),
        Case {
            name: "class",
            range: other,
            public_input,
            proof: proof.to_vec(),
            stock: None,
        },
        Case {
            name: "input",
            range: range.clone(),
            public_input: wrong_input,
            proof: proof.to_vec(),
            stock: Some(verify_execution(bytecode, &wrong_input, proof).expect_err("a wrong public input")),
        },
    ]
}

/// Checks the stock verifier's verdict on `case` and returns the circuit's. The builder runs as `build` does, but keeps
/// the witness of a proof of another length or of a class outside the range. The public values are the input's words,
/// the bytecode point of the witness and the bytecode's value there.
pub fn verdict(bytecode: &Bytecode, case: &Case) -> Verdict {
    let stock = verify_execution(bytecode, &case.public_input, &case.proof);
    match (&stock, case.stock) {
        (Ok(summary), None) => assert!(!case.range.has(&Shape::of(summary)), "{}", case.name),
        (stock, expected) => assert_eq!(stock.as_ref().err(), expected.as_ref(), "{}", case.name),
    }
    let layout = case.range.layout(bytecode).expect("an admitted range");
    let (read, circuit, witness) = record(|| {
        let input = public_words(&case.public_input);
        let mut transcript = Transcript::new(&case.proof, bytecode.fiat_shamir_iv(), input);
        let opening = walk(&mut transcript, &layout, &case.range, input);
        verify_whir(&mut transcript, &opening);
        transcript.finish()
    });
    let own: Vec<u64> = circuit.public.iter().map(|&cell| witness[cell as usize]).collect();
    let point: Vec<E> = own[4..own.len() - 3]
        .as_chunks::<3>()
        .0
        .iter()
        .map(|l| E::new(l[0], l[1], l[2]))
        .collect();
    let value = bytecode.evaluate(&point).expect("a point of the bytecode's length");
    let public: Vec<u64> = (case.public_input.as_chunks::<8>().0)
        .iter()
        .map(|word| u64::from_be_bytes(*word))
        .chain(point.iter().chain([&value]).flat_map(|e| [e.c0, e.c1, e.c2]))
        .collect();
    Verdict {
        read: read.is_ok(),
        satisfied: circuit.check(&witness, &public).is_ok(),
        witness,
    }
}
