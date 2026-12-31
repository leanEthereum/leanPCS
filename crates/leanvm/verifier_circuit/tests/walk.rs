// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Stock proofs exercise the walk and the full opening. Proofs in one height class share one circuit.

#[path = "support/program.rs"]
mod guest;
use guest::program;
use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_middle::circuit::{Circuit, Violation};
use leanvm_verifier::keccak::PRODUCT_BITS;
use leanvm_verifier::layout::{K_BITS, OP_JUMP, table_log_heights};
use leanvm_verifier::{Bytecode, MAX_STACKED_LOG, Summary, VerifierError, derive_config, verify_execution};
use leanvm_verifier_circuit::builder::{Val, Word, record};
use leanvm_verifier_circuit::bus::verify_bus_balance;
use leanvm_verifier_circuit::class::{Counts, OneHot};
use leanvm_verifier_circuit::multilinear::Placements;
use leanvm_verifier_circuit::transcript::Transcript;
use leanvm_verifier_circuit::{Range, Shape, build, public_words, walk};
use primitives::field::F192;

struct Proof {
    bytecode: &'static Bytecode,
    public_input: [u8; 32],
    bytes: Vec<u8>,
    summary: Summary,
}

impl Proof {
    fn new(bytecode: &'static Bytecode, public_input: [u8; 32], bytes: Vec<u8>) -> Self {
        let summary = verify_execution(bytecode, &public_input, &bytes).expect("an honest proof");
        Self {
            bytecode,
            public_input,
            bytes,
            summary,
        }
    }

    /// The range of the proof's class alone.
    fn range(&self) -> Range {
        let shape = Shape::of(&self.summary);
        Range {
            low: shape.clone(),
            high: shape,
            capacity: MAX_STACKED_LOG,
        }
    }
}

/// The stock prover's proof on the public input of `seed`.
fn proof(seed: u64) -> Proof {
    let half = |k: u64| F192::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ k, k << 7 | seed, 0);
    let public_input = [half(1), half(2)];
    let (bytes, _) = prove(program(), &[], public_input, 1).expect("the stock prover");
    Proof::new(program().bytecode(), public_input_bytes(&public_input), bytes)
}

/// Records the walk at the class of `proof` and reads its public values from the resulting witness.
fn walk_circuit(proof: &Proof, public_input: &[u8; 32], bytes: &[u8]) -> (Circuit, Vec<u64>, Vec<u64>) {
    let bytecode = proof.bytecode;
    let range = proof.range();
    let layout = range.layout(bytecode).unwrap();
    let ((), circuit, witness) = record(|| {
        let input = public_words(public_input);
        let mut transcript = Transcript::new(bytes, bytecode.fiat_shamir_iv(), input);
        let opening = walk(&mut transcript, &layout, &range, input);
        opening.target.limbs().iter().for_each(|word| word.public());
    });
    let public = witness_public(&circuit, &witness);
    (circuit, witness, public)
}

/// The stock verifier supplies the big-endian input words, the bytecode point and the value there.
fn public_values(proof: &Proof, public_input: &[u8; 32]) -> Vec<u64> {
    let point = &proof.summary.bytecode_point;
    let value = proof.bytecode.evaluate(point).unwrap();
    let words = public_input
        .as_chunks::<8>()
        .0
        .iter()
        .map(|chunk| u64::from_be_bytes(*chunk));
    words
        .chain(point.iter().chain([&value]).flat_map(|e| [e.c0, e.c1, e.c2]))
        .collect()
}

fn witness_public(circuit: &Circuit, witness: &[u64]) -> Vec<u64> {
    circuit.public.iter().map(|&cell| witness[cell as usize]).collect()
}

#[test]
fn honest_proofs_satisfy_one_circuit() {
    let (first, second) = (proof(1), proof(2));
    assert_eq!(Shape::of(&first.summary), Shape::of(&second.summary));
    assert_ne!(first.bytes, second.bytes);
    let checked = |proof: &Proof| {
        let (circuit, witness, mut public) = walk_circuit(proof, &proof.public_input, &proof.bytes);
        assert_eq!(public[..public.len() - 3], public_values(proof, &proof.public_input));
        assert_eq!(circuit.check(&witness, &public), Ok(()));
        let bytecode_value = public.len() - 6;
        public[bytecode_value] ^= 1;
        assert_eq!(circuit.check(&witness, &public), Err(Violation::Public(bytecode_value)));
        circuit
    };
    let circuit = checked(&first);
    assert_eq!(circuit, checked(&second));
    println!("walk: {}", counts(&circuit));
}

/// The Keccak-f calls, the gates by kind (an addition `a + c`, a product by a constant, a product of two cells, with
/// an addend or not), the shuffle records, the cells and the pins.
fn counts(circuit: &Circuit) -> String {
    let constant = |word: u64| circuit.constants.iter().find(|&&(_, w)| w == word).unwrap().0;
    let (zero, one) = (constant(0), constant(1));
    let is_constant = |cell| circuit.constants.iter().any(|&(c, _)| c == cell);
    let mut kinds = [0usize; 5];
    for gate in &circuit.gates {
        let addend = usize::from(gate.c != [zero; 3]);
        kinds[match () {
            _ if gate.b == [one, zero, zero] => 0,
            _ if gate.b.iter().all(|&cell| is_constant(cell)) => 1 + addend,
            _ => 3 + addend,
        }] += 1;
    }
    let records: usize = circuit.shuffles.iter().map(|shuffle| shuffle.to.len()).sum();
    format!(
        "{} Keccak-f, {} gates (add {}, scale {} and with addend {}, product {} and with addend {}), {} shuffle \
         records, {} cells, {} pins ({} constants, {} public)",
        circuit.permutations.len(),
        circuit.gates.len(),
        kinds[0],
        kinds[1],
        kinds[2],
        kinds[3],
        kinds[4],
        records,
        circuit.cells,
        circuit.constants.len() + circuit.public.len(),
        circuit.constants.len(),
        circuit.public.len()
    )
}

/// The proof supplies a witness for the full circuit. The circuit of the range alone is the same, and its recorded
/// cells give the same witness. Adding or removing a byte where the cursors meet fails.
#[test]
fn build_takes_the_whole_proof() {
    let proof = proof(1);
    let range = proof.range();
    let (circuit, witness) = build(proof.bytecode, &range, &proof.public_input, &proof.bytes).unwrap();
    assert_eq!(
        circuit.check(&witness, &public_values(&proof, &proof.public_input)),
        Ok(())
    );
    let (alone, cells) = leanvm_verifier_circuit::circuit(proof.bytecode, &range).unwrap();
    assert_eq!(alone, circuit);
    assert_eq!(
        leanvm_verifier_circuit::witness(proof.bytecode, &range, &proof.public_input, &proof.bytes, &cells),
        Ok(witness)
    );
    println!("build: {}", counts(&circuit));
    // The front cursor reads 24 bytes per scalar and 32 bytes per root. Each root occupies two positions in the scalar
    // trace. The initial commitment and each nonterminal level supply one root.
    let levels = derive_config(range.layout(proof.bytecode).unwrap().stack_log, 1)
        .unwrap()
        .folds
        .len();
    let meet = 24 * proof.summary.read.scalars.len() - 16 * levels;
    let shorter = [&proof.bytes[..meet - 1], &proof.bytes[meet..]].concat();
    let longer = [&proof.bytes[..meet], &[0], &proof.bytes[meet..]].concat();
    for (bytes, error) in [
        (shorter, VerifierError::ProofExhausted),
        (longer, VerifierError::ProofNotConsumed),
    ] {
        assert_eq!(
            verify_execution(proof.bytecode, &proof.public_input, &bytes).err(),
            Some(error)
        );
        assert_eq!(
            build(proof.bytecode, &range, &proof.public_input, &bytes).err(),
            Some(error)
        );
    }
}

/// Each case changes a proof field, checks the stock verifier's error and checks the circuit against the resulting
/// witness's own public values.
#[test]
fn tampers_break_the_circuit() {
    let proof = proof(1);
    let bytecode = proof.bytecode;
    let upstream = |public_input: &[u8; 32], bytes: &[u8]| verify_execution(bytecode, public_input, bytes).map(drop);
    let rejects = |public_input: &[u8; 32], bytes: &[u8]| {
        let (circuit, witness, public) = walk_circuit(&proof, public_input, bytes);
        circuit.check(&witness, &public).is_err()
    };
    let stream = &proof.summary.read.scalars;
    // The commitment's root is the stream's scalars 8 and 9, and 32 bytes of the proof.
    let byte = |position: usize| 24 * position - if position >= 10 { 16 } else { 0 };
    let with_limb = |position: usize, limb: usize, word: u64| {
        let mut bytes = proof.bytes.clone();
        let at = byte(position) + 8 * limb;
        bytes[at..at + 8].copy_from_slice(&word.to_le_bytes());
        bytes
    };

    let sizes = [
        (0, 2, 1, VerifierError::AnnouncedHighLimb),
        (7, 0, 0, VerifierError::PcsInverseRate),
        (1, 0, 1 << 31, VerifierError::AnnouncedTableSizes),
        (0, 0, 30, VerifierError::CommittedSize),
    ];
    for (position, limb, word, error) in sizes {
        let bytes = with_limb(position, limb, word);
        assert_eq!(upstream(&proof.public_input, &bytes), Err(error));
        assert!(rejects(&proof.public_input, &bytes), "{error}");
    }

    let shape = Shape::of(&proof.summary);
    let keccak_shape = shape.layout(bytecode).unwrap().keccak;
    let keccak = proof.summary.keccak_scalars.clone();
    let round = 2;
    let opening = round * (keccak_shape.log_steps + keccak_shape.slot_bits()) + K_BITS;
    let value = bytecode.evaluate(&proof.summary.bytecode_point).unwrap();
    let bytecode_value = stream.iter().position(|&s| s == value).unwrap();
    let cases = [
        (13, VerifierError::GkrLayer(0)),
        (bytecode_value - 4 * round - 1, VerifierError::BytecodeShare),
        (bytecode_value, VerifierError::BytecodeShare),
        (keccak.start - 1, VerifierError::TableSumcheckTerminal),
        (keccak.start + PRODUCT_BITS, VerifierError::KeccakProduct),
        (keccak.end - opening - 1, VerifierError::KeccakLayer),
        (keccak.end - K_BITS, VerifierError::KeccakOpening),
        (keccak.end - 1, VerifierError::KeccakOpening),
    ];
    let same = |found: VerifierError, error: VerifierError| match (found, error) {
        (VerifierError::GkrLayer(_), VerifierError::GkrLayer(_)) => true,
        _ => found == error,
    };
    for (position, error) in cases {
        let found = (1..=64u64).find_map(|delta| {
            let top = u64::from_le_bytes(proof.bytes[byte(position) + 16..][..8].try_into().unwrap());
            let bytes = with_limb(position, 2, top ^ delta);
            let found = upstream(&proof.public_input, &bytes).err()?;
            same(found, error).then_some(bytes)
        });
        let bytes = found.unwrap_or_else(|| panic!("no tamper of scalar {position} fails with {error}"));
        assert!(rejects(&proof.public_input, &bytes), "{error} at scalar {position}");
    }

    // Zero GKR messages satisfy every product identity, including those above the zero count.
    let mut zero_bus = proof.bytes.clone();
    zero_bus[byte(11)..].fill(0);
    assert_eq!(
        upstream(&proof.public_input, &zero_bus),
        Err(VerifierError::BusCountZero)
    );
    let layout = shape.layout(bytecode).unwrap();
    let (_, circuit, witness) = record(|| {
        let mut transcript = Transcript::new(&zero_bus[byte(11)..], bytecode.fiat_shamir_iv(), [Word::free(0); 4]);
        let rows: Vec<_> = layout
            .table_log_heights
            .iter()
            .map(|h| vec![Val::ZERO; h + 1])
            .collect();
        let size = |value: usize| OneHot::new(value, value, value);
        let heights = layout.table_log_heights.iter().map(|&height| size(height)).collect();
        let counts = Counts::new(
            size(layout.log_memory),
            heights,
            size(shape.log_inv_rate as usize),
            &layout,
        );
        let placements = Placements::new(&counts, &layout);
        verify_bus_balance(&layout, &counts, &placements, &rows, &mut transcript);
    });
    assert!(matches!(circuit.check(&witness, &[]), Err(Violation::Gate(_))));

    let mut other = proof.public_input;
    other[0] ^= 1;
    assert!(upstream(&other, &proof.bytes).is_err());
    assert!(rejects(&other, &proof.bytes));

    wrong_counts_break_the_circuit(&proof);
}

/// Both a wrong JUMP count inside the height class and a count above the class break the full circuit.
fn wrong_counts_break_the_circuit(proof: &Proof) {
    let shape = Shape::of(&proof.summary);
    let count = proof.summary.table_rows[OP_JUMP];
    for (wrong, inside) in [(count ^ 1, true), ((1 << shape.table_log_heights[OP_JUMP]) + 1, false)] {
        let mut rows = proof.summary.table_rows.clone();
        rows[OP_JUMP] = wrong;
        assert_eq!(table_log_heights(&rows) == shape.table_log_heights, inside);
        let mut bytes = proof.bytes.clone();
        bytes[24 * (1 + OP_JUMP)..][..8].copy_from_slice(&wrong.to_le_bytes());
        assert!(verify_execution(proof.bytecode, &proof.public_input, &bytes).is_err());
        assert!(has_no_witness(&proof.range(), proof, &bytes));
    }
}

/// A wrong length or an unsatisfied internal constraint rejects the bytes in this range.
fn has_no_witness(range: &Range, proof: &Proof, bytes: &[u8]) -> bool {
    build(proof.bytecode, range, &proof.public_input, bytes).map_or(true, |(circuit, witness)| {
        circuit.check(&witness, &witness_public(&circuit, &witness)).is_err()
    })
}
