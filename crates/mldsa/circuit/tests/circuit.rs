// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The ML-DSA-87 circuit (`mldsa_circuit::circuit`) on OpenSSL's key and signatures: it fits its rows, every gate and
//! every copy holds on both signatures' cells (the circuit built with one takes the other's witness: its rows do not
//! depend on the witness), its wiring meets the pole condition (`Index::new` asserts it), and a plain proof
//! (`quotient::v5z::prover::prove_plain`) of the first verifies with its openings, while under another `μ` or with a
//! changed value its claims' openings fail.

use mldsa_circuit::circuit::{build, setup, statement, witness_cells};
use mldsa_circuit::gadgets::cells;
use mldsa_circuit::vectors::openssl;
use primitives::field::{F64, F192};
use quotient::circuit::Circuit;
use quotient::statement::{TEST_PIOP, key_of};
use quotient::v5z::Variant;
use quotient::v5z::prover::prove_plain;
use quotient::v5z::verifier::{open_plain, verify_openings_with, verify_with};

fn assert_satisfied(circuit: &Circuit, cells: &[F64]) {
    let n = circuit.rows.len();
    let gate = |r: usize| cells[4 * r + 1] + cells[4 * r + 2] + cells[4 * r] * cells[4 * r + 2];
    assert_eq!((0..n).find(|&r| gate(r) != cells[4 * r + 3]), None, "a gate fails");
    assert_eq!(
        (0..4 * n).find(|&i| cells[circuit.sigma[i] as usize] != cells[i]),
        None,
        "a copy fails"
    );
}

#[test]
fn circuit_and_plain_proof() {
    let (key, mu, [w0, w1]) = openssl();
    let (mut circuit, g) = build(&key, &w0);
    println!("rows used: {} of {}", circuit.used_rows, 1usize << circuit.log_rows);
    for (name, rows) in &g.sections {
        println!("  {name:<28} {rows:>9}");
    }
    let cells0 = cells(&circuit, g.vals);
    assert_satisfied(&circuit, &cells0);
    let cells1 = witness_cells(&circuit, &key, &w1);
    assert_satisfied(&circuit, &cells1);
    assert_ne!(cells0, cells1);
    drop(cells1);

    let (half, index, commitment) = setup(&mut circuit);
    let (plain, rows) = (Variant::Plain, half.log_rows);
    let st = statement(&mu, key_of(TEST_PIOP));
    let proved = prove_plain(&half, &index, &commitment, &st, cells0);
    let openings = open_plain(proved.tables, &proved.claims, &index);
    let (commitments, claims) = verify_with(plain, &commitment, &st, &proved.proof, rows).expect("accepts");
    assert_eq!((&commitments, &claims), (&proved.commitments, &proved.claims));
    verify_openings_with(plain, rows, &commitment, &commitments, &claims, &openings).expect("openings hold");

    let mut other = mu;
    other[0] ^= 1;
    let st2 = statement(&other, key_of(TEST_PIOP));
    let (c2, claims2) = verify_with(plain, &commitment, &st2, &proved.proof, rows).expect("a stream");
    assert!(
        verify_openings_with(plain, rows, &commitment, &c2, &claims2, &openings).is_err(),
        "another μ"
    );
    let mut proof = proved.proof.clone();
    proof.stream[8] += F192::ONE;
    let (c3, claims3) = verify_with(plain, &commitment, &st, &proof, rows).expect("a stream");
    assert!(
        verify_openings_with(plain, rows, &commitment, &c3, &claims3, &openings).is_err(),
        "a changed value"
    );
}
