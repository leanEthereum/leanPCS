// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The ML-DSA-87 proof frame's gas: membership's PIOP contract in its plain variant (`evm::v5z::contract_with`) for
//! this circuit's index at `2^23` rows, on the tests' EVM (EIP-8563's `KECCAKF1600`, `FIELD_MUL` at 10, a mock
//! `LEANPCS_VERIFIER` in EIP-8141's pure context), run on a real proof of OpenSSL's signature; the frame accepted, its
//! statement the Rust verifier's.
//!
//! `cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture`

use evm::v5z::{TRANSCRIPT_LEN, contract_with, frame, statement as pcs_statement};
use evm_link::frame::{COLD_ACCOUNT_ACCESS, proof_frame_gas};
use evm_link::machine::Chain;
use mldsa_circuit::circuit::{build, setup, statement};
use mldsa_circuit::gadgets::cells;
use mldsa_circuit::vectors::openssl;
use quotient::statement::{TEST_PIOP, key_of};
use quotient::v5z::Variant;
use quotient::v5z::prover::prove_plain;
use quotient::v5z::verifier::verify_with;
use revm::primitives::Address;

/// What a proof frame costs (`bench.sh` reads its line `BENCH mldsa`).
#[test]
#[ignore = "a report: the frame's gas (bench.sh)"]
fn gas_report() {
    let (key, mu, [w, _]) = openssl();
    let (mut circuit, g) = build(&key, &w);
    let cells = cells(&circuit, g.vals);
    let (half, index, commitment) = setup(&mut circuit);
    let st = statement(&mu, key_of(TEST_PIOP));
    let proved = prove_plain(&half, &index, &commitment, &st, cells);
    let (commitments, claims) =
        verify_with(Variant::Plain, &commitment, &st, &proved.proof, half.log_rows).expect("accepts");
    let pcs = pcs_statement(&commitment, &commitments, &claims);
    let data = frame(&st, &proved.proof, &pcs).unwrap();

    let code = contract_with(Variant::Plain, half.log_rows, &commitment);
    assert!(code.code.len() <= 24_576, "EIP-170");
    let mut chain = Chain::default();
    chain.install(Address::new(TEST_PIOP), &code.code);
    let execution = chain.proof_frame_execution(&data).expect("a frame");
    assert!(
        chain.leanpcs_verifier(&data, execution).accepted,
        "the frame is accepted"
    );
    let mut bad = data.clone();
    bad[200] ^= 1;
    assert!(
        !chain.leanpcs_verifier(&bad, 1_000_000).accepted,
        "a flipped byte is rejected"
    );
    let gas = proof_frame_gas(&data, execution);
    let piop = execution - COLD_ACCOUNT_ACCESS;
    println!("frame      : {} bytes", data.len());
    println!("PIOP       : {piop} (execution in the pure context)");
    println!(
        "code       : {} bytes; FIELD_MUL {}; KECCAKF1600 {}",
        code.code.len(),
        code.field_muls,
        code.permutations
    );
    println!("standard   : {}", gas.standard);
    println!("floor      : {}", gas.floor);
    println!("gas        : {}", gas.total);
    println!(
        "BENCH mldsa calldata={TRANSCRIPT_LEN} piop={piop} claims=3 total={}",
        gas.total
    );
}
