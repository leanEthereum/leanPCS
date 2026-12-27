// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One ML-DSA-87 proof's leanPCS statement with the openings of its three claims, as a file for leanVM's aggregation
//! (`pcs_claim::lean_pcs::statement_file`, `mobile/aggregate`), as `crates/membership/evm/examples/
//! membership_statement.rs` does for membership. The statement is what the PIOP contract returns on the proof's input
//! in EIP-8141's pure context.
//!
//! `cargo run --release -p mldsa_circuit --example mldsa_statement -- mldsa.pcs`

use evm::v5z::{contract_with, input, pcs_claims};
use evm_link::machine::Chain;
use mldsa_circuit::circuit::{build, setup, statement};
use mldsa_circuit::gadgets::cells;
use mldsa_circuit::vectors::{hex, openssl};
use quotient::statement::{TEST_PIOP, key_of};
use quotient::v5z::Variant;
use quotient::v5z::prover::prove_plain;
use quotient::v5z::verifier::open_plain;
use revm::primitives::Address;

fn main() {
    let out = std::env::args().nth(1).expect("the file to write");
    let (key, mu, [w, _]) = openssl();
    let (mut circuit, g) = build(&key, &w);
    let cells = cells(&circuit, g.vals);
    let (half, index, commitment) = setup(&mut circuit);
    let piop = Address::new(TEST_PIOP);
    let mut chain = Chain::default();
    chain.install(piop, &contract_with(Variant::Plain, half.log_rows, &commitment).code);

    let st = statement(&mu, key_of(piop.0.0));
    let proved = prove_plain(&half, &index, &commitment, &st, cells);
    let claims = pcs_claims(&commitment, &proved.commitments, &proved.claims);
    let data = input(&st, &proved.proof).expect("a transcript");
    let returned: [u8; 40] = (chain.execute_pure(piop, &data, 30_000_000).output)
        .and_then(|o| o.try_into().ok())
        .expect("the contract returns a statement");
    let openings = open_plain(proved.tables, &proved.claims, &index);
    let opened: Vec<_> = claims.into_iter().zip(openings.0).collect();
    std::fs::write(&out, pcs_claim::lean_pcs::statement_file(&returned, &opened)).expect("written");
    println!("{out}: ML-DSA-87, 3 claims, statement {}", hex(&returned));
}
