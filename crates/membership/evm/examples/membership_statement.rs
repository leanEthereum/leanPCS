// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One membership proof's leanPCS statement with the openings of its three claims, as a file for leanVM's aggregation
//! (`pcs_claim::lean_pcs::statement_file`, `mobile/aggregate`). The statement is what the PIOP contract returns on the
//! proof's input in EIP-8141's pure context.
//!
//! `cargo run --release -p evm --example membership_statement -- membership.pcs`

use evm::v5z::{contract, input, pcs_claims};
use evm_link::machine::Chain;
use quotient::circuit::{LOG_ROWS, membership, membership_inputs};
use quotient::statement::{DEPTH, Secret, key_of};
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove;
use quotient::v5z::verifier::open;
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::Address;

fn main() {
    let out = std::env::args().nth(1).expect("the file to write");
    let circuit = membership();
    let half = HalfCircuit::of(&circuit);
    let index = Index::new(&half);
    let commitment = index.commitment();
    let piop = Address::with_last_byte(0x5c);
    let mut chain = Chain::default();
    chain.install(piop, &contract(LOG_ROWS, &commitment).code);

    let mut rng = StdRng::seed_from_u64(0x5EC);
    let secret = Secret {
        x: std::array::from_fn(|_| rng.next_u64() as u8),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
        directions: 0x5A3C_96F0,
    };
    let statement = secret.statement_for(key_of(piop.0.0));
    let proved = prove(
        &half,
        &index,
        &commitment,
        &statement,
        &circuit.cells(&membership_inputs(&secret)),
    );
    let claims = pcs_claims(&commitment, &proved.commitments, &proved.claims);
    let data = input(&statement, &proved.proof).expect("a transcript");
    let returned: [u8; 40] = (chain.execute_pure(piop, &data, 30_000_000).output)
        .and_then(|o| o.try_into().ok())
        .expect("the contract returns a statement");
    let openings = open(proved.tables, &proved.claims, &index);
    let opened: Vec<_> = claims.into_iter().zip(openings.0).collect();
    std::fs::write(&out, pcs_claim::lean_pcs::statement_file(&returned, &opened)).expect("written");
    let hex: String = returned.iter().map(|b| format!("{b:02x}")).collect();
    println!("{out}: membership, 3 claims, statement {hex}");
}
