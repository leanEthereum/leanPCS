// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A guest from a zkDSL program, prepared by `examples/zkdsl_guest.rs`, goes through U, M, π2 and the frame in both
//! row forms.

mod support;
#[allow(dead_code)]
#[path = "../examples/zkdsl_guest.rs"]
mod zkdsl_guest;

use std::path::Path;

use lean_vm_core::cpu;
use leanvm_rec::circuit::compile::{LOG_WIDTH, S32_LOG_WIDTH};
use leanvm_rec::pipeline::{CAPACITY, Guest, Options, Pipeline};
use leanvm_verifier::E;
use pcs_claim::lean_pcs::{block_proves, pcs_statement};
use primitives::hash::hash_pair;
use zkdsl_compiler::word_literal;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

/// A chain of `n` Keccak compressions that publishes its last digest, prepared at the rate 1/2, with that digest and
/// its two public input words.
fn keccak_chain(n: usize) -> (Guest, [u8; 32], [E; 2]) {
    let mut digest = [0; 32];
    (digest[0], digest[16]) = (5, 7);
    let mut source = String::from("def main():\n    h0 = StackBuf(2)\n    h0[0] = 5\n    h0[1] = 7\n");
    for i in 0..n {
        source += &format!("    h{} = StackBuf(2)\n    keccak(h{i}, h{i}, h{})\n", i + 1, i + 1);
        digest = hash_pair(&digest, &digest);
    }
    source += &format!("    p = 1\n    p[1] = h{n}[0]\n    p[GEN] = h{n}[1]\n    return\n");
    let words: Vec<u64> = digest
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&chunk| u64::from_le_bytes(chunk))
        .collect();
    let input = [E::new(words[0], words[1], 0), E::new(words[2], words[3], 0)];
    let [low, high] = input.map(word_literal);
    let prepared = zkdsl_guest::prepare(&format!("# public_input: {low}, {high}\n{source}"), 1).expect("prepared");
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("keccak_chain.guest");
    std::fs::write(&file, prepared).expect("written");
    (Guest::load(&file).expect("a prepared guest"), digest, input)
}

/// Rows of 8 prove U in the pipeline, rows of 32 take a U of the stock prover. A changed U or a U for another public
/// input is refused.
#[test]
fn zkdsl_guest_through_the_chain() {
    support::deep(|| {
        parallel::init();
        let (guest, public, input) = keccak_chain(4);
        for log_width in [LOG_WIDTH, S32_LOG_WIDTH] {
            let options = Options {
                log_width,
                fast: false,
                files: false,
            };
            let pipeline = Pipeline::new(&guest.program, CAPACITY, options).expect("the deployment");
            let pass = if log_width == LOG_WIDTH {
                pipeline
                    .prove(&guest, false, &|_| {})
                    .expect("a run within the capacity")
            } else {
                let (u, _) = cpu::prove(&guest.program, &[], input.map(cpu::from_scalar), 1).expect("U");
                let mut changed = u.clone();
                changed[u.len() / 2] ^= 1;
                let mut other = public;
                other[0] ^= 1;
                for (public, u) in [(public, changed), (other, u.clone())] {
                    assert!(
                        pipeline.prove_from_stock(public, u, false, &|_| {}).is_err(),
                        "a refused U"
                    );
                }
                pipeline
                    .prove_from_stock(public, u, false, &|_| {})
                    .expect("an accepted U")
            };
            assert_eq!(pipeline.verify_openings(&pass), Ok(()));
            let opened = pipeline.opened(&pass);
            let statement = pcs_statement(&opened.iter().map(|(claim, _)| claim.clone()).collect::<Vec<_>>());
            assert!(block_proves(&statement, &opened));
            assert_eq!(pipeline.contract_statement(&pass), Some(statement));
            assert!(pipeline.frame(&pass).1, "the frame");
        }
    });
}
