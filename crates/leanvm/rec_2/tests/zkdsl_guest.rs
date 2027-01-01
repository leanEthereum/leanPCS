// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A guest from a zkDSL program, prepared by `examples/zkdsl_guest.rs`, goes through U, π1, π2 and the frame in both
//! row forms.

mod support;
#[allow(dead_code)]
#[path = "../examples/zkdsl_guest.rs"]
mod zkdsl_guest;

use std::path::Path;
use std::{fs, io};

use lean_vm_core::cpu;
use leanvm_rec_2::circuit::compile::{LOG_WIDTH, S32_LOG_WIDTH};
use leanvm_rec_2::pipeline::{CAPACITY, Guest, Options, Pipeline};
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

/// The prepared guest of `keccak_chain` with the token `offset` places after the first `after` replaced by `token`,
/// loaded from a file.
fn edited(after: &str, offset: usize, token: &str) -> io::Result<Guest> {
    let text = fs::read_to_string(Path::new(env!("CARGO_TARGET_TMPDIR")).join("keccak_chain.guest"))?;
    let mut tokens: Vec<&str> = text.split_ascii_whitespace().collect();
    let at = tokens.iter().position(|&t| t == after).expect("the token") + offset;
    tokens[at] = token;
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("edited.guest");
    fs::write(&file, tokens.join(" "))?;
    Guest::load(&file)
}

/// Rows of 8 prove U in the pipeline, rows of 32 take a U of the stock prover. A changed U, a U for another public
/// input, a guest of another program or class and a malformed guest file are refused.
#[test]
fn zkdsl_guest_through_the_chain() {
    support::deep(|| {
        parallel::init();
        let (other_program, _, _) = keccak_chain(3);
        let (guest, public, input) = keccak_chain(4);
        // Another version, a rate that is no number, a top limb in the public input, another section and an unknown
        // instruction.
        let refused = [
            ("leanvm-guest", 1, "2"),
            ("class", 1, "x"),
            ("input", 3, "1"),
            ("ops", 0, "opx"),
            ("ops", 2, "q"),
        ];
        for (after, offset, token) in refused {
            assert!(
                edited(after, offset, token).is_err(),
                "{token} at {offset} after {after}"
            );
        }
        let log_memory = guest.class().log_memory + 1;
        let other_class = edited("class", 2, &log_memory.to_string()).expect("a guest file");
        for log_width in [LOG_WIDTH, S32_LOG_WIDTH] {
            let options = Options {
                log_width,
                fast: false,
                files: false,
            };
            let pipeline = Pipeline::new(&guest.program, CAPACITY, options).expect("the deployment");
            let pass = if log_width == LOG_WIDTH {
                for other in [&other_program, &other_class] {
                    assert!(pipeline.prove_stock(other).is_err(), "a refused guest");
                }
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
