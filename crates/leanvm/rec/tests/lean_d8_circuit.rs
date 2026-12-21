// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! D8t's Keccak-256 sponge (`circuit::keccak8`, rows of 8) as a vector of `formal/RecCircuit`'s differential runner
//! (`RecCircuitTest/D8Run.lean`, `dump`): the sponge of `n` message bits (every third a fresh constant, then a one and a
//! zero, as the runner builds them), `lanes` lanes read, finished, in the runner's circuit format. The Lean's transcription
//! of `D8::permute` and the sponge (`RecCircuit/D8Build.lean`) must print the same circuit, `σ`'s hash included.
//!
//! `LEAN_CIRCUIT_OUT=dir cargo test --release -p leanvm_rec --test lean_d8_circuit -- --ignored --nocapture`

mod support;

use leanvm_rec::circuit::keccak::{Bit, Sponge};
use leanvm_rec::circuit::layout::Builder;
use leanvm_rec::circuit::spec::Circuit;
use leanvm_statement::field::K;

fn sponge_circuit(n: usize, lanes: usize) -> Circuit {
    let mut b = Builder::new(3);
    let mut sponge = Sponge::new(&mut b);
    let mut msg = Vec::new();
    for i in 0..n {
        msg.push(match i % 3 {
            0 => Bit::V(sponge.constants.fresh(&mut b, K(if i % 2 == 0 { 1 } else { 0 }))),
            1 => Bit::One,
            _ => Bit::Zero,
        });
    }
    let _ = sponge.keccak256_lanes(&mut b, &msg, lanes);
    sponge.close_fused(&mut b);
    b.finish().circuit
}

#[test]
#[ignore]
fn d8_sponge_circuits() {
    let dir = std::env::var("LEAN_CIRCUIT_OUT").ok();
    for &(n, lanes) in &[(256usize, 4usize), (1096, 4), (2304, 17)] {
        let text = support::circuit_text(&sponge_circuit(n, lanes), true);
        println!("sponge {n} bits, {lanes} lanes: {} bytes of circuit text", text.len());
        if let Some(dir) = &dir {
            std::fs::create_dir_all(dir).unwrap();
            std::fs::write(format!("{dir}/d8_sponge_{n}_{lanes}.circuit"), text).unwrap();
        }
    }
}
