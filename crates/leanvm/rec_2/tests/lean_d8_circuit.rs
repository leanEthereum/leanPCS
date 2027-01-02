// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The circuit's sponges (`circuit::keccak`): SHAKE256's (`Sponge::shake256_lanes`, padding `0x1F`) and the chain's
//! (`Sponge::chain_lanes`, the domain byte `0x02`), on D8t's Keccak-f (`keccak8`, rows of 8) and S32's (`keccak32`,
//! rows of 32), as vectors of `formal/`'s `pi2-circuit-diff` runner (`formal/Proofs/all/Test/Pi2CircuitDiff.lean`,
//! `sponge`): the sponge of `n` message bits (every third a fresh constant, then a one and a zero, as the runner builds
//! them), `lanes` lanes read, finished, as `support::circuit_text`: SHAKE256 at 32, 135, 136, 137 and 288 bytes
//! (`sponge_<W>_<n>_<lanes>.circuit`), the chain at 135 bytes (its padding the one byte `0x82`), 136 and 272 (a block
//! of padding alone) (`chain_<W>_<n>_<lanes>.circuit`). The Lean compiler's sponges must print the same circuits.
//!
//! `LEAN_CIRCUIT_OUT=dir cargo test --release -p leanvm_rec_2 --test lean_d8_circuit -- --ignored --nocapture`

mod support;

use leanvm_rec_2::circuit::keccak::{Bit, Sponge};
use leanvm_rec_2::circuit::layout::Builder;
use leanvm_rec_2::circuit::spec::Circuit;
use leanvm_statement::field::K;

fn sponge_circuit(log_width: u8, n: usize, lanes: usize, chain: bool) -> Circuit {
    let mut b = Builder::new(log_width);
    let mut sponge = Sponge::new(&mut b);
    let mut msg = Vec::new();
    for i in 0..n {
        msg.push(match i % 3 {
            0 => Bit::V(sponge.constants.fresh(&mut b, K(if i % 2 == 0 { 1 } else { 0 }))),
            1 => Bit::One,
            _ => Bit::Zero,
        });
    }
    let _ = if chain {
        sponge.chain_lanes(&mut b, &msg, lanes)
    } else {
        sponge.shake256_lanes(&mut b, &msg, lanes)
    };
    sponge.close_fused(&mut b);
    b.finish().circuit
}

#[test]
#[ignore]
fn sponge_circuits() {
    let dir = std::env::var("LEAN_CIRCUIT_OUT").ok();
    for log_width in [3u8, 5] {
        let shake = [(256usize, 5usize), (1080, 5), (1088, 5), (1096, 5), (2304, 17)].map(|c| ("sponge", c));
        let chain = [(1080, 5), (1088, 5), (2176, 17)].map(|c| ("chain", c));
        for (kind, (n, lanes)) in shake.into_iter().chain(chain) {
            let text = support::circuit_text(&sponge_circuit(log_width, n, lanes, kind == "chain"));
            let (rows, len) = (1 << log_width, text.len());
            println!("rows of {rows}: {kind} {n} bits, {lanes} lanes: {len} bytes of circuit text");
            if let Some(dir) = &dir {
                std::fs::create_dir_all(dir).unwrap();
                std::fs::write(format!("{dir}/{kind}_{}_{n}_{lanes}.circuit", 1 << log_width), text).unwrap();
            }
        }
    }
}
