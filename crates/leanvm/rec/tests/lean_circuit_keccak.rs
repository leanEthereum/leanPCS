// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The vectors of `formal/`'s `pi2-circuit-diff` runner (`formal/Proofs/all/Test/Pi2CircuitDiff.lean`): π1-rec4's
//! recordings of the committed real proofs (`keccak8_rec4`, 8 signatures; `keccak128_rec4`, the reference's 128), each
//! with its own shape and setup commitment as `tests/pi2_real.rs` records them, as text (`<vector>.graph`: the nodes,
//! checks, kernels, the claims' words, the roots' offsets, the stream's length, π1's contract IV and the claims the
//! circuit may hash, `compile::HASHED_CLAIMS`), and the circuits the Rust compiler makes of them (`compile::pi2`) in
//! D8t's rows of 8 and S32's of 32 (`<vector>_d8t.circuit`, `<vector>_s32.circuit`: `support::circuit_text`, `σ` by
//! its Keccak-256 and the PIOP circuit's digest included). The Lean compiler must print the same circuits.
//!
//! `LEAN_CIRCUIT_OUT=dir cargo test --release -p leanvm_rec --test lean_circuit_keccak -- --ignored --nocapture`

mod support;

use std::fmt::Write;

use support::{circuit_text, deep, hex, word_hex};

#[path = "../../univariate/tests/vectors/mod.rs"]
#[allow(dead_code)]
mod vectors;

use leanvm_rec::circuit::compile::{HASHED_CLAIMS, Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::Word;
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::{Recorded, calls, record_verifier_with};

fn node_line(node: &Node) -> String {
    match *node {
        Node::Const([a, b, c]) => format!("C {a} {b} {c}"),
        Node::Statement(k) => format!("S {k}"),
        Node::Input { offset, len } => format!("I {offset} {len}"),
        Node::Add(a, b) => format!("A {a} {b}"),
        Node::Mul(a, b) => format!("M {a} {b}"),
        Node::Seed => "D".into(),
        Node::Hash(s, f, t) => format!("H {s} {f} {t}"),
        Node::Low(h) => format!("L {h}"),
        Node::Wide(h, k) => format!("V {h} {k}"),
        Node::Bits(v, s, w) => format!("B {v} {s} {w}"),
        Node::RingWeight(k, n) => format!("W {k} {n}"),
        Node::SideSeed(..) | Node::SideHash(..) | Node::StateHead(_) | Node::SideRun(..) | Node::RunLow(..) | Node::CalldataSum(..) => panic!("no side chain in the Lean's graphs"),
    }
}

/// The recording as the Lean runner reads it.
fn graph_text(recorded: &Recorded) -> String {
    let g = &recorded.graph;
    let mut out = String::new();
    let o = &mut out;
    let list = |l: &[usize]| l.iter().map(|i| format!(" {i}")).collect::<String>();
    writeln!(o, "graph").unwrap();
    writeln!(o, "iv {}", hex(&recorded.iv(&PROGRAM_IV))).unwrap();
    writeln!(o, "stream_len {}", recorded.stream_len).unwrap();
    writeln!(o, "roots_at {}{}", recorded.roots_at.len(), list(&recorded.roots_at)).unwrap();
    let hashable = &HASHED_CLAIMS[..];
    writeln!(o, "hashable {}{}", hashable.len(), list(hashable)).unwrap();
    writeln!(o, "nodes {}", g.nodes.len()).unwrap();
    for n in &g.nodes {
        writeln!(o, "{}", node_line(n)).unwrap();
    }
    let ids = |l: &[(u32, VerifierError)]| l.iter().map(|(i, _)| format!(" {i}")).collect::<String>();
    writeln!(o, "zero {}{}", g.zero.len(), ids(&g.zero)).unwrap();
    writeln!(o, "nonzero {}{}", g.nonzero.len(), ids(&g.nonzero)).unwrap();
    writeln!(o, "kernels {}", g.kernels.len()).unwrap();
    for k in &g.kernels {
        writeln!(o, "kernel {}{}", k.len(), k.iter().map(|i| format!(" {i}")).collect::<String>()).unwrap();
    }
    let cs = calls(recorded);
    writeln!(o, "calls {}", cs.len()).unwrap();
    for claim in &cs {
        let c = claim.words();
        let words: String = c
            .iter()
            .map(|w| match w {
                Word::Node(id) => format!(" n{id}"),
                Word::Const(bytes) => format!(" c{}", word_hex(bytes)),
                Word::Stream(at) => format!(" t{at}"),
            })
            .collect();
        writeln!(o, "call {}{words}", c.len()).unwrap();
    }
    writeln!(o, "end").unwrap();
    out
}

fn emit(name: &str) {
    let v = vectors::committed(name);
    let roots = vectors::setup_roots(&v);
    let recorded = record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let dir = std::env::var("LEAN_CIRCUIT_OUT").ok();
    if let Some(dir) = &dir {
        std::fs::create_dir_all(dir).expect("the output directory");
        std::fs::write(format!("{dir}/{name}.graph"), graph_text(&recorded)).expect("the graph");
    }
    for (rows, log_width) in [("d8t", LOG_WIDTH), ("s32", S32_LOG_WIDTH)] {
        let inputs = Inputs {
            program_iv: PROGRAM_IV,
            public: v.public,
            stream: &stream,
        };
        let c = pi2(&recorded, &inputs, log_width);
        let circuit = &c.finished.circuit;
        println!(
            "{name} {rows}: {} nodes ({} expanded), N = 2^{}, {} regions, {} blocks, {} ports, hashed claims {:?}",
            recorded.graph.nodes.len(),
            c.expanded.nodes.len(),
            circuit.log_n,
            circuit.regions.len(),
            circuit.blocks.len(),
            circuit.ports.len(),
            circuit.hashed,
        );
        if let Some(dir) = &dir {
            std::fs::write(format!("{dir}/{name}_{rows}.circuit"), circuit_text(circuit)).expect("the circuit");
        }
    }
}

#[test]
#[ignore = "π1-rec4's recordings at 8 and 128 signatures and their circuits in rows of 8 and 32: a few minutes"]
fn keccak_pi1_rec4() {
    deep(|| {
        for name in ["keccak8_rec4", "keccak128_rec4"] {
            emit(name);
        }
    });
}
