// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Keccak VM's π1-rec4 (`leanvm_rec::PI1`) at the reference shape (128 signatures, `leanvm_rec::REFERENCE`) as a
//! vector of `formal/RecCircuit`'s differential runner (`RecCircuitTest/Main.lean`): its recorded graph as text (with
//! the claims π2's circuit hashes, `Circuit::hashed`: as many of `compile::hashed_claims` as fit) and the circuit the
//! Rust compiler makes of it (`compile::pi2`: D8t's rows of 8), in the format of the runner's vectors: its ports (the claims' hashes `H j` among
//! them), the encoded calls, the hashed claims and the narrow elements. The circuit exercises `layout::pad_counts`'s
//! look-ahead (at 400 signatures the one-digit greedy made 70).
//!
//! `LEAN_CIRCUIT_OUT=dir cargo test --release -p leanvm_rec --test lean_circuit_keccak -- --ignored --nocapture`

mod support;

use std::fmt::Write;

use support::{circuit_text, deep, hex, word_hex};

use leanvm_rec::PI1;
use leanvm_rec::REFERENCE;
use leanvm_rec::circuit::compile::{Inputs, pi2};
use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::Word;
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::{Recorded, calls, record_verifier};

fn node_line(node: &Node) -> String {
    match *node {
        Node::Const([a, b, c]) => format!("C {a} {b} {c}"),
        Node::Statement(k) => format!("S {k}"),
        Node::Frame(..) => unreachable!("π1's graph reads no frame"),
        Node::Input { offset, len } => format!("I {offset} {len}"),
        Node::Add(a, b) => format!("A {a} {b}"),
        Node::Mul(a, b) => format!("M {a} {b}"),
        Node::Seed => "D".into(),
        Node::Hash(s, f, t) => format!("H {s} {f} {t}"),
        Node::Low(h) => format!("L {h}"),
        Node::Narrow(h) => format!("N {h}"),
        Node::Wide(h, k) => format!("V {h} {k}"),
        Node::Bits(v, s, w) => format!("B {v} {s} {w}"),
        Node::RingWeight(k, n) => format!("W {k} {n}"),
    }
}

/// The graph as the Lean runner reads it, with the claims the circuit hashes (`Circuit::hashed`).
fn graph_text(recorded: &Recorded, hashed: &[u32]) -> String {
    let g = &recorded.graph;
    let mut out = String::new();
    let o = &mut out;
    writeln!(o, "graph").unwrap();
    writeln!(o, "iv {}", hex(&recorded.iv(&PROGRAM_IV))).unwrap();
    writeln!(o, "stream_len {}", recorded.stream_len).unwrap();
    writeln!(o, "roots_at {} {}", recorded.roots_at[0], recorded.roots_at[1]).unwrap();
    writeln!(
        o,
        "hashed {}{}",
        hashed.len(),
        hashed.iter().map(|i| format!(" {i}")).collect::<String>()
    )
    .unwrap();
    writeln!(o, "nodes {}", g.nodes.len()).unwrap();
    for n in &g.nodes {
        writeln!(o, "{}", node_line(n)).unwrap();
    }
    let ids = |l: &[(u32, VerifierError)]| l.iter().map(|(i, _)| format!(" {i}")).collect::<String>();
    writeln!(o, "zero {}{}", g.zero.len(), ids(&g.zero)).unwrap();
    writeln!(o, "nonzero {}{}", g.nonzero.len(), ids(&g.nonzero)).unwrap();
    writeln!(o, "kernels {}", g.kernels.len()).unwrap();
    for k in &g.kernels {
        writeln!(
            o,
            "kernel {}{}",
            k.len(),
            k.iter().map(|i| format!(" {i}")).collect::<String>()
        )
        .unwrap();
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
                Word::Stored(_) => panic!("no stored words"),
            })
            .collect();
        writeln!(o, "call {}{words}", c.len()).unwrap();
    }
    writeln!(o, "end").unwrap();
    out
}

fn emit(name: &str, recorded: &Recorded) {
    let stream: Vec<u8> = (0..recorded.stream_len).map(|i| (i * 37 + 11) as u8).collect();
    let c = pi2(
        recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: [3; 32],
            stream: &stream,
        },
    );
    let graph = graph_text(recorded, &c.finished.circuit.hashed);
    let circuit = circuit_text(&c.finished.circuit, false);
    println!(
        "{name}: {} nodes ({} expanded), N = 2^{}, {} regions, {} blocks, {} ports, {} κ, {} permutations ({} planes \
         unmade), hashed claims {:?}, roots ported at {:?}",
        recorded.graph.nodes.len(),
        c.expanded.nodes.len(),
        c.finished.circuit.log_n,
        c.finished.circuit.regions.len(),
        c.finished.circuit.blocks.len(),
        c.finished.circuit.ports.len(),
        c.finished.circuit.kappa.len(),
        c.permutations,
        c.planes_unmade,
        c.finished.circuit.hashed,
        c.roots_at
    );
    if let Ok(dir) = std::env::var("LEAN_CIRCUIT_OUT") {
        std::fs::create_dir_all(&dir).expect("the output directory");
        std::fs::write(format!("{dir}/{name}.graph"), graph).expect("the graph");
        std::fs::write(format!("{dir}/{name}.circuit"), circuit).expect("the circuit");
    }
}

#[test]
#[ignore = "the Keccak VM's π1-rec4 graph and circuit (2^24 positions): about a minute"]
fn keccak_pi1_rec4() {
    deep(|| {
        let recorded = record_verifier(&REFERENCE, PI1);
        emit("keccak_pi1_rec4", &recorded)
    });
}
