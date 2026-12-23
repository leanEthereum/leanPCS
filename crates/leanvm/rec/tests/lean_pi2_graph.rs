// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's deployed PIOP contracts as recorded graphs, for `formal/Spec/Pi2/Data/{D8tGraph,S32Graph}.lean`
//! (`Spec.Evm.Graph`): the verifier recorded on the recorder's symbol (`pi2::contract::record_verifier`) at the
//! reference shape (128 signatures, `SetupRoots::REFERENCE`), in D8t's rows of 8 (the fold values) and S32's rows of 32
//! (the sumcheck fold), with what the contract's entry and ending add (`contract::compile_verifier`): the seed's prefix
//! (the name, the IV) over the 66-byte resolved claim, the statement of the stream's claim hashes and of the claims the
//! contract encodes (`contract::calls`).
//!
//! Offsets are the calldata's: the resolved claim at 0 (π1's public input, the message, at 34), the stream at 66.
//!
//! - `pi2_graph_lean_is_current` (ignored: it compiles both circuits and commits their setups): the checked-in files are
//!   what [`render`] writes now; `UPDATE_LEAN=1` rewrites them.
//!
//! `cargo test --release -p leanvm_rec --test lean_pi2_graph -- --ignored --nocapture`

mod support;

use support::deep;

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use std::fmt::Write;

use leanvm_rec::PI1;
use leanvm_rec::REFERENCE;
use leanvm_rec::circuit::compile::{Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{Instance, STREAM_AT, calls, record_verifier};
use leanvm_rec::pi2::prover::Setup;
use leanvm_rec::pi2::verifier::{MSG_AT, Spec};
use leanvm_statement::evm::codegen::Word;
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::{SetupRoots, record_verifier_with};

/// Nodes per Lean definition: the file's definitions stay small enough to elaborate quickly.
const CHUNK: usize = 512;

fn k_text(x: u64) -> String {
    format!(".ofLane 0x{x:x}")
}

fn bytes_text(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

/// A node as `Spec.Evm.Node`, its offsets the calldata's.
fn node_text(node: &Node) -> String {
    match *node {
        Node::Const([a, b, c]) => format!(".const ⟨{}, {}, {}⟩", k_text(a), k_text(b), k_text(c)),
        Node::Statement(k) => format!(".calldata {} 8", MSG_AT + 8 * k as usize),
        Node::Input { offset, len } => format!(".calldata {} {len}", STREAM_AT + offset as usize),
        Node::Add(a, b) => format!(".add {a} {b}"),
        Node::Mul(a, b) => format!(".mul {a} {b}"),
        Node::Seed => ".seed".into(),
        Node::Hash(s, from, to) => format!(
            ".hash {s} {} {}",
            STREAM_AT + from as usize,
            STREAM_AT + to as usize
        ),
        Node::Low(h) => format!(".low {h}"),
        Node::Narrow(h) => format!(".narrow {h}"),
        Node::Wide(h, k) => format!(".wide {h} {k}"),
        Node::Bits(v, shift, width) => format!(".bits {v} {shift} {width}"),
        Node::RingWeight(k, n) => format!(".ringWeight {k} {n}"),
    }
}

fn word_text(w: &Word) -> String {
    match w {
        Word::Node(i) => format!(".node {i}"),
        Word::Const(bytes) => {
            let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
            format!(".const 0x{}", if hex.trim_start_matches('0').is_empty() { "0" } else { hex.trim_start_matches('0') })
        }
        Word::Stream(at) => format!(".calldata {}", STREAM_AT + at),
    }
}

/// The Lean file of one width's contract graph.
fn render(rows: &str, log_width: u8) -> String {
    let recorded_pi1 = record_verifier_with(&REFERENCE, PI1, &SetupRoots::REFERENCE);
    let stream: Vec<u8> = (0..recorded_pi1.stream_len).map(|i| (i * 37 + 11) as u8).collect();
    let c = pi2(
        &recorded_pi1,
        &Inputs {
            program_iv: PROGRAM_IV,
            public: [3; 32],
            stream: &stream,
        },
        log_width,
    );
    let circuit = adapt::adapt(&c.finished.circuit);
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let pi1_calls = c.finished.circuit.calls.clone();
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &c.pi1_iv, &pi1_calls);
    let recorded = record_verifier(&spec);
    let claims = calls(&inst, &recorded);
    let given = spec.reads.iter().filter(|r| **r == leanvm_rec::pi2::circuit::Read::Hash).count();
    let g = &recorded.graph;

    let mut out = String::new();
    let w = &mut out;
    let lower = rows.to_lowercase();
    writeln!(w, "module").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "public import Spec.Evm.Graph").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "/-!").unwrap();
    writeln!(w, "# π2: {rows}'s contract graph (generated)").unwrap();
    writeln!(w).unwrap();
    writeln!(
        w,
        "π2v10's verifier in {rows}'s rows recorded at the reference shape (`pi2::contract::record_verifier`): {} nodes, {} zero\n\
         and {} nonzero checks, {given} claim hashes given, {} claims encoded. Written by",
        g.nodes.len(),
        g.zero.len(),
        g.nonzero.len(),
        claims.len()
    )
    .unwrap();
    writeln!(
        w,
        "`crates/leanvm/rec/tests/lean_pi2_graph.rs` (`pi2_graph_lean_is_current`, `UPDATE_LEAN=1`). Do not edit."
    )
    .unwrap();
    writeln!(w, "-/").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "@[expose] public section").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "namespace Spec.Pi2.Data").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "open LeanVM.Parameters Spec.Evm").unwrap();
    writeln!(w).unwrap();
    let chunks: Vec<&[Node]> = g.nodes.chunks(CHUNK).collect();
    for (k, chunk) in chunks.iter().enumerate() {
        writeln!(w, "/-- Nodes {}..{}. -/", k * CHUNK, k * CHUNK + chunk.len()).unwrap();
        writeln!(w, "def {lower}Nodes{k} : Array Node := #[").unwrap();
        let items: Vec<String> = chunk.iter().map(|n| format!("  {}", node_text(n))).collect();
        writeln!(w, "{}]", items.join(",\n")).unwrap();
        writeln!(w).unwrap();
    }
    let names: Vec<String> = (0..chunks.len()).map(|k| format!("{lower}Nodes{k}")).collect();
    let claim_texts: Vec<String> = claims
        .iter()
        .map(|c| {
            format!(
                "    ⟨{}, {}, {}, [{}], {}⟩",
                word_text(&c.root[0]),
                word_text(&c.root[1]),
                word_text(&c.ood),
                c.point.iter().map(word_text).collect::<Vec<_>>().join(", "),
                word_text(&c.value)
            )
        })
        .collect();
    let kernels: Vec<String> = g
        .kernels
        .iter()
        .map(|k| format!("[{}]", k.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")))
        .collect();
    let ids = |v: &[(u32, leanvm_statement::VerifierError)]| {
        v.iter().map(|(i, _)| i.to_string()).collect::<Vec<_>>().join(", ")
    };
    writeln!(w, "/-- {rows}'s contract graph at the reference shape. -/").unwrap();
    writeln!(w, "def {lower}Graph : Graph where").unwrap();
    writeln!(w, "  nodes := {}", names.join(" ++ ")).unwrap();
    writeln!(w, "  kernels := #[{}]", kernels.join(", ")).unwrap();
    writeln!(w, "  zero := [{}]", ids(&g.zero)).unwrap();
    writeln!(w, "  nonzero := [{}]", ids(&g.nonzero)).unwrap();
    writeln!(w, "  given := ({STREAM_AT}, {given})").unwrap();
    writeln!(w, "  claims := [\n{}]", claim_texts.join(",\n")).unwrap();
    writeln!(
        w,
        "  seedPrefix := {}",
        bytes_text(&[spec.name(), &inst.iv[..]].concat())
    )
    .unwrap();
    writeln!(w, "  seedLen := {STREAM_AT}").unwrap();
    writeln!(w, "  keyLen := {}", leanvm_rec::pi2::verifier::KEY_BYTES).unwrap();
    writeln!(w, "  msgLen := {}", leanvm_rec::pi2::verifier::MSG_BYTES).unwrap();
    writeln!(w, "  inputLen := {}", STREAM_AT + recorded.stream_len).unwrap();
    writeln!(w).unwrap();
    writeln!(w, "end Spec.Pi2.Data").unwrap();
    writeln!(w).unwrap();
    writeln!(w, "end").unwrap();
    out
}

/// The checked-in graphs are the deployed contracts': `UPDATE_LEAN=1` rewrites them.
#[test]
#[ignore = "compiles π2's circuit in both widths and commits their setups"]
fn pi2_graph_lean_is_current() {
    for (rows, log_width) in [("D8t", LOG_WIDTH), ("S32", S32_LOG_WIDTH)] {
        let text = deep(move || render(rows, log_width));
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../../formal/Spec/Pi2/Data/{rows}Graph.lean"));
        if std::env::var_os("UPDATE_LEAN").is_some() {
            std::fs::write(&path, &text).expect("the Lean graph written");
            continue;
        }
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            current == text,
            "{} is stale: run `UPDATE_LEAN=1 cargo test --release -p leanvm_rec --test lean_pi2_graph -- --ignored`",
            path.display()
        );
    }
}
