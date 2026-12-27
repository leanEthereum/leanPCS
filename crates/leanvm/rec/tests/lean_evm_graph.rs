// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's PIOP contract's recorded graph in `formal/Spec/Evm`'s language, with calldata and what the contract returns
//! on each, for `lake exe evm-graph-diff` (`formal/Proofs/all/Test/EvmGraph.lean`): the Lean's `Spec.Evm.run` of the
//! graph must return exactly what the bytecode returns (revm, the pure context).
//!
//! The graph is `pi2::contract::compile_verifier`'s (`record_verifier`, its claims `contract::calls`), its nodes as
//! `Spec.Evm.Node`s with calldata offsets made absolute (the stream at `contract::STREAM_AT`); the seed's prefix is
//! the transcript's name and the IV, then the resolved claim. The calldata: π2's real proof of π1's committed proof
//! (`PI2_VECTOR`, default `keccak8_rec4`; `PI2_ROWS=32` for S32), bytes of it flipped, random streams, the entry's
//! failures. Run with `LEAN_EVM_GRAPH=<file>` (ignored: it proves); the file is a test input, not checked in.
//!
//! `LEAN_EVM_GRAPH=<file> cargo test --release -p leanvm_rec --test lean_evm_graph -- --ignored --nocapture`
//!
//! The same graphs, in the same mapping, are the deployed contracts' as `formal/Spec/Pi2/Data/{D8tGraph,S32Graph}.lean`
//! has them (`Spec.Pi2.Fold.graph`): at the reference shape (128 signatures, `SetupRoots::REFERENCE`), in both widths.
//! `pi2_graph_lean_is_current` (ignored: it compiles both circuits and commits their setups) checks the checked-in
//! files are what [`lean_graph`] writes now; `UPDATE_LEAN=1` rewrites them.

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Inputs, LOG_WIDTH, S32_LOG_WIDTH, log_width_from_env, pi2};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::circuit::Read;
use leanvm_rec::pi2::contract::{self, Instance, STREAM_AT, calldata, record_verifier, sample_stream};
use leanvm_rec::pi2::prover::{Setup, prove};
use leanvm_rec::pi2::verifier::{KEY_BYTES, MSG_BYTES, Spec};
use leanvm_statement::evm::codegen::Word;
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::SetupRoots;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Where the resolved claim's message (π1's public input) is.
const MSG_AT: usize = 2 + KEY_BYTES;

fn word(w: &Word) -> String {
    match w {
        Word::Node(id) => format!("n{id}"),
        Word::Stream(offset) => format!("d{}", STREAM_AT + offset),
        Word::Const(bytes) => format!("c{}", hex(bytes)),
    }
}

/// A node as `Spec.Evm.Node` (`leanvm_statement::evm::codegen`'s `Dag::code`).
fn node(n: &Node) -> String {
    match *n {
        Node::Const([c0, c1, c2]) => format!("c {c0} {c1} {c2}"),
        Node::Statement(k) => format!("d {} 8", MSG_AT + 8 * k as usize),
        Node::Input { offset, len } => format!("d {} {len}", STREAM_AT + offset as usize),
        Node::Add(a, b) => format!("+ {a} {b}"),
        Node::Mul(a, b) => format!("* {a} {b}"),
        Node::Seed => "S".into(),
        Node::Hash(state, from, to) => {
            format!("h {state} {} {}", STREAM_AT + from as usize, STREAM_AT + to as usize)
        }
        Node::Low(h) => format!("l {h}"),
        Node::Wide(h, k) => format!("w {h} {k}"),
        Node::Bits(v, shift, width) => format!("b {v} {shift} {width}"),
        Node::RingWeight(k, n) => format!("r {k} {n}"),
        Node::SideSeed(..) | Node::SideHash(..) | Node::StateHead(_) | Node::SideRun(..) | Node::RunLow(..) | Node::CalldataSum(..) => panic!("no side chain in the Lean's graphs"),
    }
}

fn ids(ids: impl IntoIterator<Item = u32>) -> String {
    ids.into_iter().map(|i| format!(" {i}")).collect()
}

#[test]
#[ignore = "writes LEAN_EVM_GRAPH: π2's prover"]
fn write_lean_evm_graph() {
    let Some(path) = std::env::var_os("LEAN_EVM_GRAPH") else {
        return;
    };
    vectors::deep(move || {
        let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| "keccak8_rec4".into());
        let v = vectors::committed(&name);
        let roots = vectors::setup_roots(&v);
        let pi1 = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
        let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
        let inputs = Inputs {
            program_iv: PROGRAM_IV,
            public: v.public,
            stream: &stream,
        };
        let c = pi2(&pi1, &inputs, log_width_from_env());
        let circuit = adapt::adapt(&c.finished.circuit);
        let witness = adapt::witness(&c.finished.witness);
        let (public_input, values) = adapt::public_values(&c.public);
        let calls = c.finished.circuit.calls.clone();
        let spec = Spec::of(&circuit);
        let setup = Setup::new(&circuit);
        let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &c.pi1_iv, &calls);
        let claim = contract::claim_of(&public_input);
        let proved = prove(&circuit, &spec, &setup, &inst.iv, &claim, &values, &witness);
        let recorded = record_verifier(&spec);
        let graph = &recorded.graph;

        let mut out = format!("nodes {}\n", graph.nodes.len());
        for n in &graph.nodes {
            out.push_str(&node(n));
            out.push('\n');
        }
        out.push_str(&format!("kernels {}\n", graph.kernels.len()));
        for k in &graph.kernels {
            out.push_str(&format!("{}\n", ids(k.iter().copied()).trim_start()));
        }
        out.push_str(&format!("zero{}\n", ids(graph.zero.iter().map(|z| z.0))));
        out.push_str(&format!("nonzero{}\n", ids(graph.nonzero.iter().map(|z| z.0))));
        let given = spec.reads.iter().filter(|r| **r == Read::Hash).count();
        out.push_str(&format!("given {STREAM_AT} {given}\n"));
        let claims = contract::calls(&inst, &recorded);
        out.push_str(&format!("claims {}\n", claims.len()));
        for c in &claims {
            let point: Vec<String> = c.point.iter().map(word).collect();
            out.push_str(&format!(
                "{} {} {} {} {}\n",
                word(&c.root[0]),
                word(&c.root[1]),
                word(&c.ood),
                word(&c.value),
                point.join(" ")
            ));
        }
        out.push_str(&format!("seed {}\n", hex(&[spec.name(), &inst.iv[..]].concat())));
        out.push_str(&format!(
            "seedLen {STREAM_AT}\nkey {KEY_BYTES}\nmsg {MSG_BYTES}\ninputLen {}\n",
            STREAM_AT + recorded.stream_len
        ));

        let honest = calldata(&claim, &proved.stream);
        let mut cases = vec![honest.clone()];
        let step = (honest.len() / 40).max(1);
        for byte in (2..honest.len()).step_by(step) {
            let mut other = honest.clone();
            other[byte] ^= 1 << (byte % 8);
            cases.push(other);
        }
        for seed in [1, 2, 3] {
            cases.push(calldata(&claim, &sample_stream(recorded.stream_len, seed)));
        }
        for (k, m) in [(32u8, 64u8), (52, 32), (0, 0)] {
            let mut other = honest.clone();
            other[..2].copy_from_slice(&[k, m]);
            cases.push(other);
        }
        let mut key = honest.clone();
        key[33] = 1;
        cases.push(key);
        for len in [0, STREAM_AT, honest.len() - 1, honest.len() + 1] {
            let mut other = honest.clone();
            other.resize(len, 0);
            cases.push(other);
        }
        out.push_str(&format!("cases {}\n", cases.len()));
        for case in &cases {
            let output = contract::run(&inst, &recorded, case).map_or("-".into(), |o| hex(&o));
            out.push_str(&format!("{} {}\n", hex(case), output));
        }
        std::fs::write(&path, out).expect("write the graph");
        println!("{name}: {} nodes, {} cases", graph.nodes.len(), cases.len());
    });
}

/// A word of [`word`]'s text as Lean (`Spec.Evm.Word`).
fn lean_word(text: &str) -> String {
    let (kind, rest) = text.split_at(1);
    match kind {
        "n" => format!(".node {rest}"),
        "d" => format!(".calldata {rest}"),
        "c" => {
            let digits = rest.trim_start_matches('0');
            format!(".const 0x{}", if digits.is_empty() { "0" } else { digits })
        }
        other => panic!("no word kind {other}"),
    }
}

/// A node of [`node`]'s text as Lean (`Spec.Evm.Node`).
fn lean_node(text: &str) -> String {
    let t: Vec<&str> = text.split(' ').collect();
    let args = t[1..].join(" ");
    match t[0] {
        "c" => format!(".const ⟨.ofLane {}, .ofLane {}, .ofLane {}⟩", t[1], t[2], t[3]),
        "d" => format!(".calldata {args}"),
        "+" => format!(".add {args}"),
        "*" => format!(".mul {args}"),
        "S" => ".shakeSeed".into(),
        "h" => format!(".hash {args}"),
        "l" => format!(".low {args}"),
        "w" => format!(".wide {args}"),
        "b" => format!(".bits {args}"),
        "r" => format!(".ringWeight {args}"),
        other => panic!("no node kind {other}"),
    }
}

/// Nodes per Lean definition: the definitions stay small enough to elaborate quickly.
const CHUNK: usize = 512;

/// The deployed contract's graph in `rows` (`log_width`) at the reference shape, as Lean data.
fn lean_graph(rows: &str, log_width: u8) -> String {
    use std::fmt::Write;
    let pi1 = leanvm_univariate::contract::record_verifier_with(&leanvm_rec::REFERENCE, leanvm_rec::PI1, &SetupRoots::REFERENCE);
    let stream: Vec<u8> = (0..pi1.stream_len).map(|i| (i * 37 + 11) as u8).collect();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: [3; 32],
        stream: &stream,
    };
    let c = pi2(&pi1, &inputs, log_width);
    let circuit = adapt::adapt(&c.finished.circuit);
    let calls = c.finished.circuit.calls.clone();
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &c.pi1_iv, &calls);
    let recorded = record_verifier(&spec);
    let graph = &recorded.graph;
    let claims = contract::calls(&inst, &recorded);
    let given = spec.reads.iter().filter(|r| **r == Read::Hash).count();
    let lower = rows.to_lowercase();
    let bytes = |b: &[u8]| format!("[{}]", b.iter().map(|x| format!("0x{x:02x}")).collect::<Vec<_>>().join(", "));
    let list = |v: Vec<String>| v.join(", ");
    let mut w = String::new();
    writeln!(w, "module\n\npublic import Spec.Evm.Graph\n\n/-!\n# π2: {rows}'s contract graph (generated)\n").unwrap();
    writeln!(
        w,
        "π2v12's PIOP contract in {rows}'s rows at the reference shape (`pi2::contract::compile_verifier`: `record_verifier`,\n\
         its claims `contract::calls`): {} nodes, {} zero and {} nonzero checks, {given} claim hashes given, {} claims encoded.\n\
         Written by `crates/leanvm/rec/tests/lean_evm_graph.rs` (`pi2_graph_lean_is_current`, which fails while it is stale;\n\
         `UPDATE_LEAN=1` rewrites it). Do not edit.\n-/\n",
        graph.nodes.len(),
        graph.zero.len(),
        graph.nonzero.len(),
        claims.len()
    )
    .unwrap();
    writeln!(w, "@[expose] public section\n\nnamespace Spec.Pi2.Data\n\nopen Spec.Field Spec.Evm\n").unwrap();
    let chunks: Vec<&[Node]> = graph.nodes.chunks(CHUNK).collect();
    for (k, chunk) in chunks.iter().enumerate() {
        writeln!(w, "/-- Nodes {}..{}. -/", k * CHUNK, k * CHUNK + chunk.len()).unwrap();
        let items: Vec<String> = chunk.iter().map(|n| format!("  {}", lean_node(&node(n)))).collect();
        writeln!(w, "def {lower}Nodes{k} : Array Node := #[\n{}]\n", items.join(",\n")).unwrap();
    }
    let names: Vec<String> = (0..chunks.len()).map(|k| format!("{lower}Nodes{k}")).collect();
    let claim_texts: Vec<String> = claims
        .iter()
        .map(|c| {
            let point: Vec<String> = c.point.iter().map(|x| lean_word(&word(x))).collect();
            format!(
                "    ⟨{}, {}, {}, [{}], {}⟩",
                lean_word(&word(&c.root[0])),
                lean_word(&word(&c.root[1])),
                lean_word(&word(&c.ood)),
                point.join(", "),
                lean_word(&word(&c.value))
            )
        })
        .collect();
    let kernels: Vec<String> = (graph.kernels.iter())
        .map(|k| format!("[{}]", list(k.iter().map(|x| x.to_string()).collect())))
        .collect();
    writeln!(w, "/-- {rows}'s contract graph at the reference shape. -/").unwrap();
    writeln!(w, "def {lower}Graph : Graph where").unwrap();
    writeln!(w, "  nodes := {}", names.join(" ++ ")).unwrap();
    writeln!(w, "  kernels := #[{}]", kernels.join(", ")).unwrap();
    writeln!(w, "  zero := [{}]", list(graph.zero.iter().map(|z| z.0.to_string()).collect())).unwrap();
    writeln!(w, "  nonzero := [{}]", list(graph.nonzero.iter().map(|z| z.0.to_string()).collect())).unwrap();
    writeln!(w, "  given := ({STREAM_AT}, {given})").unwrap();
    writeln!(w, "  claims := [\n{}]", claim_texts.join(",\n")).unwrap();
    writeln!(w, "  seedPrefix := {}", bytes(&[spec.name(), &inst.iv[..]].concat())).unwrap();
    writeln!(w, "  seedLen := {STREAM_AT}").unwrap();
    writeln!(w, "  keyLen := {KEY_BYTES}").unwrap();
    writeln!(w, "  msgLen := {MSG_BYTES}").unwrap();
    writeln!(w, "  inputLen := {}\n", STREAM_AT + recorded.stream_len).unwrap();
    writeln!(w, "end Spec.Pi2.Data\n\nend").unwrap();
    w
}

/// The checked-in contract graphs are the deployed contracts': `UPDATE_LEAN=1` rewrites them.
#[test]
#[ignore = "compiles π2's circuit in both widths and commits their setups"]
fn pi2_graph_lean_is_current() {
    for (rows, log_width) in [("D8t", LOG_WIDTH), ("S32", S32_LOG_WIDTH)] {
        let text = vectors::deep(move || lean_graph(rows, log_width));
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../../formal/Spec/Pi2/Data/{rows}Graph.lean"));
        if std::env::var_os("UPDATE_LEAN").is_some() {
            std::fs::write(&path, &text).expect("the Lean graph written");
            continue;
        }
        let current = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            current == text,
            "{} is stale: run `UPDATE_LEAN=1 cargo test --release -p leanvm_rec --test lean_evm_graph -- --ignored \
             pi2_graph_lean_is_current`",
            path.display()
        );
    }
}
