// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The vectors of the Lean runners on M's data, for the prepared guest at `LEANVM_GUEST`.
//!
//! `class` writes the guest's class for the Lean runners of the verifier circuit and of M's setup: the stacked bytecode (`code`) and the class (`shape`).
//!
//! `middle_data` proves the guest once in D8t's rows (`support::middle_pass`). It writes M's recording as text (`middle.graph`), π2's circuit of it in D8t's rows of 8 and S32's rows of 32 (`middle_d8t.circuit`, `middle_s32.circuit`, as `support::circuit_text` prints them), one honest run (`middle.run`, with the public input, M's stream and the encodings of M's three claims) and M's layout, shape, circuit digest and IV as the Lean module `LeanPCS.Spec.Inner.Data.<Program>` (`<Program>.lean`, `support::module_name`, for example `Xmss.lean`), which is the same for each guest of the program.
//!
//! `LEAN_MIDDLE_OUT=dir LEANVM_GUEST=<prepared guest> cargo test --release -p leanvm_rec --test lean_middle_data -- --ignored --nocapture`

mod support;

use std::fmt::Write;
use std::path::Path;

use leanvm_middle::setup::{Block, Column, Layout, Records, serialized};
use leanvm_middle::verifier;
use leanvm_rec::circuit::compile::{HASHED_CLAIMS, Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_rec::inner::Recording;
use leanvm_rec::pi2::adapt;
use leanvm_rec::pipeline::Guest;
use leanvm_rec::statement::claim_hash;
use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::Word;
use leanvm_statement::evm::record::Node;
use leanvm_statement::transcript::chain_seed;
use leanvm_verifier::keccak_hash;
use support::{circuit_text, deep, hex, middle_pass, module_name, word_hex};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn write(file: &str, bytes: impl AsRef<[u8]>) {
    let dir = std::env::var_os("LEAN_MIDDLE_OUT").expect("LEAN_MIDDLE_OUT: the output directory");
    std::fs::create_dir_all(&dir).expect("the output directory");
    std::fs::write(Path::new(&dir).join(file), bytes).expect("the vector");
}

fn words(ws: impl IntoIterator<Item = u64>) -> Vec<u8> {
    ws.into_iter().flat_map(u64::to_le_bytes).collect()
}

#[test]
#[ignore = "needs LEANVM_GUEST and LEAN_MIDDLE_OUT"]
fn class() {
    deep(|| {
        let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
        let guest = Guest::load(Path::new(&file)).expect("a prepared guest");
        let shape = guest.class();
        write("code", words(guest.program.stacked_bytecode().iter().copied()));
        let heights = shape.table_log_heights.iter().map(|&h| h as u64);
        write(
            "shape",
            words([shape.log_memory, shape.log_inv_rate].into_iter().chain(heights)),
        );
        println!("{shape:?}");
    })
}

#[test]
#[ignore = "needs LEANVM_GUEST and LEAN_MIDDLE_OUT, a release proving run"]
fn middle_data() {
    deep(emit);
}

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
    }
}

/// The recording as the Lean runner reads it.
fn graph_text(recorded: &Recording) -> String {
    let g = &recorded.graph;
    let mut out = String::new();
    let o = &mut out;
    let list = |l: &[usize]| l.iter().map(|i| format!(" {i}")).collect::<String>();
    writeln!(o, "graph").unwrap();
    writeln!(o, "name {}", hex(recorded.name)).unwrap();
    writeln!(o, "iv {}", hex(&recorded.iv)).unwrap();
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
    writeln!(o, "calls {}", recorded.claims.len()).unwrap();
    for claim in &recorded.claims {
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

/// One honest run. It has the public input, M's stream and the encoding of each of M's claims (`PcsClaim::encode`).
fn run_text(public: &[u8; 32], stream: &[u8], claims: &[Vec<u8>]) -> String {
    let mut out = format!(
        "public {}\nstream {}\nclaims {}\n",
        hex(public),
        hex(stream),
        claims.len()
    );
    for claim in claims {
        writeln!(out, "claim {}", hex(claim)).unwrap();
    }
    out
}

/// A Lean term: an atom, a list or a structure instance.
enum Term {
    Atom(String),
    List(Vec<Term>),
    Struct(Vec<(&'static str, Term)>),
}

impl Term {
    fn flat(&self) -> String {
        match self {
            Term::Atom(s) => s.clone(),
            Term::List(items) => format!("[{}]", items.iter().map(Term::flat).collect::<Vec<_>>().join(", ")),
            Term::Struct(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(name, t)| format!("{name} := {}", t.flat()))
                    .collect();
                format!("{{ {} }}", fields.join(", "))
            }
        }
    }

    /// The term on one line if it fits 120 columns at `indent`, else one item or field a line at `indent + 2`.
    fn render(&self, indent: usize) -> String {
        let flat = self.flat();
        if indent + flat.chars().count() <= 120 {
            return flat;
        }
        let pad = " ".repeat(indent + 2);
        let separator = format!(",\n{pad}");
        match self {
            Term::Atom(s) => s.clone(),
            Term::List(items) => {
                let items: Vec<String> = items.iter().map(|t| t.render(indent + 2)).collect();
                format!("[\n{pad}{}]", items.join(&separator))
            }
            Term::Struct(fields) => {
                let fields: Vec<String> = (fields.iter())
                    .map(|(name, t)| format!("{name} := {}", t.render(indent + 2)))
                    .collect();
                format!("{{\n{pad}{} }}", fields.join(&separator))
            }
        }
    }
}

fn nat(n: impl ToString) -> Term {
    Term::Atom(n.to_string())
}

fn column(c: &Column) -> Term {
    Term::Atom(format!("⟨{}, {}, {}⟩", c.stack, c.offset, c.vars))
}

fn columns(cs: &[Column]) -> Term {
    Term::List(cs.iter().map(column).collect())
}

fn bytes(b: &[u8]) -> Term {
    Term::List(b.iter().map(|x| Term::Atom(format!("0x{x:02x}"))).collect())
}

fn block(b: &Block) -> Term {
    Term::Struct(vec![
        ("offset", nat(b.offset)),
        ("vars", nat(b.vars)),
        ("value", columns(&b.value)),
        ("sigma", column(&b.sigma)),
        ("b", columns(&b.b)),
        ("q", columns(&b.q)),
    ])
}

fn records(r: &Records) -> Term {
    Term::Struct(vec![
        ("vars", nat(r.vars)),
        ("lev", column(&r.lev)),
        ("fields", Term::List(r.fields.iter().map(|f| columns(f)).collect())),
        ("ord", column(&r.ord)),
        ("offset", nat(r.offset)),
        ("b", columns(&r.b)),
        ("q", columns(&r.q)),
    ])
}

fn layout(l: &Layout) -> Term {
    Term::Struct(vec![
        ("packs", Term::Atom(format!("⟨{}, {}⟩", l.packs.log, l.packs.overflow))),
        ("gateVars", nat(l.gate_vars)),
        ("operands", Term::List(l.operands.iter().map(|o| columns(o)).collect())),
        ("pack", columns(&l.pack)),
        ("masks", columns(&l.masks)),
        ("quotient", columns(&l.quotient)),
        ("lanes", columns(&l.lanes)),
        ("raw", columns(&l.raw)),
        ("blocks", Term::List(l.blocks.iter().map(block).collect())),
        ("records", records(&l.records)),
        ("«public»", nat(l.public)),
        (
            "ports",
            Term::List(l.ports.iter().map(|k| Term::Atom(format!("⟨0x{:x}⟩", k.0))).collect()),
        ),
        ("bytecode", column(&l.bytecode)),
        ("stacks", Term::List(l.stacks.iter().map(nat).collect())),
        ("fixed", bytes(&l.fixed)),
    ])
}

/// M's layout, shape, circuit digest and IV as the Lean module `LeanPCS.Spec.Inner.Data`.
fn data_lean(name: &str, l: &Layout, shape: &[u8], digest: &[u8], iv: &[u8]) -> String {
    format!(
        "-- Written by `crates/leanvm/rec/tests/lean_middle_data.rs` (`LEAN_MIDDLE_OUT`) on any guest of the program.
module

public import LeanPCS.Spec.Middle.Layout

@[expose] public section

namespace LeanPCS.Spec.Inner.Data.{name}

open Spec.Field Spec.Middle

/-- M's layout at the range of the capacity (`MiddleSetup::layout`). -/
def layout : Layout := {}

/-- The bytes of the range of height classes (`Range::bytes`). -/
def shape : Bytes := {}

/-- Keccak-256 of the serialized verifier circuit, which M's IV binds. -/
def circuitDigest : Bytes := {}

/-- M's IV at `layout.fixed` (`MiddleSetup::iv`). -/
def iv : Bytes := {}

end LeanPCS.Spec.Inner.Data.{name}

end
",
        layout(l).render(0),
        bytes(shape).render(0),
        bytes(digest).render(0),
        bytes(iv).render(0),
    )
}

fn emit() {
    let (pipeline, pass) = middle_pass(LOG_WIDTH);
    let middle = &pipeline.middle;
    let (public, stream) = (pass.public, &pass.middle.stream);
    let recorded = Recording::middle(&middle.layout, middle.iv);
    assert_eq!(recorded.stream_len, stream.len(), "M's stream");
    write("middle.graph", graph_text(&recorded));

    let claims = verifier::claims(&middle.layout, &middle.iv, &public, stream).expect("M's stream");
    let encoded: Vec<Vec<u8>> = claims.iter().map(|claim| claim.encode()).collect();
    write("middle.run", run_text(&public, stream, &encoded));

    let inputs = Inputs { public, stream };
    for (rows, log_width) in [("d8t", LOG_WIDTH), ("s32", S32_LOG_WIDTH)] {
        let compiled = pi2(&recorded, &inputs, log_width);
        let circuit = &compiled.finished.circuit;
        if log_width == LOG_WIDTH {
            assert_eq!(
                adapt::adapt(circuit).digest(),
                pipeline.pi2.circuit.digest(),
                "the pipeline's circuit"
            );
            assert!(compiled.public == pass.public2, "the pipeline's public inputs");
        }
        for (&ci, hash) in circuit.hashed.iter().zip(&compiled.public.claim_hashes) {
            assert_eq!(claim_hash(&encoded[ci as usize]), *hash, "claim {ci}'s hash");
        }
        write(&format!("middle_{rows}.circuit"), circuit_text(circuit));
        println!("{rows}: N = 2^{}, hashed claims {:?}", circuit.log_n, circuit.hashed);
    }

    let range = pipeline.range.bytes();
    let digest = keccak_hash(&serialized(&middle.circuit)).0;
    let iv = chain_seed(&[b"leanVM-middle-iv", &middle.layout.fixed, &range, &digest]);
    assert_eq!(iv, middle.iv, "M's IV of F's root, the range and the circuit's digest");
    let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
    let name = module_name(Path::new(&file));
    write(
        &format!("{name}.lean"),
        data_lean(&name, &middle.layout, &range, &digest, &middle.iv),
    );
    println!(
        "{} nodes, {} calls, stream_len {}",
        recorded.graph.nodes.len(),
        recorded.claims.len(),
        recorded.stream_len
    );
}
