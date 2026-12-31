// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The release of π2 on M for the Lean runner `pi2-release-check` (`formal/tools`), for the prepared guest at `LEANVM_GUEST`. In D8t's rows of 8 and S32's rows of 32 it sets the pipeline up and writes π2's setup commitment (the root of `σ`) and its contract's graph (`contract::record_verifier`, its claims `contract::calls`) as the Lean module `LeanPCS.Spec.Inner.Release.<Guest>` (`<Guest>.lean`, the guest's file name with a capital first letter), the nodes as `LeanPCS.Spec.Evm.Node`s with absolute calldata offsets.
//!
//! For the runners `evm-graph-diff` and `pi2-differential` (`formal/Proofs/all`) it also proves the guest in each fold and writes `d8t.evm` and `s32.evm`: the contract graph and the contract's return on revm for the input of the real proof and for changed inputs.
//!
//! `LEAN_RELEASE_OUT=dir LEANVM_GUEST=<prepared guest> cargo test --release -p leanvm_rec --test lean_release_data -- --ignored --nocapture`

mod support;

use std::iter::once;
use std::path::Path;

use leanvm_rec::circuit::compile::{LOG_WIDTH, S32_LOG_WIDTH};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::circuit::Read;
use leanvm_rec::pi2::contract::{
    AMPLE, Instance, Recorded, STREAM_AT, calldata, calls, chain, claim_of, record_verifier,
};
use leanvm_rec::pi2::verifier::{KEY_BYTES, MSG_BYTES};
use leanvm_rec::pipeline::{CAPACITY, Guest, Options, Pipeline};
use leanvm_statement::evm::codegen::{Claim, Word};
use leanvm_statement::evm::machine::VERIFIER;
use leanvm_statement::evm::record::Node;
use support::{deep, hex, word_hex};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

/// Where the resolved claim's message (M's public input) starts.
const MSG_AT: usize = 2 + KEY_BYTES;

/// Nodes per Lean definition, so that each elaborates fast.
const CHUNK: usize = 512;

/// The items joined by commas from column `first`, the next lines at `indent`, each line at most 120 columns.
fn wrap(items: impl IntoIterator<Item = String>, first: usize, indent: usize) -> String {
    let mut out = String::new();
    let mut column = first;
    for (i, item) in items.into_iter().enumerate() {
        if i > 0 && column + item.len() + 4 > 120 {
            out += &format!(",\n{}", " ".repeat(indent));
            column = indent;
        } else if i > 0 {
            out += ", ";
            column += 2;
        }
        out += &item;
        column += item.len();
    }
    out
}

fn bytes(b: &[u8], first: usize, indent: usize) -> String {
    format!("[{}]", wrap(b.iter().map(|x| format!("0x{x:02x}")), first + 1, indent))
}

fn node(n: &Node) -> String {
    match *n {
        Node::Const([c0, c1, c2]) => format!(".const ⟨.ofLane {c0}, .ofLane {c1}, .ofLane {c2}⟩"),
        Node::Statement(k) => format!(".calldata {} 8", MSG_AT + 8 * k as usize),
        Node::Input { offset, len } => format!(".calldata {} {len}", STREAM_AT + offset as usize),
        Node::Add(a, b) => format!(".add {a} {b}"),
        Node::Mul(a, b) => format!(".mul {a} {b}"),
        Node::Seed => ".shakeSeed".into(),
        Node::Hash(s, from, to) => format!(".hash {s} {} {}", STREAM_AT + from as usize, STREAM_AT + to as usize),
        Node::Low(h) => format!(".low {h}"),
        Node::Wide(h, k) => format!(".wide {h} {k}"),
        Node::Bits(v, shift, width) => format!(".bits {v} {shift} {width}"),
    }
}

fn word(w: &Word) -> String {
    match w {
        Word::Node(id) => format!(".node {id}"),
        Word::Stream(offset) => format!(".calldata {}", STREAM_AT + offset),
        Word::Const(bytes) => format!(".const 0x{}", word_hex(bytes)),
    }
}

/// A node in the format of `evm-graph-diff`.
fn text_node(n: &Node) -> String {
    match *n {
        Node::Const([c0, c1, c2]) => format!("c {c0} {c1} {c2}"),
        Node::Statement(k) => format!("d {} 8", MSG_AT + 8 * k as usize),
        Node::Input { offset, len } => format!("d {} {len}", STREAM_AT + offset as usize),
        Node::Add(a, b) => format!("+ {a} {b}"),
        Node::Mul(a, b) => format!("* {a} {b}"),
        Node::Seed => "S".into(),
        Node::Hash(s, from, to) => format!("h {s} {} {}", STREAM_AT + from as usize, STREAM_AT + to as usize),
        Node::Low(h) => format!("l {h}"),
        Node::Wide(h, k) => format!("w {h} {k}"),
        Node::Bits(v, shift, width) => format!("b {v} {shift} {width}"),
    }
}

/// A word in the format of `evm-graph-diff`.
fn text_word(w: &Word) -> String {
    match w {
        Word::Node(id) => format!("n{id}"),
        Word::Stream(offset) => format!("d{}", STREAM_AT + offset),
        Word::Const(bytes) => format!("c{}", hex(bytes)),
    }
}

/// The input of the real proof, then the input with one bit flipped in the message, in the key, in M's first claim
/// hash, in `W`'s root, in `Q`'s root, in the first value after the roots and in the last value, then the input cut by
/// one byte.
fn cases(input: &[u8], recorded: &Recorded) -> Vec<Vec<u8>> {
    let &[witness, quotient] = &recorded.roots_at[..] else {
        panic!("the roots of W and Q only")
    };
    let flips = [
        MSG_AT,
        MSG_AT - 1,
        STREAM_AT,
        STREAM_AT + witness,
        STREAM_AT + quotient + 39,
        STREAM_AT + quotient + 40,
        input.len() - 1,
    ];
    let flipped = flips.map(|at| {
        let mut case = input.to_vec();
        case[at] ^= 1;
        case
    });
    let cut = input[..input.len() - 1].to_vec();
    once(input.to_vec()).chain(flipped).chain(once(cut)).collect()
}

/// The contract graph and the cases with the contract's return on revm (`-` for a revert), in the format of
/// `evm-graph-diff`.
fn graph_text(inst: &Instance, recorded: &Recorded, claims: &[Claim], given: usize, cases: &[Vec<u8>]) -> String {
    let graph = &recorded.graph;
    let ids = |l: &[(u32, _)]| l.iter().map(|z| format!(" {}", z.0)).collect::<String>();
    let mut out = format!("nodes {}\n", graph.nodes.len());
    for n in &graph.nodes {
        out += &format!("{}\n", text_node(n));
    }
    out += &format!(
        "kernels 0\nzero{}\nnonzero{}\ngiven {STREAM_AT} {given}\nclaims {}\n",
        ids(&graph.zero),
        ids(&graph.nonzero),
        claims.len()
    );
    for c in claims {
        let point: Vec<String> = c.point.iter().map(text_word).collect();
        let (head, tail, value) = (text_word(&c.root[0]), text_word(&c.root[1]), text_word(&c.value));
        out += &format!("{head} {tail} {value} {}\n", point.join(" "));
    }
    out += &format!(
        "seed {}\nseedLen {STREAM_AT}\nkey {KEY_BYTES}\nmsg {MSG_BYTES}\ninputLen {}\ncases {}\n",
        hex(&[inst.spec.name(), &inst.iv[..]].concat()),
        STREAM_AT + recorded.stream_len,
        cases.len()
    );
    let chain = chain(inst, recorded);
    for case in cases {
        let output = chain.execute_pure(VERIFIER, case, AMPLE).output;
        out += &format!("{} {}\n", hex(case), output.as_deref().map_or("-".into(), hex));
    }
    out
}

/// One fold's definitions (its nodes and its graph, named after `name`) and its root of `σ`, as Lean. It writes the
/// fold's contract graph with the cases of a real proof to `dir/<name>.evm`.
fn fold_lean(guest: &Guest, name: &str, log_width: u8, dir: &Path) -> (String, String) {
    let options = Options {
        log_width,
        fast: false,
        files: false,
    };
    let (pipeline, pass) = Pipeline::new_proving(guest, CAPACITY, options).expect("a run within the capacity");
    assert!(pipeline.frame(&pass).1, "LEANPCS_VERIFIER accepts the real proof");
    let inst = pipeline.pi2.instance();
    let recorded = record_verifier(&pipeline.pi2.spec);
    let graph = &recorded.graph;
    let claims = calls(&inst, &recorded);
    let given = inst.spec.reads.iter().filter(|r| **r == Read::Hash).count();
    let (public_input, _) = adapt::public_values(&pass.public2);
    let input = calldata(&claim_of(&public_input), &pass.stream2);
    let text = graph_text(&inst, &recorded, &claims, given, &cases(&input, &recorded));
    std::fs::write(dir.join(format!("{name}.evm")), text).expect("the graph file");
    println!(
        "{name}: {} nodes, {} claims, stream {} bytes",
        graph.nodes.len(),
        claims.len(),
        recorded.stream_len
    );
    let chunks: Vec<String> = (graph.nodes.chunks(CHUNK).enumerate())
        .map(|(k, chunk)| {
            let nodes: Vec<String> = chunk.iter().map(|n| format!("  {}", node(n))).collect();
            let at = k * CHUNK;
            let to = at + chunk.len();
            format!(
                "/-- {name}'s nodes {at}..{to}. -/\ndef {name}Nodes{k} : Array Node := #[\n{}]\n\n",
                nodes.join(",\n")
            )
        })
        .collect();
    let names: Vec<String> = (0..chunks.len()).map(|k| format!("{name}Nodes{k}")).collect();
    let claims: Vec<String> = (claims.iter())
        .map(|c| {
            let point = wrap(c.point.iter().map(word), 16, 8);
            let (head, tail, value) = (word(&c.root[0]), word(&c.root[1]), word(&c.value));
            format!("    {{ rootHead := {head},\n      rootTail := {tail},\n      point := [{point}],\n      value := {value} }}")
        })
        .collect();
    let ids = |l: &[(u32, _)]| wrap(l.iter().map(|z| z.0.to_string()), 14, 4);
    let seed = bytes(&[inst.spec.name(), &inst.iv[..]].concat(), 16, 4);
    let lean = format!(
        "{}/-- {name}'s contract graph. -/\ndef {name}Graph : Graph where\n  nodes := {}\n  kernels := #[]\n  \
         zero := [{}]\n  nonzero := [{}]\n  given := ({STREAM_AT}, {given})\n  claims := [\n{}]\n  seedPrefix := {seed}\n  \
         seedLen := {STREAM_AT}\n  keyLen := {KEY_BYTES}\n  msgLen := {MSG_BYTES}\n  inputLen := {}\n\n",
        chunks.concat(),
        names.join(" ++ "),
        ids(&graph.zero),
        ids(&graph.nonzero),
        claims.join(",\n"),
        STREAM_AT + recorded.stream_len
    );
    let sigma = format!(
        "⟨Spec.LeanPcs.digestOfBytes {}⟩",
        bytes(&pipeline.pi2.setup.root(), 44, 6)
    );
    (lean, sigma)
}

#[test]
#[ignore = "needs LEANVM_GUEST and LEAN_RELEASE_OUT"]
fn release_data() {
    deep(|| {
        parallel::init();
        let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
        let guest = Guest::load(Path::new(&file)).expect("a prepared guest");
        let stem = Path::new(&file)
            .file_stem()
            .expect("a file")
            .to_string_lossy()
            .into_owned();
        let mut module = stem.clone();
        module[..1].make_ascii_uppercase();
        let dir = std::env::var_os("LEAN_RELEASE_OUT").expect("LEAN_RELEASE_OUT: the output directory");
        let dir = Path::new(&dir);
        std::fs::create_dir_all(dir).expect("the output directory");
        let (d8t, d8t_sigma) = fold_lean(&guest, "d8t", LOG_WIDTH, dir);
        let (s32, s32_sigma) = fold_lean(&guest, "s32", S32_LOG_WIDTH, dir);
        let program_iv = guest.program.bytecode().fiat_shamir_iv();
        let program_iv = program_iv
            .as_chunks::<8>()
            .0
            .iter()
            .map(|lane| format!("0x{:016x}", u64::from_le_bytes(*lane)))
            .collect::<Vec<_>>()
            .join(", ");
        let lean = format!(
            "-- Written by `crates/leanvm/rec/tests/lean_release_data.rs` (`LEAN_RELEASE_OUT`) on the guest `{stem}`.
module

public import LeanPCS.Spec.Evm.Graph
public import LeanPCS.Spec.Pi2.Verifier

@[expose] public section

namespace LeanPCS.Spec.Inner.Release.{module}

open Spec.Field Spec.Evm

/-- The program's Fiat-Shamir IV (`Bytecode::fiat_shamir_iv`). -/
def programIv : Spec.Keccak.Digest256 := #v[{program_iv}]

{d8t}{s32}/-- π2's setup commitment on M in a fold, the root of `σ` (`Pi2Setup::setup`). -/
def sigma : Spec.Pi2.Fold → Spec.LeanPcs.Commitment
  | .values => {d8t_sigma}
  | .block => {s32_sigma}

/-- π2's contract graph on M in a fold. -/
def contract : Spec.Pi2.Fold → Graph
  | .values => d8tGraph
  | .block => s32Graph

end LeanPCS.Spec.Inner.Release.{module}

end
"
        );
        std::fs::write(dir.join(format!("{module}.lean")), lean).expect("the module");
    })
}
