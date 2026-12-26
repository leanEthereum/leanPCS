// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The deployed contract's recorded graph in `formal/Spec/Evm`'s language, with calldata and what the contract returns
//! on each, for `lake exe evm-graph-diff` (`formal/Proofs/all/Test/EvmGraph.lean`): the Lean's `Spec.Evm.run` of
//! the graph must return exactly what the bytecode returns (revm, the pure context).
//!
//! The graph is [`crate::v5z::contract`]'s (`deployed`), its nodes as `Spec.Evm.Node`s (`Statement`, `Root`, `Input`
//! as calldata reads at their absolute offsets, `Seed` as `shakeSeed`, `Hash` as `shakeAbsorb`); the seed's prefix is
//! the transcript's name and the circuit's commitment's two words, then the resolved claim. Run with
//! `LEAN_EVM_GRAPH=<file>` (ignored: it proves a full-size proof); the file is a test input, not checked in.

use evm_link::machine::Chain;
use quotient::circuit::{LOG_ROWS, membership, membership_inputs};
use quotient::statement::{DEPTH, KEY_BYTES, MSG_BYTES, Secret, key_of};
use quotient::v5z::NAME;
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::prover::prove_with_seed_insecure;
use quotient::v5z::verifier::stream;
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::Address;

use crate::codegen::{CLAIM_BYTES, COMMITMENT, Ending, ROOT_BYTES, SCALAR_BYTES, SCALARS, STATEMENT, Word};
use crate::record::Node;
use crate::v5z::{INPUT_LEN, contract, deployed, index_words, input};

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A word of the contract's outputs: `n<node>`, `c<32 bytes>`, `d<calldata offset>`.
pub(crate) fn word(w: &Word) -> String {
    match w {
        Word::Node(id) => format!("n{id}"),
        Word::Calldata(offset) => format!("d{offset}"),
        Word::Index(_, bytes) => format!("c{}", hex(bytes)),
    }
}

/// A node as `Spec.Evm.Node` (`crate::codegen`'s `Dag::code`).
pub(crate) fn node(n: &Node) -> String {
    match *n {
        Node::Const([c0, c1, c2]) => format!("c {c0} {c1} {c2}"),
        Node::Statement(k) => format!("d {} 8", STATEMENT + 8 * k as usize),
        Node::Root(k) => {
            let at = COMMITMENT + ROOT_BYTES * (k as usize / 2);
            if k % 2 == 0 {
                format!("d {at} 16")
            } else {
                format!("d {} 24", at + 16)
            }
        }
        Node::Input(i) => format!("d {} {SCALAR_BYTES}", SCALARS + SCALAR_BYTES * i as usize),
        Node::Add(a, b) => format!("+ {a} {b}"),
        Node::Mul(a, b) => format!("* {a} {b}"),
        Node::Frobenius(a) => format!("f {a}"),
        Node::Seed => "S".into(),
        Node::Hash(state, scalars, n) => {
            let ops: Vec<String> = scalars[..n as usize].iter().map(u32::to_string).collect();
            format!("A {state} {}", ops.join(" ")).trim_end().into()
        }
        Node::Low(h) => format!("l {h}"),
    }
}

#[test]
#[ignore = "writes LEAN_EVM_GRAPH: a full-size proof"]
fn write_lean_evm_graph() {
    let Some(path) = std::env::var_os("LEAN_EVM_GRAPH") else {
        return;
    };
    let circuit = HalfCircuit::of(&membership());
    let index = Index::new(&circuit);
    let commitment = index.commitment();
    let recorded = deployed(LOG_ROWS, &commitment);
    let Ending::Statement(claims) = &recorded.ending else {
        panic!("the deployed contract returns a statement")
    };
    let words = index_words(&commitment);
    let mut out = String::new();
    out.push_str(&format!("nodes {}\n", recorded.graph.nodes.len()));
    for n in &recorded.graph.nodes {
        out.push_str(&node(n));
        out.push('\n');
    }
    out.push_str("kernels 0\nzero\n");
    let nonzero: Vec<String> = recorded.graph.nonzero.iter().map(u32::to_string).collect();
    out.push_str(&format!("nonzero {}\n", nonzero.join(" ")).replace("nonzero \n", "nonzero\n"));
    out.push_str("given 0 0\n");
    out.push_str(&format!("claims {}\n", claims.len()));
    for c in claims {
        let o = &recorded.outputs;
        let point: Vec<String> = c.point.iter().map(|&k| word(&o[k])).collect();
        out.push_str(&format!(
            "{} {} {} {} {}\n",
            word(&o[c.root[0]]),
            word(&o[c.root[1]]),
            word(&o[c.ood]),
            word(&o[c.value]),
            point.join(" ")
        ));
    }
    out.push_str(&format!("seed {}\n", hex(&[NAME, &words[0], &words[1]].concat())));
    out.push_str(&format!(
        "seedLen {CLAIM_BYTES}\nkey {KEY_BYTES}\nmsg {MSG_BYTES}\ninputLen {INPUT_LEN}\n"
    ));

    // An honest proof, and calldata around it.
    let mut rng = StdRng::seed_from_u64(0x1ea4);
    let piop = Address::new([0x5c; 20]);
    let secret = Secret {
        x: std::array::from_fn(|_| rng.next_u64() as u8),
        siblings: std::array::from_fn::<_, DEPTH, _>(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
        directions: 0x5A3C_96F0,
    };
    let statement = secret.statement_for(key_of(piop.0.0));
    let cells = membership().cells(&membership_inputs(&secret));
    let proved = prove_with_seed_insecure(&circuit, &index, &commitment, &statement, &cells, &[7; 32]);
    let honest = input(&statement, &proved.proof).unwrap();
    let mut cases = vec![honest.clone()];
    for byte in (2..INPUT_LEN).step_by(13) {
        let mut other = honest.clone();
        other[byte] ^= 1 << (byte % 8);
        cases.push(other);
    }
    for _ in 0..4 {
        let mut other = honest.clone();
        for b in &mut other[CLAIM_BYTES..] {
            *b = rng.next_u64() as u8;
        }
        cases.push(other);
    }
    // The degenerate proof (a nonzero check fails), the entry's checks, other lengths.
    let mut degenerate = proved.proof.clone();
    degenerate.stream[stream::NEXT] =
        crate::adversarial::degenerate_next_u(&commitment, &statement, &proved.proof, LOG_ROWS);
    cases.push(input(&statement, &degenerate).unwrap());
    for (k, m) in [(40u8, 32u8), (20, 40), (32, 64), (32, 0x29), (0, 0)] {
        let mut other = honest.clone();
        other[..2].copy_from_slice(&[k, m]);
        cases.push(other);
    }
    for at in [22, 33] {
        let mut other = honest.clone();
        other[at] = 1;
        cases.push(other);
    }
    for len in [0, 74, INPUT_LEN - 1, INPUT_LEN + 1] {
        let mut other = honest.clone();
        other.resize(len, 0);
        cases.push(other);
    }
    let mut chain = Chain::default();
    chain.install(piop, &contract(LOG_ROWS, &commitment).code);
    out.push_str(&format!("cases {}\n", cases.len()));
    for case in &cases {
        let output = chain.execute_pure(piop, case, 10_000_000).output;
        let output = output.as_deref().map_or("-".into(), hex);
        out.push_str(&format!("{} {}\n", hex(case), output));
    }
    std::fs::write(path, out).expect("write the graph");
}
