// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The compiler's rejections (`circuit::compile`):
//! kinds of recorded graph it would otherwise compile into a circuit that does not constrain what the graph means,
//! each refused with its message, and a small well-formed graph at each check's boundary still compiled, its circuit
//! holding on its witness and every node's limbs the evaluator's values.
//!
//! - a read never hashed that is not a 24-byte scalar (a root's 16-byte half, a 4-byte integer): its free limbs would
//!   leave the high limbs unconstrained, while the graph's are zero;
//! - a bit field of a 24-byte read: the circuit's field could take bits past the low limb, which `E::bits` ignores;
//! - an empty hashed read (the recorder cannot make one: the graph is built by hand);
//! - a graph not well typed (by hand): node 0 not the seed, a hash of an element, a sum of a state.
//!
//! Each wide challenge `k` of a draw and its square, as a claim's elements, prove and verify in rows of 8 and of 32.
//!
//! `cargo test --release -p leanvm_rec_2 --test compile_rejects`

mod support;

use support::deep;

use leanvm_rec_2::circuit::compile::{Compiled, Inputs, LOG_WIDTH, S32_LOG_WIDTH, pi2};
use leanvm_rec_2::eval::evaluate;
use leanvm_rec_2::inner::Recording;
use leanvm_rec_2::pi2::prover::{self, Setup, claims_hold, open, prove, verify_openings};
use leanvm_rec_2::pi2::verifier::Spec;
use leanvm_rec_2::pi2::{adapt, contract};
use leanvm_statement::evm::codegen::{Claim, Word};
use leanvm_statement::evm::record::{Graph, Node, Recorder, Sym, record};
use leanvm_statement::field::K;
use leanvm_statement::scalar::Scalar;
use leanvm_statement::transcript::{Channel, WIDE_MAX, chain_seed};

const PUBLIC: [u8; 32] = [3; 32];
const NAME: &[u8] = b"compile-rejects";
const IV: [u8; 40] = [0x11; 40];

/// A claim on the root at stream byte `at`, its point and value nodes.
fn claim(at: usize, point: Vec<Sym>, value: Sym) -> Claim {
    Claim {
        root: [Word::Stream(at), Word::Stream(at + 32)],
        point: point.into_iter().map(|s| Word::Node(s.0)).collect(),
        value: Word::Node(value.0),
    }
}

fn recorded(graph: Graph, claims: Vec<Claim>, stream_len: usize, roots_at: [usize; 2]) -> Recording {
    Recording {
        graph,
        stream_len,
        roots_at: roots_at.to_vec(),
        claims,
        name: NAME,
        iv: IV,
    }
}

/// A small verifier on the recorder's symbol: two roots and a scalar read, a challenge `c` (so all three are hashed),
/// then `rest` (more reads and challenges), whose outputs are the first claim's point after `c`. No zero check, so the
/// circuit holds on any stream.
fn small(rest: impl FnOnce(&mut Recorder) -> Vec<Sym>) -> Recording {
    let ((stream_len, roots_at, claims), graph) = record(|| {
        let mut r = Recorder::new();
        r.next_root().unwrap();
        r.next_root().unwrap();
        let a = r.next_scalar().unwrap();
        let c = r.sample();
        let mut outputs = vec![c];
        outputs.extend(rest(&mut r));
        let roots_at = [r.roots[0] as usize, r.roots[1] as usize];
        let claims = vec![claim(roots_at[0], outputs, a), claim(roots_at[1], vec![c], a * c)];
        (r.cursor as usize, roots_at, claims)
    });
    recorded(graph, claims, stream_len, roots_at)
}

fn stream(recorded: &Recording) -> Vec<u8> {
    (0..recorded.stream_len).map(|i| (i * 37 + 11) as u8).collect()
}

fn compile(recorded: &Recording) -> Compiled {
    compile_at(recorded, LOG_WIDTH)
}

fn compile_at(recorded: &Recording, log_width: u8) -> Compiled {
    let stream = stream(recorded);
    pi2(
        recorded,
        &Inputs {
            public: PUBLIC,
            stream: &stream,
        },
        log_width,
    )
}

#[test]
#[should_panic(expected = "a read never hashed is a 24-byte scalar")]
fn rejects_a_root_never_hashed() {
    // A root read after the last challenge: two 16-byte reads, never hashed, its halves a point's coordinates.
    deep(|| {
        compile(&small(|r| r.next_root().unwrap().to_vec()));
    });
}

#[test]
#[should_panic(expected = "a read never hashed is a 24-byte scalar")]
fn rejects_an_integer_never_hashed() {
    // A 4-byte integer read after the last challenge, a point's coordinate.
    deep(|| {
        compile(&small(|r| vec![r.next_integer(4).unwrap()]));
    });
}

#[test]
#[should_panic(expected = "a bit field of an integer of at most 8 bytes")]
fn rejects_a_bit_field_of_a_scalar() {
    // `x`'s low 4 bits, `x` a 24-byte scalar hashed by the challenge after it (live, so `x` is hashed).
    deep(|| {
        compile(&small(|r| {
            let x = r.next_scalar().unwrap();
            let d = r.sample();
            vec![x.bits(0, 4), d]
        }));
    });
}

#[test]
#[should_panic(expected = "a hashed read is not empty")]
fn rejects_an_empty_read() {
    // By hand: two roots' halves at bytes 0..64 with an empty read at byte 32 between them, all hashed by the
    // challenge's hash of bytes 0..64; the empty read and the challenge are the openings' words.
    deep(|| {
        let mut graph = Graph::default();
        graph.nodes.extend([
            Node::Seed,
            Node::Input { offset: 0, len: 16 },
            Node::Input { offset: 16, len: 16 },
            Node::Input { offset: 32, len: 0 },
            Node::Input { offset: 32, len: 16 },
            Node::Input { offset: 48, len: 16 },
            Node::Hash(0, 0, 64),
            Node::Low(6),
        ]);
        let (empty, c) = (Sym(3), Sym(7));
        let claims = vec![claim(0, vec![c, empty], c), claim(32, vec![c], c)];
        compile(&recorded(graph, claims, 64, [0, 32]));
    });
}

/// A graph by hand, its claims empty: the compiler panics before reading them.
fn by_hand(nodes: &[Node]) -> Recording {
    let mut graph = Graph::default();
    graph.nodes.extend_from_slice(nodes);
    recorded(graph, vec![], 64, [0, 32])
}

#[test]
#[should_panic(expected = "node 0 is the seed")]
fn rejects_a_graph_not_seeded_first() {
    deep(|| {
        compile(&by_hand(&[Node::Input { offset: 0, len: 24 }, Node::Seed]));
    });
}

#[test]
#[should_panic(expected = "a hash or a challenge reads a state")]
fn rejects_a_hash_of_an_element() {
    deep(|| {
        compile(&by_hand(&[
            Node::Seed,
            Node::Input { offset: 0, len: 24 },
            Node::Hash(1, 0, 24),
        ]));
    });
}

#[test]
#[should_panic(expected = "a sum or a product reads elements")]
fn rejects_a_sum_of_a_state() {
    deep(|| {
        compile(&by_hand(&[
            Node::Seed,
            Node::Input { offset: 0, len: 24 },
            Node::Add(0, 1),
        ]));
    });
}

#[test]
fn compiles_the_boundary_cases() {
    // Each check's boundary, accepted: hashed integers of 1 and 8 bytes, bit fields of the 8-byte one (a single bit,
    // the top bits of its low limb), a root's hashed halves, and a 24-byte scalar never hashed.
    deep(|| {
        let recorded = small(|r| {
            let one = r.next_integer(1).unwrap();
            let eight = r.next_integer(8).unwrap();
            let root = r.next_root().unwrap();
            let d = r.sample();
            let late = r.next_scalar().unwrap();
            vec![one, eight.bits(0, 1), eight.bits(60, 4), root[0], root[1], d, late]
        });
        let c = compile(&recorded);
        assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
        // Every live node's limbs are the evaluator's value.
        let stream = stream(&recorded);
        let seed = chain_seed(&[NAME, &c.inner_iv, &PUBLIC]);
        let values = evaluate(&c.expanded, seed, &PUBLIC, &stream);
        for (&id, limbs) in &c.limbs {
            let x = values[id as usize].e();
            assert_eq!(
                limbs.map(|l| c.finished.words[l as usize]),
                [K(x.c0), K(x.c1), K(x.c2)],
                "the limbs of node {id} ({:?})",
                c.expanded.nodes[id as usize]
            );
        }
        let read = |len: u8| {
            c.limbs
                .keys()
                .any(|&id| matches!(c.expanded.nodes[id as usize], Node::Input { len: l, .. } if l == len))
        };
        assert!([1, 8, 16, 24].into_iter().all(read), "every read's length compiled");
    });
}

#[test]
fn wide_challenges_are_claim_elements() {
    deep(|| {
        for log_width in [LOG_WIDTH, S32_LOG_WIDTH] {
            for k in 1..WIDE_MAX {
                // The challenge itself (its hashed bits) and its square (its limbs).
                let wide = |r: &mut Recorder| {
                    let w = r.sample_wide(k + 1)[k];
                    vec![w, w * w]
                };
                let c = compile_at(&small(wide), log_width);
                assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
                let circuit = adapt::adapt(&c.finished.circuit);
                let (spec, setup) = (Spec::of(&circuit), Setup::new(&circuit));
                let iv = prover::iv(&c.inner_iv, &circuit.digest(), &setup.root(), circuit.log_n);
                let (statement, values) = adapt::public_values(&c.public);
                let claim = contract::claim_of(&statement);
                let witness = adapt::witness(&c.finished.witness);
                let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
                assert!(claims_hold(&proved, &setup).into_iter().all(|h| h), "{log_width} {k}");
                let (reduced, roots, openings) = open(proved, &setup);
                assert_eq!(
                    verify_openings(circuit.log_n, &reduced, &roots, &setup.root(), &openings),
                    Ok(())
                );
            }
        }
    });
}
