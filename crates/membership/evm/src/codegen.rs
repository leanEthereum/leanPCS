// Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
// file crates/membership/evm/src/codegen.rs; new here: the entry by calldata's length (no selector), the compilation and
// the assembly now `crates/evm_link`'s (`front`, `assemble`), this file the code of each node, the entry and the
// outputs; with leanPCS, 40-byte roots; since 2026-12-19 (`docs/frame.md`) the PIOP contract of a leanPCS
// proof frame: its input the frame's resolved claim and transcript, the circuit's commitment in its code, and the
// statement `pcs_statement` of its claims returned (`evm_link::Item::Statement`); the transcript's chain
// SHAKE256-320 on EIP-8563's `KECCAKF1600` (`evm_link::sponge`), its state in a sponge buffer of memory.
// MIT OR Apache-2.0; see AGENTS.md.
//! A recorded graph as EVM bytecode: straight-line code, a value used once left on the stack and a shared one
//! kept in a memory slot, which is reused after its last read.

use evm_link::front::{self, Check, Dag, Piece, Source};
use evm_link::op::{
    AND, CALLDATACOPY, CALLDATALOAD, CALLDATASIZE, CALLVALUE, DUP1, DUP2, FIELD_MUL, MLOAD, MSTORE, OR, POP, PUSH0,
    SHL, SHR, SWAP1, XOR, push, push_usize, word,
};
use evm_link::sponge::{self, SHAKE_PAD};
use evm_link::{LeanClaimWords, Options, StatementSpec};

use crate::record::{Graph, Node};

/// The transcript's memory, below the slots (`quotient::transcript`: a SHAKE256-320 chain): the seed's label (the name,
/// the circuit's commitment, the resolved claim: from `32 − L` to 194), read in place (`evm_link::sponge::absorb`
/// reads 31 bytes past a message and writes none of it: the padding is a constant); the sponge's state, 200 bytes at
/// [`STATE`], whose first 40 are the chain's state from one hash to the next; a chain message (the state, then the
/// scalars' words) at [`MESSAGE`], read likewise, within the transcript's memory.
const STATE: usize = 0x160;
const MESSAGE: usize = 0x240;
const TRANSCRIPT_MEMORY: usize = 0x380;

/// The longest transcript name the seed lays out: the low bytes of the word at 0.
const MAX_NAME: usize = 32;

/// The input's first bytes, the proof frame's resolved claim `k || m || piop || y || root`
/// (`quotient::statement::Statement::resolved_claim`): `k = 32` (the key the contract's address then 12 zero bytes,
/// an empty `piop_key`), `m = 80`.
pub const CLAIM_BYTES: usize = quotient::statement::RESOLVED_CLAIM_BYTES;
/// Where the input holds the key's `piop_key` (after the 20-byte address), and its bytes: zero, an empty key.
pub const PIOP_KEY_AT: usize = 2 + 20;
pub const PIOP_KEY_BYTES: usize = quotient::statement::KEY_BYTES - 20;
/// The claim's two length bytes, as one big-endian number.
pub const CLAIM_HEADER: usize = (quotient::statement::KEY_BYTES << 8) | quotient::statement::MSG_BYTES;
/// Where the input holds the statement's two words (the claim's `msg`).
pub const STATEMENT: usize = quotient::statement::MSG_AT;
/// Where the input holds the two commitments' 40-byte roots, the transcript's first bytes; the proof's other scalars
/// follow them.
pub const COMMITMENT: usize = CLAIM_BYTES;
/// The bytes of a root (leanPCS's, SHAKE256-320).
pub const ROOT_BYTES: usize = evm_link::wire::LEAN_ROOT_BYTES;
/// Where the input holds the proof's other scalars, and their bytes each.
pub const SCALARS: usize = COMMITMENT + 2 * ROOT_BYTES;
pub const SCALAR_BYTES: usize = evm_link::wire::ELEMENT_BYTES;

/// A word the contract writes to its output region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    /// A recorded value.
    Node(u32),
    /// The word of the input at this offset.
    Calldata(usize),
    /// A constant of the code: one of the circuit's commitment's two words, `0` (`root[0..32]`) or `1`
    /// (`root[32..40] || ood`); distinct words even where their bytes are equal.
    Index(u8, [u8; 32]),
}

/// What the contract does with its output region, once written.
pub enum Ending {
    /// Return it.
    Return,
    /// Return the EIP draft's `pcs_statement` of these leanPCS claims, their fields words of the region
    /// (`evm_link::Item::Statement`): 40 bytes.
    Statement(Vec<LeanClaimWords>),
}

/// No tags: this contract's gas is not broken down by phase.
const UNTAGGED: &str = "";

/// The graph and what its seed reads: the code of each node.
struct Nodes<'a> {
    graph: &'a Graph,
    /// The transcript's name, the label's first bytes.
    name: &'a [u8],
    /// The circuit's commitment, its two words.
    index: [[u8; 32]; 2],
}

impl Dag for Nodes<'_> {
    fn len(&self) -> usize {
        self.graph.nodes.len()
    }

    fn operands(&self, id: u32) -> Vec<u32> {
        match self.graph.nodes[id as usize] {
            Node::Add(a, b) | Node::Mul(a, b) => vec![a, b],
            Node::Hash(state, scalars, n) => [&[state][..], &scalars[..n as usize]].concat(),
            Node::Frobenius(a) | Node::Low(a) => vec![a],
            _ => vec![],
        }
    }

    fn commutative(&self, id: u32) -> bool {
        matches!(self.graph.nodes[id as usize], Node::Add(..) | Node::Mul(..))
    }

    fn is_const(&self, id: u32) -> bool {
        matches!(self.graph.nodes[id as usize], Node::Const(_))
    }

    fn code(&self, id: u32) -> Vec<Piece> {
        let bytes = |bytes: &[&[u8]]| Piece::Code(bytes.concat());
        let read = |offset: usize| Piece::Calldata { offset, len: 32 };
        match self.graph.nodes[id as usize] {
            Node::Const(limbs) => front::code(push(&word(limbs))),
            // A statement word: the eight bytes at `STATEMENT + 8 k`, the word's top.
            Node::Statement(k) => vec![
                read(STATEMENT + 8 * k as usize),
                bytes(&[&[CALLDATALOAD], &push_usize(192), &[SHR]]),
            ],
            // A root's two scalars (`quotient::transcript::root_halves`): its first 16 bytes, its last 24.
            Node::Root(k) => {
                let at = COMMITMENT + ROOT_BYTES * (k as usize / 2);
                let (offset, part) = if k % 2 == 0 {
                    (at, bytes(&[&push_usize(128), &[SHR]]))
                } else {
                    (at + 8, bytes(&[&push(&[0xff; 24]), &[AND]]))
                };
                vec![read(offset), bytes(&[&[CALLDATALOAD]]), part]
            }
            Node::Input(i) => vec![
                read(SCALARS + SCALAR_BYTES * i as usize),
                bytes(&[&[CALLDATALOAD], &push_usize(64), &[SHR]]),
            ],
            Node::Add(..) => front::code(vec![XOR]),
            Node::Mul(..) => front::code(vec![FIELD_MUL]),
            // `(c0, c1, c2)` to `(c0, c2, c1 + c2)`.
            Node::Frobenius(_) => {
                let low = push(&[0xff; 8]);
                front::code(
                    [
                        &[DUP1][..],
                        &push_usize(128),
                        &[SHR, DUP2],
                        &push_usize(64),
                        &[SHR],
                        &low,
                        &[AND, DUP2, XOR],
                        &push_usize(128),
                        &[SHL, SWAP1],
                        &push_usize(64),
                        &[SHL, OR, SWAP1],
                        &low,
                        &[AND, OR],
                    ]
                    .concat(),
                )
            }
            // The label: the name, the circuit's commitment (its 40-byte root and out-of-domain answer, two constants of
            // the code), then the resolved claim copied from the input, `L + 64 + 114` bytes from `32 − L` for a name
            // of `L` bytes. The name is the low `L` bytes of the word at 0; the commitment's words at 32 and 64, the
            // claim at 96. Its SHAKE256 left at `STATE`; the node's word the state's bytes `8 .. 40`.
            Node::Seed => {
                let name = self.name;
                let label = name.len() + 64 + CLAIM_BYTES;
                vec![
                    bytes(&[
                        &push(name),
                        &[PUSH0, MSTORE],
                        &push(&self.index[1]),
                        &push_usize(64),
                        &[MSTORE],
                        &push(&self.index[0]),
                        &push_usize(32),
                        &[MSTORE],
                        &push_usize(CLAIM_BYTES),
                    ]),
                    Piece::Calldata {
                        offset: 0,
                        len: CLAIM_BYTES,
                    },
                    bytes(&[
                        &push_usize(96),
                        &[CALLDATACOPY],
                        &sponge::absorb(MAX_NAME - name.len(), label, STATE, SHAKE_PAD),
                        &push_usize(STATE + 8),
                        &[MLOAD],
                    ]),
                ]
            }
            // The chain's step: the message, the state's 40 bytes (the sponge's first, as the step before left them:
            // the chain is linear, so no other hash runs in between) and the scalars' words, hashed into `STATE`.
            // Every operand reaches the stack before any is written; the state's word is dropped.
            Node::Hash(_, _, n) => {
                let n = n as usize;
                let mut code: Vec<u8> = (0..n)
                    .rev()
                    .flat_map(|k| [&push_usize(MESSAGE + 40 + 32 * k)[..], &[MSTORE]].concat())
                    .collect();
                code.push(POP);
                for at in [8, 0] {
                    code.extend(
                        [
                            &push_usize(STATE + at)[..],
                            &[MLOAD],
                            &push_usize(MESSAGE + at),
                            &[MSTORE],
                        ]
                        .concat(),
                    );
                }
                code.extend(sponge::absorb(MESSAGE, 40 + 32 * n, STATE, SHAKE_PAD));
                code.extend([&push_usize(STATE + 8)[..], &[MLOAD]].concat());
                front::code(code)
            }
            Node::Low(_) => front::code([&push(&[0xff; 24])[..], &[AND]].concat()),
        }
    }

    fn tag(&self, _id: u32) -> Option<&'static str> {
        None
    }

    fn work(&self, _id: u32) -> u32 {
        3
    }
}

/// A contract, and what one call of it executes: its code is straight-line, so every instruction runs once.
#[derive(Clone)]
pub struct Contract {
    pub code: Vec<u8>,
    pub field_muls: usize,
    /// The transcript's SHAKE256-320 hashes (the seed and the chain's steps), and their `KECCAKF1600`s.
    pub hashes: usize,
    pub permutations: usize,
    /// Memory it touches, in words.
    pub memory_words: usize,
}

/// The contract, its transcript named `name` (the label's first bytes, 1 to 32 of them), for the circuit committed as
/// `index` (its two words, constants of the code). Its input is the proof frame's resolved claim ([`CLAIM_BYTES`]:
/// `32 || 64 || piop || y || root`) then the transcript: the commitments' roots and `inputs` scalars of the proof, of
/// `SCALAR_BYTES` each. It reverts on input of another length, on value, or on a claim whose two length bytes are not
/// `32, 64`, unless every node of `graph.nonzero` is nonzero (checked after the entry's checks); else it writes
/// `outputs` to a region of fresh memory, one word each, and ends as `ending` says. It reads no storage and makes no
/// call: it runs in EIP-8141's pure context.
pub fn compile(
    name: &[u8],
    graph: &Graph,
    outputs: &[Word],
    ending: &Ending,
    inputs: usize,
    index: [[u8; 32]; 2],
) -> Contract {
    assert!(
        (1..=MAX_NAME).contains(&name.len()),
        "a transcript name of 1 to 32 bytes"
    );
    let calldata_len = SCALARS + SCALAR_BYTES * inputs;
    let words = outputs
        .iter()
        .map(|word| match *word {
            Word::Node(id) => front::Word::Node(id),
            Word::Calldata(offset) => front::Word::Code(
                vec![Piece::Calldata { offset, len: 32 }, Piece::Code(vec![CALLDATALOAD])],
                UNTAGGED,
            ),
            Word::Index(_, bytes) => front::Word::Const(bytes),
        })
        .collect();
    // The chain is linear, which the `Hash` nodes' code assumes (each reads its state from `STATE`, where the step
    // before left it): one `Seed`, first, each `Hash` of the `Seed` or `Hash` before it, so each state hashed once.
    let mut last = None;
    for (id, node) in graph.nodes.iter().enumerate() {
        match *node {
            Node::Seed => assert!(last.replace(id as u32).is_none(), "one seed, before every hash"),
            Node::Hash(state, _, _) => {
                assert_eq!(last.replace(id as u32), Some(state), "each hash of the state before it")
            }
            _ => {}
        }
    }
    let absorbed = graph.nodes.iter().map(|node| match node {
        Node::Hash(_, _, n) => *n as usize,
        _ => 0,
    });
    assert!(
        MESSAGE + sponge::message_extent(40 + 32 * absorbed.max().unwrap_or(0)) <= TRANSCRIPT_MEMORY,
        "a chain message within the transcript's memory"
    );
    // Not a call of the verifier: input of another length, value, a claim of other lengths than `32, 64`, or a
    // nonempty `piop_key` (the key's 12 bytes after the address, `22..34`, not all zero).
    let entry = [
        &[CALLDATASIZE][..],
        &push_usize(calldata_len),
        &[XOR, CALLVALUE, OR, PUSH0, CALLDATALOAD],
        &push_usize(240),
        &[SHR],
        &push_usize(CLAIM_HEADER),
        &[XOR, OR],
        &push_usize(PIOP_KEY_AT),
        &[CALLDATALOAD],
        &push_usize(256 - 8 * PIOP_KEY_BYTES),
        &[SHR, OR],
    ]
    .concat();
    let source = Source {
        dag: &Nodes { graph, name, index },
        entry,
        entry_tag: UNTAGGED,
        checks: graph.nonzero.iter().map(|&id| (id, Check::Nonzero)).collect(),
        outputs: words,
        statement: match ending {
            Ending::Return => None,
            Ending::Statement(claims) => Some(StatementSpec {
                given: None,
                claims: claims.clone(),
            }),
        },
        outputs_tag: UNTAGGED,
        scratch: TRANSCRIPT_MEMORY,
    };
    let compiled = front::compile(&source);
    let assembled = evm_link::assemble(&compiled.program, &Options::default());
    let used = |of: &dyn Fn(Node) -> bool| {
        (graph.nodes.iter().zip(&compiled.uses))
            .filter(|&(&node, &uses)| uses > 0 && of(node))
            .count()
    };
    Contract {
        code: assembled.code,
        field_muls: used(&|node| matches!(node, Node::Mul(..))),
        hashes: used(&|node| matches!(node, Node::Hash(..) | Node::Seed)),
        permutations: (graph.nodes.iter().zip(&compiled.uses))
            .filter(|&(_, &uses)| uses > 0)
            .map(|(node, _)| match *node {
                Node::Seed => sponge::padded_len(name.len() + 64 + CLAIM_BYTES) / sponge::RATE,
                Node::Hash(_, _, n) => sponge::padded_len(40 + 32 * n as usize) / sponge::RATE,
                _ => 0,
            })
            .sum(),
        memory_words: assembled.memory_words,
    }
}
