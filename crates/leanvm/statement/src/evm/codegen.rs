// Adapted from this repository's crates/membership/evm/src/codegen.rs (itself adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6): the same compilation of
// a recorded graph to straight-line code, a value used once left on the stack and a shared one kept in a memory slot
// reused after its last read; here for leanVM's verifier: the transcript absorbs runs of calldata, a check is of zero
// or of nonzero, commitments come from calldata or storage, every byte of code carries the phase it computes, and a
// measuring build that never reverts. The compilation and the assembly are now `crates/evm_link`'s (`front`, and
// `assemble`), this file the code of each node, the entry and the outputs. MIT OR Apache-2.0; see AGENTS.md.
//! A recorded graph as EVM bytecode, one contract ([`compile`]).

use evm_link::front::{self, Check, Dag, Piece, Source};
pub use evm_link::op::word;
use evm_link::op::{
    ADD, AND, CALLDATACOPY, CALLDATALOAD, CALLDATASIZE, CALLVALUE, FIELD_MUL, FRAMEDATALOAD, KECCAK256, MSTORE, OR, PUSH0, SHR,
    SLOAD, XOR,
    push, push_usize,
};
use evm_link::{Options, Program, Tags};

use crate::evm::record::{Graph, Node};
use crate::transcript::PAYLOAD_BYTES;

/// Calldata, no selector (the verifier is a contract's only entry): the public input's four 64-bit words (big-endian
/// each, word 0 first) at 0, the stream from [`STREAM_AT`], then a byte, the index of the transaction's frame of PCS
/// claims (a returning contract reads past it). A PIOP contract of the EIP draft's proof frame
/// ([`Entry::claim_key`], π2v10) has the resolved claim before the stream instead, and no index.
pub const STREAM_AT: usize = 32;

/// The phases of what is not the verifier's arithmetic.
pub const ENTRY: &str = "entry: length, no value";
pub const CALLS: &str = "claims: written, hashed, checked declared in the frame";
pub const ROOTS: &str = "claims: fixed commitments read (cold SLOAD)";
pub const MEASURE: &str = "measurement only (JUMPDEST after each check, subtracted)";

/// EIP-170's limit on a contract's code.
pub const MAX_CODE: usize = 24_576;

/// How the contract is entered and seeded.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The transcript's seed hashes this name (at most 32 bytes), the program's IV and the public input (or the
    /// resolved claim, [`Entry::claim_key`]).
    pub name: &'static [u8],
    pub iv: [u8; 32],
    /// Bytes of the stream.
    pub stream_len: usize,
    /// A check that fails jumps to the instruction after it instead of the revert, so that any calldata runs the whole
    /// code: the gas of a valid proof plus one (a `JUMPDEST`) per check.
    pub measure: bool,
    /// The frame words the seed hashes after the public input, and the graph's `Node::Frame(j, ..)` read: the payload of
    /// frame `frame[j]` after the frame of PCS claims calldata names (π2's: `K320` of the list of π1's claims hashed in
    /// its circuit, 40 bytes, [`PAYLOAD_BYTES`]; `docs/leanvm/rec/SPEC-REC.md` §2.4.6, `docs/night/listhash.md`).
    pub frame: Vec<u8>,
    /// A PIOP contract of the EIP draft's proof frame (π2v10, `docs/night/eipfaithful.md`): calldata is the resolved
    /// claim `k ‖ m ‖ key ‖ msg` (`k` this, `m = 32`: the message is the public input), then the stream, and no frame
    /// index; the seed hashes the whole claim, and the entry checks `k` and `m`. `None`: the public input at 0, the
    /// stream at [`STREAM_AT`], then the frame index.
    pub claim_key: Option<u8>,
}

impl Entry {
    /// Where calldata holds the public input: the resolved claim's message, or 0.
    pub fn input_at(&self) -> usize {
        self.claim_key.map_or(0, |k| 2 + k as usize)
    }

    /// Where calldata holds the stream; the seed hashes calldata's bytes before it (the public input, or the claim).
    pub fn stream_at(&self) -> usize {
        self.input_at() + 32
    }

    /// The calldata's length.
    pub fn calldata_len(&self) -> usize {
        self.stream_at() + self.stream_len + usize::from(self.claim_key.is_none())
    }

    /// Bytes the seed hashes: the name, the IV, the bytes before the stream and the frame words.
    fn seed_len(&self) -> usize {
        self.name.len() + 32 + self.stream_at() + PAYLOAD_BYTES * self.frame.len()
    }
    /// The code pushing word `k` (0: its bytes `0..32`; 1: its bytes `32..64`, of which `32..40` are the payload's) of
    /// the payload of frame `p` after the one calldata's last byte names (a frame's one payload, [`PAYLOAD_BYTES`]
    /// bytes after its scheme's byte).
    fn frame_word(&self, p: u8, k: usize) -> Vec<Piece> {
        assert!(self.claim_key.is_none(), "a proof frame's PIOP reads no frame of PCS claims");
        let last = STREAM_AT + self.stream_len;
        let at = evm_link::wire::PAYLOAD_AT + 32 * k;
        let mut code = [&[CALLDATALOAD][..], &push_usize(248), &[SHR]].concat();
        if p > 0 {
            code.extend(push_usize(p as usize));
            code.push(ADD);
        }
        code.extend([&push_usize(at)[..], &[FRAMEDATALOAD]].concat());
        vec![Piece::Calldata { offset: last, len: 1 }, Piece::Code(code)]
    }
}

/// A word the contract writes to its output region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    /// A recorded value.
    Node(u32),
    Const([u8; 32]),
    /// The word of the stream at this byte offset: a root's two 16-byte halves.
    Stream(usize),
    /// The word in this storage slot: a fixed commitment.
    Stored(u8),
}

/// A leanPCS claim (`crates/pcs_claim`'s `lean_pcs`) as the contract has its fields: the commitment's root (its first 32
/// bytes, then a word whose top 8 bytes are its last 8), its out-of-domain answer, the point's coordinates and the
/// value (elements, words with their top 64 bits zero), and the frame of PCS claims whose list it is in (counted from the
/// frame calldata names).
pub type Claim = evm_link::LeanClaim<Word>;

/// What the contract does once its checks pass.
pub enum Ending {
    /// Write the outputs and return them.
    Return,
    /// Revert unless the transaction declares these claims, each in the list of its frame of PCS claims (counted from
    /// the one calldata names; `evm_link::declared_lean_claims`: a frame's payload `K320` of its list), and the frames
    /// [`Entry::frame`] reads are frames of PCS claims; return the word 1. Their fields are written once each (claims
    /// sharing a point's coordinates write them once).
    Claims(Vec<Claim>),
    /// A PIOP contract of a leanPCS proof frame ([`Entry::claim_key`]; π2v10, `docs/night/eipfaithful.md`): return
    /// the EIP draft's `pcs_statement` (40 bytes, `evm_link::Item::Statement`) of the `given` claim hashes the stream
    /// starts with (40 bytes each, which the contract does not check: π2's circuit computes them), then of these
    /// claims, each packed from its fields' words and hashed.
    Statement { given: usize, claims: Vec<Claim> },
}

/// The graph, with how the contract is seeded: the code of each node.
struct Nodes<'a> {
    graph: &'a Graph,
    entry: &'a Entry,
}

impl Dag for Nodes<'_> {
    fn len(&self) -> usize {
        self.graph.nodes.len()
    }

    fn operands(&self, id: u32) -> Vec<u32> {
        match self.graph.nodes[id as usize] {
            Node::Add(a, b) | Node::Mul(a, b) => vec![a, b],
            Node::Hash(state, _, _)
            | Node::Low(state)
            | Node::Narrow(state)
            | Node::Wide(state, _)
            | Node::Bits(state, _, _) => vec![state],
            Node::RingWeight(kernel, _) => self.graph.kernels[kernel as usize].clone(),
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
        let read = |offset: usize, len: usize| Piece::Calldata { offset, len };
        match self.graph.nodes[id as usize] {
            Node::Const(limbs) => front::code(push(&word(limbs))),
            Node::Statement(k) => vec![
                read(self.entry.input_at() + 8 * k as usize, 32),
                bytes(&[&[CALLDATALOAD], &push_usize(192), &[SHR]]),
            ],
            // A frame payload's 64-bit word: payload `frame[j]`, its bytes `8l..8l+8`.
            Node::Frame(j, l) => {
                let l = l as usize;
                let mut code = self.entry.frame_word(self.entry.frame[j as usize], l / 4);
                code.push(bytes(&[&push_usize(64 * (3 - l % 4)), &[SHR]]));
                if !l.is_multiple_of(4) {
                    code.push(bytes(&[&push(&[0xff; 8]), &[AND]]));
                }
                code
            }
            Node::Input { offset, len } => vec![
                read(self.entry.stream_at() + offset as usize, 32),
                bytes(&[&[CALLDATALOAD], &push_usize(256 - 8 * len as usize), &[SHR]]),
            ],
            Node::Add(..) => front::code(vec![XOR]),
            Node::Mul(..) => front::code(vec![FIELD_MUL]),
            // The name and the IV, as two overlapping words at 0 and `L` (the name's length), then calldata's bytes
            // before the stream (the public input, or the resolved claim) at `L + 32`.
            Node::Seed => {
                let (l, seeded) = (self.entry.name.len(), self.entry.stream_at());
                assert!(l <= 32, "a name of at most 32 bytes");
                let head = [self.entry.name, &self.entry.iv[..32 - l]].concat();
                let frames_at = l + 32 + seeded;
                vec![
                    bytes(&[
                        &push(&head),
                        &[PUSH0, MSTORE],
                        &push(&self.entry.iv),
                        &push_usize(l),
                        &[MSTORE],
                        &push_usize(seeded),
                    ]),
                    read(0, seeded),
                    bytes(&[&push_usize(l + 32), &[CALLDATACOPY]]),
                ]
                .into_iter()
                // Each payload's 40 bytes at `frames_at + 40 j`: its first word, then its second, whose tail the next
                // payload's first word overwrites.
                .chain(self.entry.frame.iter().enumerate().flat_map(move |(j, &p)| {
                    (0..2).flat_map(move |k| {
                        let mut code = self.entry.frame_word(p, k);
                        code.push(bytes(&[&push_usize(frames_at + PAYLOAD_BYTES * j + 32 * k), &[MSTORE]]));
                        code
                    })
                }))
                .chain([bytes(&[&push_usize(self.entry.seed_len()), &[PUSH0, KECCAK256]])])
                .collect()
            }
            // The state (evaluated first: its evaluation may hash too) at 0, then the stream's bytes.
            Node::Hash(_, from, to) => {
                let len = (to - from) as usize;
                let mut code = vec![bytes(&[&[PUSH0, MSTORE]])];
                if len > 0 {
                    code.extend([
                        bytes(&[&push_usize(len)]),
                        read(self.entry.stream_at() + from as usize, len),
                        bytes(&[&push_usize(32), &[CALLDATACOPY]]),
                    ]);
                }
                code.push(bytes(&[&push_usize(32 + len), &[PUSH0, KECCAK256]]));
                code
            }
            Node::Low(_) => front::code([&push(&[0xff; 24])[..], &[AND]].concat()),
            Node::Narrow(_) => front::code([&push(&[0xff; 20])[..], &[AND]].concat()),
            // KECCAK256 gives the digest alone, not the sponge's rate: π1-rec4 has no contract (it runs in π2's circuit).
            Node::Wide(..) => panic!("a wide challenge has no EVM code (π1-rec4 has no contract of its own)"),
            Node::RingWeight(_, n) => front::code(crate::evm::kernel::ring_weight_code(n as usize)),
            Node::Bits(_, shift, width) => {
                let mut code = Vec::new();
                if shift > 0 {
                    code.extend(push_usize(shift as usize));
                    code.push(SHR);
                }
                if width < 64 {
                    code.extend(push_usize((1usize << width) - 1));
                    code.push(AND);
                }
                front::code(code)
            }
        }
    }

    fn tag(&self, id: u32) -> Option<&'static str> {
        (!self.is_const(id)).then(|| self.graph.phases[id as usize])
    }
}

/// A contract, and what one call of it executes: its code is straight-line, so every instruction runs once.
pub struct Contract {
    pub code: Vec<u8>,
    /// The phase of each byte of code.
    pub phase_of: Vec<&'static str>,
    pub calldata_len: usize,
    pub field_muls: usize,
    pub xors: usize,
    pub hashes: usize,
    /// Bytes the transcript hashes, the states included.
    pub hashed_bytes: usize,
    pub checks: usize,
    /// Memory it touches, in words.
    pub memory_words: usize,
}

/// The program, and what it computes.
fn program(graph: &Graph, outputs: &[Word], ending: &Ending, entry: &Entry) -> (Program, Stats) {
    let calldata_len = entry.calldata_len();
    // Not a call of the verifier: calldata of another length, or value; a proof frame's resolved claim of other
    // lengths than `k ‖ 32`.
    let mut entry_code = [&[CALLDATASIZE][..], &push_usize(calldata_len), &[XOR, CALLVALUE, OR]].concat();
    if let Some(k) = entry.claim_key {
        entry_code.extend([&[PUSH0, CALLDATALOAD][..], &push_usize(240), &[SHR], &push_usize((k as usize) << 8 | 32), &[XOR, OR]].concat());
    }
    let (outputs, claims, statement) = match ending {
        Ending::Return => (outputs.to_vec(), Vec::new(), None),
        Ending::Claims(claims) => {
            assert!(outputs.is_empty(), "a contract checking claims writes their fields alone");
            let (outputs, claims) = evm_link::lean_claim_outputs(claims);
            (outputs, claims, None)
        }
        Ending::Statement { given, claims } => {
            assert!(outputs.is_empty(), "a contract returning a statement writes its claims' fields alone");
            assert!(entry.claim_key.is_some(), "a statement is a proof frame's PIOP's");
            let (outputs, claims) = evm_link::lean_claim_outputs(claims);
            let given = (*given > 0).then_some((entry.stream_at(), *given));
            (outputs, Vec::new(), Some(evm_link::StatementSpec { given, claims }))
        }
    };
    let words = outputs
        .iter()
        .map(|word| match *word {
            Word::Node(id) => front::Word::Node(id),
            Word::Const(bytes) => front::Word::Const(bytes),
            Word::Stream(offset) => front::Word::Code(
                vec![
                    Piece::Calldata {
                        offset: entry.stream_at() + offset,
                        len: 32,
                    },
                    Piece::Code(vec![CALLDATALOAD]),
                ],
                CALLS,
            ),
            Word::Stored(slot) => {
                front::Word::Code(front::code([&push_usize(slot.into())[..], &[SLOAD]].concat()), ROOTS)
            }
        })
        .collect();
    // Below the slots: the hashing scratch, a state and the longest run of the stream absorbed (and the seed's 80).
    let absorbed = graph.nodes.iter().map(|node| match node {
        Node::Hash(_, from, to) => (to - from) as usize,
        _ => 0,
    });
    let scratch = (32 + absorbed.max().unwrap_or(0)).max(entry.seed_len() + 32).next_multiple_of(32);
    // A ring-weight kernel's words, from 0 (the hashing's scratch is free between nodes).
    let kernels = graph.nodes.iter().map(|node| match node {
        Node::RingWeight(_, n) => 32 * crate::evm::kernel::scratch_words(*n as usize),
        _ => 0,
    });
    let scratch = scratch.max(kernels.max().unwrap_or(0));
    let checks = graph.zero.iter().map(|&(id, _)| (id, Check::Zero));
    let source = Source {
        dag: &Nodes { graph, entry },
        entry: entry_code,
        entry_other: false,
        entry_tag: ENTRY,
        checks: checks
            .chain(graph.nonzero.iter().map(|&(id, _)| (id, Check::Nonzero)))
            .collect(),
        outputs: words,
        frames: if claims.is_empty() {
            0
        } else {
            let read = entry.frame.iter().map(|&f| f as usize + 1);
            claims.iter().map(|c| c.frame + 1).chain(read).max().unwrap_or(0)
        },
        lean_claims: claims,
        statement,
        outputs_tag: CALLS,
        scratch,
        calldata_len,
    };
    let compiled = front::compile(&source);
    let n = graph.nodes.len();
    let used = |at: usize| compiled.uses[at] > 0;
    let count = |of: &dyn Fn(Node) -> bool| (0..n).filter(|&at| used(at) && of(graph.nodes[at])).count();
    let stats = Stats {
        calldata_len,
        field_muls: count(&|node| matches!(node, Node::Mul(..))),
        xors: count(&|node| matches!(node, Node::Add(..))),
        hashes: count(&|node| matches!(node, Node::Hash(..) | Node::Seed)),
        hashed_bytes: (0..n)
            .filter(|&at| used(at))
            .map(|at| match graph.nodes[at] {
                Node::Hash(_, from, to) => 32 + (to - from) as usize,
                // The name and IV's head, the public input and the frame words the seed reads (`Node::Seed`).
                Node::Seed => entry.seed_len(),
                _ => 0,
            })
            .sum(),
        // The entry's, the graph's, each frame's of PCS claims (`evm_link::pcs_frame_check`) and each list's.
        checks: compiled.program.checks(),
    };
    (compiled.program, stats)
}

struct Stats {
    calldata_len: usize,
    field_muls: usize,
    xors: usize,
    hashes: usize,
    hashed_bytes: usize,
    checks: usize,
}

fn options(measure: bool, jump_width: usize) -> Options<'static> {
    Options {
        jump_width,
        measure,
        other: None,
        tags: Tags {
            measure: MEASURE,
            ending: CALLS,
            tail: ENTRY,
        },
    }
}

/// The contract. A call of it is calldata of the public input, `entry.stream_len` bytes of stream and the frame's
/// index, with no value. It reverts unless every node of `graph.zero` is zero and every one of `graph.nonzero` nonzero, else
/// writes `outputs` to a region of fresh memory, one word each, and returns them ([`Ending::Return`]), or checks the
/// claims declared ([`Ending::Claims`], `outputs` empty).
pub fn compile(graph: &Graph, outputs: &[Word], ending: &Ending, entry: &Entry) -> Contract {
    let (program, stats) = program(graph, outputs, ending, entry);
    let assembled = evm_link::assemble(&program, &options(entry.measure, 3));
    Contract {
        code: assembled.code,
        phase_of: assembled.tags,
        calldata_len: stats.calldata_len,
        field_muls: stats.field_muls,
        xors: stats.xors,
        hashes: stats.hashes,
        hashed_bytes: stats.hashed_bytes,
        checks: stats.checks,
        memory_words: assembled.memory_words,
    }
}
