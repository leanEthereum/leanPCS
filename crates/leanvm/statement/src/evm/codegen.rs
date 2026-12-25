// Adapted from this repository's crates/membership/evm/src/codegen.rs (itself adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6): the same compilation of
// a recorded graph to straight-line code, a value used once left on the stack and a shared one kept in a memory slot
// reused after its last read; here for leanVM's verifier: the transcript absorbs runs of calldata, a check is of zero
// or of nonzero, commitments come from calldata or storage, every byte of code carries the phase it computes, and a
// measuring build that never reverts. The compilation and the assembly are now `crates/evm_link`'s (`front`, and
// `assemble`), this file the code of each node, the entry and the outputs. MIT OR Apache-2.0; see AGENTS.md.
//! A recorded graph as EVM bytecode, one contract ([`compile`]).

use crate::transcript::Iv;
use evm_link::front::{self, Check, Dag, Piece, Source};
pub use evm_link::op::word;
use evm_link::op::{
    AND, CALLDATACOPY, CALLDATALOAD, CALLDATASIZE, CALLVALUE, FIELD_MUL, MLOAD, MSTORE, OR, POP, PUSH0, SHR, XOR, push,
    push_usize,
};
use evm_link::{Options, Program, Tags, sponge};

use crate::evm::record::{Graph, Node};
use crate::transcript::{CHAIN_PAD, STATE_BYTES};

/// The chain's sponge state: Keccak-f's 200 bytes, where the state lives between hashes; the message is laid out after
/// it ([`chain_code`]).
const CHAIN_STATE: usize = sponge::STATE_BYTES;

/// Calldata, no selector (the verifier is a contract's only entry): the public input's four 64-bit words (big-endian
/// each, word 0 first) at 0, then the stream from [`STREAM_AT`]. A PIOP contract of the EIP draft's proof frame
/// ([`Entry::claim_key`], π2v10) has the resolved claim before the stream instead.
pub const STREAM_AT: usize = 32;

/// The phases of what is not the verifier's arithmetic.
pub const ENTRY: &str = "entry: length, no value";
pub const CALLS: &str = "claims: written, hashed, the statement";
pub const MEASURE: &str = "measurement only (JUMPDEST after each check, subtracted)";

/// How the contract is entered and seeded.
#[derive(Clone, Debug)]
pub struct Entry {
    /// The transcript's seed hashes this name (at most 32 bytes), the IV and the public input (or the resolved claim,
    /// [`Entry::claim_key`]).
    pub name: &'static [u8],
    pub iv: Iv,
    /// Bytes of the stream.
    pub stream_len: usize,
    /// A check that fails jumps to the instruction after it instead of the revert, so that any calldata runs the whole
    /// code: the gas of a valid proof plus one (a `JUMPDEST`) per check.
    pub measure: bool,
    /// A PIOP contract of the EIP draft's proof frame (π2v10, `docs/frame.md`): calldata is the resolved
    /// claim `k ‖ m ‖ key ‖ msg` (`k` this, `m = 32`: the message is the public input), then the stream; the seed hashes
    /// the whole claim, and the entry checks `k` and `m`. `None`: the public input at 0, the stream at [`STREAM_AT`]
    /// (π1's own contract, not deployed: its transcript is π1's, which hashes the public input alone).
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
        self.stream_at() + self.stream_len
    }

    /// Bytes the seed hashes: the name, the IV and the bytes before the stream.
    fn seed_len(&self) -> usize {
        self.name.len() + STATE_BYTES + self.stream_at()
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
}

/// A leanPCS claim (`crates/pcs_claim`'s `lean_pcs`) as the contract has its fields: the commitment's root (its first 32
/// bytes, then a word whose top 8 bytes are its last 8), its out-of-domain answer, the point's coordinates and the
/// value (elements, words with their top 64 bits zero); its `frame` is unused (0).
pub type Claim = evm_link::LeanClaim<Word>;

/// What the contract does once its checks pass.
pub enum Ending {
    /// Write the outputs and return them.
    Return,
    /// Return the EIP draft's `pcs_statement` (40 bytes, `evm_link::Item::Statement`) of the `given` claim hashes the
    /// stream starts with (40 bytes each, which the contract does not check: π2's circuit computes them), then of these
    /// claims, each packed from its fields' words (written once each) and hashed: π2's, the PIOP contract of a leanPCS
    /// proof frame ([`Entry::claim_key`]; π2v10, `docs/frame.md`), and π1's own (not deployed).
    Statement { given: usize, claims: Vec<Claim> },
}

/// The graph, with how the contract is seeded: the code of each node.
struct Nodes<'a> {
    graph: &'a Graph,
    entry: &'a Entry,
    /// Where the chain's buffer is: its sponge state, then its message ([`chain_bytes`]).
    chain_at: usize,
}

/// **The chain's hash** (`transcript::chain_rate`, SHAKE256) in code: the message is `prefix` bytes already laid out at
/// `at + CHAIN_STATE` (the state, or the seed's constants), then calldata's `len` bytes from `from`, copied after them;
/// `evm_link::sponge::absorb` hashes it into the sponge state at `at`, which keeps the chain's state (its first 40
/// bytes) for the next hash. The value is the word of the state's bytes `8 .. 40`, whose low 192 bits are the challenge
/// (`Node::Low`). The one place the contract fixes the chain's construction (with `transcript::CHAIN_PAD`).
fn chain_code(at: usize, prefix: usize, from: usize, len: usize) -> Vec<Piece> {
    let message = at + CHAIN_STATE;
    let mut code = vec![];
    if len > 0 {
        code.extend([
            Piece::Code(push_usize(len)),
            Piece::Calldata { offset: from, len },
            Piece::Code([&push_usize(message + prefix)[..], &[CALLDATACOPY]].concat()),
        ]);
    }
    code.push(Piece::Code(
        [
            &sponge::absorb(message, prefix + len, at, CHAIN_PAD)[..],
            &push_usize(at + STATE_BYTES - 32),
            &[MLOAD],
        ]
        .concat(),
    ));
    code
}

/// The chain's buffer's bytes: the sponge state, then the longest message (the state or the seed's prefix, then the
/// bytes absorbed) with what `sponge::absorb` may write past it.
fn chain_bytes(graph: &Graph, entry: &Entry) -> usize {
    let longest = graph
        .nodes
        .iter()
        .map(|node| match node {
            Node::Hash(_, from, to) => STATE_BYTES + (to - from) as usize,
            _ => 0,
        })
        .max()
        .unwrap_or(0)
        .max(entry.seed_len());
    CHAIN_STATE + sponge::message_extent(longest)
}

impl Dag for Nodes<'_> {
    fn len(&self) -> usize {
        self.graph.nodes.len()
    }

    fn operands(&self, id: u32) -> Vec<u32> {
        match self.graph.nodes[id as usize] {
            Node::Add(a, b) | Node::Mul(a, b) => vec![a, b],
            Node::Hash(state, _, _) | Node::Low(state) | Node::Wide(state, _) | Node::Bits(state, _, _) => vec![state],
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
            Node::Input { offset, len } => vec![
                read(self.entry.stream_at() + offset as usize, 32),
                bytes(&[&[CALLDATALOAD], &push_usize(256 - 8 * len as usize), &[SHR]]),
            ],
            Node::Add(..) => front::code(vec![XOR]),
            Node::Mul(..) => front::code(vec![FIELD_MUL]),
            // The chain's seed: the name and the IV, as three overlapping words at the buffer (the name's `L` bytes and
            // the IV's first, the IV's 32 first at `L`, its 32 last at `L + 8`), then calldata's bytes before the
            // stream (the public input, or the resolved claim).
            Node::Seed => {
                let (l, message, iv) = (self.entry.name.len(), self.chain_at + CHAIN_STATE, &self.entry.iv);
                assert!(l <= 32, "a name of at most 32 bytes");
                let head = [self.entry.name, &iv[..32 - l]].concat();
                let word = |bytes: &[u8], to: usize| [&push(bytes)[..], &push_usize(to), &[MSTORE]].concat();
                let mut code = vec![Piece::Code(
                    [
                        word(&head, message),
                        word(&iv[..32], message + l),
                        word(&iv[8..], message + l + 8),
                    ]
                    .concat(),
                )];
                code.extend(chain_code(self.chain_at, l + STATE_BYTES, 0, self.entry.stream_at()));
                code
            }
            // The state is the sponge's (the previous hash's, the chain's order being the graph's): its word is
            // dropped, the state's 40 bytes copied to the message's start (two overlapping words), then the stream's
            // bytes absorbed after it.
            Node::Hash(_, from, to) => {
                let (at, message) = (self.chain_at, self.chain_at + CHAIN_STATE);
                let copy = |offset: usize| {
                    [
                        &push_usize(at + offset)[..],
                        &[MLOAD],
                        &push_usize(message + offset),
                        &[MSTORE],
                    ]
                    .concat()
                };
                let mut code = vec![bytes(&[&[POP], &copy(0), &copy(STATE_BYTES - 32)])];
                code.extend(chain_code(
                    self.chain_at,
                    STATE_BYTES,
                    self.entry.stream_at() + from as usize,
                    (to - from) as usize,
                ));
                code
            }
            Node::Low(_) => front::code([&push(&[0xff; 24])[..], &[AND]].concat()),
            // π1-rec4 has no contract (it runs in π2's circuit).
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
        entry_code.extend(
            [
                &[PUSH0, CALLDATALOAD][..],
                &push_usize(240),
                &[SHR],
                &push_usize((k as usize) << 8 | 32),
                &[XOR, OR],
            ]
            .concat(),
        );
        // A nonempty `piop_key`: the key's bytes after the 20-byte address not all zero.
        let piop_key = k as usize - 20;
        if piop_key > 0 {
            assert!(piop_key <= 32, "a piop_key of at most 32 bytes is read by one word");
            entry_code.extend(
                [
                    &push_usize(22)[..],
                    &[CALLDATALOAD],
                    &push_usize(256 - 8 * piop_key),
                    &[SHR, OR],
                ]
                .concat(),
            );
        }
    }
    let (outputs, statement) = match ending {
        Ending::Return => (outputs.to_vec(), None),
        Ending::Statement { given, claims } => {
            assert!(
                outputs.is_empty(),
                "a contract returning a statement writes its claims' fields alone"
            );
            let (outputs, claims) = evm_link::lean_claim_outputs(claims);
            let given = (*given > 0).then_some((entry.stream_at(), *given));
            (outputs, Some(evm_link::StatementSpec { given, claims }))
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
        })
        .collect();
    // Below the slots: a ring-weight kernel's words, from 0 (free between nodes), then the chain's buffer, which keeps
    // the state between hashes.
    let kernels = graph.nodes.iter().map(|node| match node {
        Node::RingWeight(_, n) => 32 * crate::evm::kernel::scratch_words(*n as usize),
        _ => 0,
    });
    let chain_at = kernels.max().unwrap_or(0).next_multiple_of(32);
    let scratch = (chain_at + chain_bytes(graph, entry)).next_multiple_of(32);
    assert_chain(graph);
    let checks = graph.zero.iter().map(|&(id, _)| (id, Check::Zero));
    let source = Source {
        dag: &Nodes { graph, entry, chain_at },
        entry: entry_code,
        entry_tag: ENTRY,
        checks: checks
            .chain(graph.nonzero.iter().map(|&(id, _)| (id, Check::Nonzero)))
            .collect(),
        outputs: words,
        statement,
        outputs_tag: CALLS,
        scratch,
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
                Node::Hash(_, from, to) => STATE_BYTES + (to - from) as usize,
                // The name, the IV and the bytes before the stream, which the seed reads (`Node::Seed`).
                Node::Seed => entry.seed_len(),
                _ => 0,
            })
            .sum(),
        // The entry's and the graph's.
        checks: compiled.program.checks(),
    };
    (compiled.program, stats)
}

/// The chain's hashes form one chain in the graph's order (the seed first, each hash of the one before), so that the
/// state each finds in the buffer is its operand's ([`chain_code`]): a hash is evaluated after its operand, and before
/// the next hash, which needs it.
fn assert_chain(graph: &Graph) {
    let mut last = None;
    for (id, node) in graph.nodes.iter().enumerate() {
        match *node {
            Node::Seed => {
                assert!(last.is_none(), "one seed, first");
                last = Some(id as u32);
            }
            Node::Hash(state, _, _) => {
                assert_eq!(Some(state), last, "each hash of the one before");
                last = Some(id as u32);
            }
            _ => {}
        }
    }
}

struct Stats {
    calldata_len: usize,
    field_muls: usize,
    xors: usize,
    hashes: usize,
    hashed_bytes: usize,
    checks: usize,
}

fn options(measure: bool, jump_width: usize) -> Options {
    Options {
        jump_width,
        measure,
        tags: Tags {
            measure: MEASURE,
            ending: CALLS,
            tail: ENTRY,
        },
    }
}

/// The contract. A call of it is calldata of the public input (or the resolved claim, [`Entry::claim_key`]) and
/// `entry.stream_len` bytes of stream, with no value. It reverts unless every node of `graph.zero` is zero and every one
/// of `graph.nonzero` nonzero, else writes `outputs` to a region of fresh memory, one word each, and returns them
/// ([`Ending::Return`]), or returns the statement of its claims ([`Ending::Statement`], `outputs` empty).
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
