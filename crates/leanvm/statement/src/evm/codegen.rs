// Adapted from this repository's crates/membership/evm/src/codegen.rs (itself adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6): the same compilation of
// a recorded graph to straight-line code, a value used once left on the stack and a shared one kept in a memory slot
// reused after its last read; here for leanVM's verifier: the transcript absorbs runs of calldata, a wide draw's
// challenges are copied out of the sponge by their hash's code, a check is of zero or of nonzero, commitments come from
// calldata or storage, every byte of code carries the phase it computes, and a measuring build that never reverts. The
// compilation and the assembly are now `crates/evm_link`'s (`front`, and `assemble`), this file the code of each node,
// the entry and the outputs. MIT OR Apache-2.0; see AGENTS.md.
//! A recorded graph as EVM bytecode, one contract ([`compile`]).

use crate::transcript::Iv;
use evm_link::chain::CHAIN_DOMAIN;
use evm_link::front::{self, Check, Dag, Piece, Source};
pub use evm_link::op::word;
use evm_link::op::{
    AND, CALLDATALOAD, CALLDATASIZE, CALLVALUE, FIELD_MUL, MLOAD, MSTORE, OR, POP, PUSH0, SHR, XOR, push, push_usize,
};
use evm_link::{Options, Program, Tags, sponge};

use crate::evm::record::{Graph, Node};
use crate::transcript::{STATE_BYTES, WIDE_MAX};

/// Calldata, no selector (the verifier is a contract's only entry): the public input's four 64-bit words (big-endian
/// each, word 0 first) at 0, then the stream from [`STREAM_AT`]. A PIOP contract of the EIP draft's proof frame
/// ([`Entry::claim_key`], π2's) has the resolved claim before the stream instead.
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
    /// A PIOP contract of the EIP draft's proof frame (π2's, `docs/frame.md`): calldata is the resolved
    /// claim `k ‖ m ‖ key ‖ msg` (`k` this, `m = 32`: the message is the public input), then the stream; the seed hashes
    /// the whole claim, and the entry checks `k` and `m`. `None`: the public input at 0, the stream at [`STREAM_AT`]
    /// (π1's own contract, not deployed: its transcript is π1's, which hashes the public input alone).
    pub claim_key: Option<u8>,
    /// Built for its code's size rather than its gas (`crate::evm::kernel::ring_weight_code_looped`, the transcript's
    /// and the side chains' sponges `evm_link::sponge::Sponge::compact`): a contract whose straight-line code would pass
    /// EIP-170 (π1's own proof frame's, `leanvm_univariate::direct`; the hybrid verifiers', `crates/leanvm/rec`'s
    /// `side`). Off for D8t's and S32's: their contracts are unchanged.
    pub compact: bool,
    /// The statement's sponges built for size too, whole blocks of the claims' memory in a loop
    /// (`evm_link::Options::compact`): the hybrid verifiers' contracts. Off for π1's own (p1) and π2's.
    pub compact_statement: bool,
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
    /// proof frame ([`Entry::claim_key`]; `docs/frame.md`), and π1's own (not deployed).
    Statement { given: usize, claims: Vec<Claim> },
}

/// The graph, with how the contract is seeded: the code of each node.
struct Nodes<'a> {
    graph: &'a Graph,
    entry: &'a Entry,
    /// Where the chain's sponge state is: Keccak-f's 200 bytes, where the state lives between hashes; a step absorbs
    /// its data into it from calldata, no message buffer ([`chain_code`]).
    chain_at: usize,
    /// Each wide challenge ([`Node::Wide`]): its node, its hash, its index `k` and the memory word it is kept in.
    wides: Vec<WideWord>,
    /// Each side chain's node ([`Node::SideSeed`], [`Node::SideHash`]): where its chain's sponge state is (one buffer
    /// a side chain, so that no chain overwrites another's state, whatever order the compiler computes them in).
    side_at: std::collections::HashMap<u32, usize>,
    /// Each side state whose head a [`Node::StateHead`] reads: the memory word its hash's code copies the head to
    /// (as [`WideWord`], since the next hash of its chain overwrites the buffer).
    heads: std::collections::HashMap<u32, usize>,
    /// Each side run ([`Node::SideRun`]): the memory words its loop stores its challenges to.
    runs: std::collections::HashMap<u32, usize>,
}

/// **A wide challenge's word.** Challenge `k ≥ 1` of a wide draw is in the chain's buffer only until the next hash
/// overwrites it, while the compiler computes a node where it is first read, which may be after a later hash. So the
/// hash's own code copies it, right after its permutation, to a word of memory no other code writes (`at`), and the
/// wide node's code reads it from there: its operand is its hash, so that code has run before it reads, whatever the
/// order of the reads.
#[derive(Clone, Copy)]
struct WideWord {
    id: u32,
    hash: u32,
    k: u8,
    at: usize,
}

impl Nodes<'_> {
    /// The wide challenges of the hash `hash`.
    fn wides_of(&self, hash: u32) -> impl Iterator<Item = &WideWord> {
        self.wides.iter().filter(move |w| w.hash == hash)
    }
}

/// **The chain's hash** (`evm_link::chain::chain_rate`: SHAKE256's sponge with the domain byte
/// [`CHAIN_DOMAIN`]) in code: the message is `prefix` (the seed's constants; none: the chain's state, the 40 bytes
/// already at `at`, [`evm_link::sponge::Sponge::fresh_keeping`]), then calldata's `len` bytes from `from`, absorbed
/// straight from calldata by the sponge whose state is at `at`; it keeps the chain's state (its first 40 bytes) for the
/// next hash. The value is the word of the state's bytes `8 .. 40`, whose low 192 bits are the challenge
/// (`Node::Low`); the word at `at + 8 + 24 k` holds challenge `k` of a wide draw in its low 192 bits ([`wide_copy`]).
/// The one place the contract fixes the chain's construction.
fn chain_code(at: usize, prefix: Option<&[u8]>, from: usize, len: usize, compact: bool) -> Vec<Piece> {
    let mut sponge = match prefix {
        Some(prefix) => {
            let mut sponge = sponge::Sponge::fresh(at).with_domain(CHAIN_DOMAIN);
            sponge.absorb_const(prefix);
            sponge
        }
        None => sponge::Sponge::fresh_keeping(at, STATE_BYTES).with_domain(CHAIN_DOMAIN),
    };
    if compact {
        sponge = sponge.compact();
    }
    sponge.absorb_calldata(from, len);
    front::code([&sponge.finish()[..], &push_usize(at + STATE_BYTES - 32), &[MLOAD]].concat())
}

/// **A side run's loop** ([`Node::SideRun`]): `count` chain hashes, hash `i` of the state kept in the buffer at `at`
/// and the calldata's `len` bytes from `from + i·len` (one block if `len < 96`, else two, `len - 96` a multiple of
/// 32), each challenge (its state's bytes `16 .. 40`) stored to the word `slots + 32 i`; the value the last state's
/// word, as [`chain_code`]'s. The same sponge as [`chain_code`]'s (the chain's hash: a fresh sponge of the kept state
/// and the bytes, the domain byte and `0x80` padding): the buffer's bytes past the state zeroed (a copy from past the
/// calldata's end), the bytes copied, the padding stored. Position-independent: the loop's head is found by `PC`.
fn run_code(at: usize, from: usize, len: usize, count: usize, slots: usize) -> Vec<u8> {
    use evm_link::op::{ADD, CALLDATACOPY, GT, JUMPDEST, JUMPI, KECCAKF1600, MSTORE8, PC, SWAP1};
    const DUP3: u8 = 0x82;
    const DUP4: u8 = 0x83;
    const SWAP2: u8 = 0x91;
    const RATE: usize = 136;
    assert!(len < RATE - STATE_BYTES || ((len - 96) % 32 == 0 && len - 96 < RATE - 1), "one block or two");
    let mut c = vec![POP];
    // Stack: the loop's head, the challenge's word, the bytes' offset.
    c.extend(push_usize(from));
    c.extend(push_usize(slots));
    c.extend([PC]);
    c.extend(push_usize(4));
    c.extend([ADD, JUMPDEST]);
    // The first block: the kept state, zeros, the bytes.
    c.extend(push_usize(sponge::STATE_BYTES - STATE_BYTES));
    c.extend(push_usize(u32::MAX as usize));
    c.extend(push_usize(at + STATE_BYTES));
    c.push(CALLDATACOPY);
    c.extend(push_usize(len.min(RATE - STATE_BYTES)));
    c.push(DUP4);
    c.extend(push_usize(at + STATE_BYTES));
    c.push(CALLDATACOPY);
    let pad = |c: &mut Vec<u8>, p: usize| {
        if p == RATE - 1 {
            c.extend(push_usize((CHAIN_DOMAIN | 0x80) as usize));
            c.extend(push_usize(at + p));
            c.push(MSTORE8);
        } else {
            let mut word = [0u8; 32];
            word[0] = CHAIN_DOMAIN;
            c.extend(push_usize(at + p));
            c.push(MLOAD);
            c.extend(push(&word));
            c.push(XOR);
            c.extend(push_usize(at + p));
            c.push(MSTORE);
            c.extend(push_usize(at + RATE - 32));
            c.push(MLOAD);
            c.extend(push_usize(0x80));
            c.push(XOR);
            c.extend(push_usize(at + RATE - 32));
            c.push(MSTORE);
        }
    };
    if len < RATE - STATE_BYTES {
        pad(&mut c, STATE_BYTES + len);
    } else {
        c.extend(push_usize(at));
        c.push(KECCAKF1600);
        // The second block: its words XORed in.
        for w in 0..(len - 96) / 32 {
            c.push(DUP3);
            c.extend(push_usize(96 + 32 * w));
            c.extend([ADD, CALLDATALOAD]);
            c.extend(push_usize(at + 32 * w));
            c.extend([MLOAD, XOR]);
            c.extend(push_usize(at + 32 * w));
            c.push(MSTORE);
        }
        pad(&mut c, len - 96);
    }
    c.extend(push_usize(at));
    c.push(KECCAKF1600);
    // The challenge, stored.
    c.extend(push_usize(at + STATE_BYTES - 32));
    c.push(MLOAD);
    c.extend(push(&[0xff; 24]));
    c.extend([AND, DUP3, MSTORE]);
    // The next word and bytes; again while bytes are left.
    c.push(SWAP1);
    c.extend(push_usize(32));
    c.extend([ADD, SWAP1, SWAP2]);
    c.extend(push_usize(len));
    c.extend([ADD, SWAP2, DUP3]);
    c.extend(push_usize(from + len * count));
    c.extend([GT, evm_link::op::DUP2, JUMPI, POP, POP, POP]);
    c.extend(push_usize(at + STATE_BYTES - 32));
    c.push(MLOAD);
    c
}

/// **A sum over calldata's scalars** ([`Node::CalldataSum`]): `γ` on the stack, `Σ_k γ^k v_k` left, by Horner's rule
/// from the last scalar (`acc ← acc·γ + v_k`), one loop. Position-independent: the loop's head found by `PC`.
fn calldata_sum_code(from: usize, count: usize) -> Vec<u8> {
    use evm_link::op::{ADD, DUP2, GT, JUMPDEST, JUMPI, PC, SUB, SWAP1};
    const DUP3: u8 = 0x82;
    const DUP4: u8 = 0x83;
    const SWAP3: u8 = 0x92;
    // The loop's offset goes down to `from - 24`, which must not wrap.
    assert!(count >= 1 && from >= 24, "a sum of scalars past the calldata's first 24 bytes");
    // Stack: the loop's head, the scalar's offset, the sum, γ.
    let mut c = vec![PUSH0];
    c.extend(push_usize(from + 24 * (count - 1)));
    c.extend([PC]);
    c.extend(push_usize(4));
    c.extend([ADD, JUMPDEST, DUP4, DUP4, FIELD_MUL, DUP3, CALLDATALOAD]);
    c.extend(push_usize(64));
    c.extend([SHR, XOR, SWAP3, POP, SWAP1]);
    c.extend(push_usize(24));
    c.extend([SWAP1, SUB, SWAP1]);
    c.extend(push_usize(from - 1));
    c.extend([DUP3, GT, DUP2, JUMPI, POP, POP, SWAP1, POP]);
    c
}

/// Code copying the word at `at + 8 + 24 k` of the chain's buffer (challenge `k` in its low 192 bits, the rate's bytes
/// `16 + 24 k .. 40 + 24 k`; `k ≤ 4`: inside the rate) to `to`, the stack unchanged.
fn wide_copy(at: usize, k: u8, to: usize) -> Vec<u8> {
    [&push_usize(at + 8 + 24 * k as usize)[..], &[MLOAD], &push_usize(to), &[MSTORE]].concat()
}

impl Dag for Nodes<'_> {
    fn len(&self) -> usize {
        self.graph.nodes.len()
    }

    fn operands(&self, id: u32) -> Vec<u32> {
        match self.graph.nodes[id as usize] {
            Node::Add(a, b) | Node::Mul(a, b) => vec![a, b],
            Node::Hash(state, _, _) | Node::Low(state) | Node::Wide(state, _) | Node::Bits(state, _, _) => vec![state],
            Node::SideHash(state, _, _)
            | Node::StateHead(state)
            | Node::SideRun(state, ..)
            | Node::RunLow(state, _)
            | Node::CalldataSum(state, ..) => vec![state],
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
            // The chain's seed: the name and the IV, constants, then calldata's bytes before the stream (the public
            // input, or the resolved claim).
            Node::Seed => {
                let (name, iv) = (self.entry.name, &self.entry.iv);
                assert!(name.len() <= 32, "a name of at most 32 bytes");
                let prefix = [name, &iv[..]].concat();
                chain_code(self.chain_at, Some(&prefix), 0, self.entry.stream_at(), self.entry.compact)
            }
            // The state is the sponge's (the previous hash's, the chain's order being the graph's): its word is
            // dropped, the state's 40 bytes kept in place as the message's start, then the stream's bytes absorbed;
            // then its wide challenges copied out of the buffer ([`WideWord`]).
            Node::Hash(_, from, to) => {
                let mut code = front::code(vec![POP]);
                code.extend(chain_code(
                    self.chain_at,
                    None,
                    self.entry.stream_at() + from as usize,
                    (to - from) as usize,
                    self.entry.compact,
                ));
                for wide in self.wides_of(id) {
                    code.extend(front::code(wide_copy(self.chain_at, wide.k, wide.at)));
                }
                code
            }
            Node::Low(_) => front::code([&push(&[0xff; 24])[..], &[AND]].concat()),
            // Its hash's word dropped, its copy read ([`WideWord`]).
            Node::Wide(hash, _) => {
                let wide = self.wides.iter().find(|w| w.id == id).expect("every wide challenge has its word");
                debug_assert_eq!(wide.hash, hash, "the word its hash's code copies");
                front::code([&[POP][..], &push_usize(wide.at), &[MLOAD], &push(&[0xff; 24]), &[AND]].concat())
            }
            Node::RingWeight(_, n) => front::code(if self.entry.compact {
                crate::evm::kernel::ring_weight_code_looped(n as usize)
            } else {
                crate::evm::kernel::ring_weight_code(n as usize)
            }),
            // A side chain's hash (the hybrid verifiers): its own buffer, a fresh sponge of the prefix and calldata, or
            // the state kept there and calldata; its head copied out if read.
            Node::SideSeed(prefix, from, to) | Node::SideHash(prefix, from, to) => {
                let at = self.side_at[&id];
                let (mut code, prefix) = match self.graph.nodes[id as usize] {
                    Node::SideSeed(..) => (Vec::new(), Some(&self.graph.prefixes[prefix as usize][..])),
                    _ => (front::code(vec![POP]), None),
                };
                code.extend(chain_code(at, prefix, from as usize, (to - from) as usize, self.entry.compact));
                for wide in self.wides_of(id) {
                    code.extend(front::code(wide_copy(at, wide.k, wide.at)));
                }
                if let Some(&slot) = self.heads.get(&id) {
                    code.extend(front::code(
                        [&push_usize(at)[..], &[MLOAD], &push_usize(128), &[SHR], &push_usize(slot), &[MSTORE]].concat(),
                    ));
                }
                code
            }
            Node::StateHead(state) => front::code([&[POP][..], &push_usize(self.heads[&state]), &[MLOAD]].concat()),
            // A side run: one loop of its hashes ([`run_code`]), its head copied out if read.
            Node::SideRun(_, from, len, count) => {
                let at = self.side_at[&id];
                let mut code = run_code(at, from as usize, len as usize, count as usize, self.runs[&id]);
                if let Some(&slot) = self.heads.get(&id) {
                    code.extend([&push_usize(at)[..], &[MLOAD], &push_usize(128), &[SHR], &push_usize(slot), &[MSTORE]].concat());
                }
                front::code(code)
            }
            Node::CalldataSum(_, from, count) => front::code(calldata_sum_code(from as usize, count as usize)),
            // Its run's word dropped, the challenge the loop stored read.
            Node::RunLow(run, i) => front::code([&[POP][..], &push_usize(self.runs[&run] + 32 * i as usize), &[MLOAD]].concat()),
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
    // the state between hashes, then a word for each wide challenge.
    let kernels = graph.nodes.iter().map(|node| match node {
        Node::RingWeight(_, n) => 32 * crate::evm::kernel::scratch_words(*n as usize),
        _ => 0,
    });
    let chain_at = kernels.max().unwrap_or(0).next_multiple_of(32);
    let wides_at = (chain_at + sponge::STATE_BYTES).next_multiple_of(32);
    graph.assert_chain();
    let wides: Vec<WideWord> = (0..graph.nodes.len() as u32)
        .filter_map(|id| match graph.nodes[id as usize] {
            Node::Wide(hash, k) => Some((id, hash, k)),
            _ => None,
        })
        .enumerate()
        .map(|(i, (id, hash, k))| {
            assert!(
                matches!(graph.nodes[hash as usize], Node::Hash(..) | Node::SideSeed(..) | Node::SideHash(..))
                    && (1..WIDE_MAX).contains(&(k as usize)),
                "a wide challenge is challenge 1 to 4 of a chain step"
            );
            WideWord {
                id,
                hash,
                k,
                at: wides_at + 32 * i,
            }
        })
        .collect();
    // Then a buffer for each side chain, and a word for each side state's head that is read.
    let mut side_at: std::collections::HashMap<u32, usize> = Default::default();
    let mut side_last: std::collections::HashMap<usize, u32> = Default::default();
    let mut next = (wides_at + 32 * wides.len()).next_multiple_of(32);
    for (id, node) in graph.nodes.iter().enumerate() {
        let id = id as u32;
        match *node {
            Node::SideSeed(..) => {
                side_at.insert(id, next);
                side_last.insert(next, id);
                next = (next + sponge::STATE_BYTES).next_multiple_of(32);
            }
            Node::SideHash(state, ..) | Node::SideRun(state, ..) => {
                let at = *side_at.get(&state).expect("a side hash of a side state");
                assert_eq!(side_last.insert(at, id), Some(state), "each side hash of the last state of its chain");
                side_at.insert(id, at);
            }
            Node::StateHead(state) => assert!(side_at.contains_key(&state), "a head of a side state"),
            _ => {}
        }
    }
    let mut heads: std::collections::HashMap<u32, usize> = Default::default();
    for node in &graph.nodes {
        if let Node::StateHead(state) = *node
            && !heads.contains_key(&state)
        {
            heads.insert(state, next);
            next += 32;
        }
    }
    let mut runs: std::collections::HashMap<u32, usize> = Default::default();
    for (id, node) in graph.nodes.iter().enumerate() {
        if let Node::SideRun(_, _, _, count) = *node {
            runs.insert(id as u32, next);
            next += 32 * count as usize;
        }
    }
    let scratch = next;
    let checks = graph.zero.iter().map(|&(id, _)| (id, Check::Zero));
    let source = Source {
        dag: &Nodes {
            graph,
            entry,
            chain_at,
            wides,
            side_at,
            heads,
            runs,
        },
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
        hashes: count(&|node| {
            matches!(node, Node::Hash(..) | Node::Seed | Node::SideSeed(..) | Node::SideHash(..) | Node::SideRun(..))
        }),
        hashed_bytes: (0..n)
            .filter(|&at| used(at))
            .map(|at| match graph.nodes[at] {
                Node::Hash(_, from, to) | Node::SideHash(_, from, to) => STATE_BYTES + (to - from) as usize,
                Node::SideSeed(prefix, from, to) => graph.prefixes[prefix as usize].len() + (to - from) as usize,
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

struct Stats {
    calldata_len: usize,
    field_muls: usize,
    xors: usize,
    hashes: usize,
    hashed_bytes: usize,
    checks: usize,
}

fn options(measure: bool, jump_width: usize, compact: bool) -> Options {
    Options {
        jump_width,
        measure,
        compact,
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
    let assembled = evm_link::assemble(&program, &options(entry.measure, 3, entry.compact_statement));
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evm::deploy::sample_stream;
    use crate::evm::machine::{call, element_word};
    use crate::evm::record::{Recorder, record};
    use crate::scalar::Scalar;
    use crate::transcript::{ChainChannel, Channel, Checks, chain_seed};

    const NAME: &[u8] = b"wide-order-test";

    /// Draws, then reads the challenges in another order: every wide challenge after a later hash has overwritten the
    /// chain's buffer, one of them twice (kept in a slot), one in a product.
    fn walk<S: Scalar, C: Channel<S>>(channel: &mut C) -> Vec<S> {
        channel.next_scalar().unwrap();
        let first = channel.sample_wide(3);
        channel.next_scalar().unwrap();
        let one = channel.sample();
        let second = channel.sample_wide(WIDE_MAX);
        let last = channel.sample();
        vec![
            last,
            second[4],
            first[2],
            second[1],
            first[1],
            one,
            first[1] * second[3],
            first[0],
            second[0],
            second[2],
        ]
    }

    /// **A wide challenge is read from its hash's copy**, whenever the compiler computes it: the contract returns the
    /// Rust channel's challenges.
    #[test]
    fn wide_challenges_read_after_later_hashes() {
        let iv = [5; STATE_BYTES];
        let (words, graph) = record(|| walk(&mut Recorder::new()));
        let outputs: Vec<Word> = words.iter().map(|s| Word::Node(s.0)).collect();
        let entry = Entry {
            name: NAME,
            iv,
            stream_len: 48,
            measure: false,
            claim_key: None,
            compact: false,
            compact_statement: false,
        };
        let contract = compile(&graph, &outputs, &Ending::Return, &entry);
        for seed in 1..5 {
            let calldata = sample_stream(entry.calldata_len(), seed);
            let (public, stream) = calldata.split_at(STREAM_AT);
            let mut channel = ChainChannel::new(chain_seed(&[NAME, &iv, public]), stream, Checks::Enforce);
            let expected: Vec<u8> = walk(&mut channel).into_iter().flat_map(element_word).collect();
            assert_eq!(call(&contract.code, &[], &calldata).output, Some(expected), "seed {seed}");
        }
    }
}
