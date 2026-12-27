// Adapted from this repository's crates/membership/evm/src/record.rs and crates/membership/evm/src/contract.rs (themselves adapted from
// leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6): the recording
// scalar and the recording channel, here for leanVM's verifier: inputs at byte offsets of the stream, a hash of a
// run of the stream's bytes, checks of zero and of nonzero, and a phase for every node. MIT OR Apache-2.0; see AGENTS.md.
//! A scalar that records the operations done on it, as a graph with shared subterms, and the channel that records
//! the proof's reads and the transcript's challenges.

use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::{Add, AddAssign, Mul, MulAssign};

use crate::VerifierError;
use crate::field::{E, ONE, ZERO};
use crate::scalar::{Scalar, phase};
use crate::transcript::Channel;
use evm_link::front::ChainNode;

/// One recorded value. Operands are indices of earlier nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Const([u64; 3]),
    /// Word `k` of the public input, a 64-bit number.
    Statement(u8),
    /// The scalar at byte `offset` of the stream, `len` bytes big-endian (24, or 16 for a root's half).
    Input {
        offset: u32,
        len: u8,
    },
    Add(u32, u32),
    Mul(u32, u32),
    /// The transcript's seed: the chain's hash (`transcript::chain_seed`) of the name, the 40-byte contract IV and the
    /// public input, a 40-byte state.
    Seed,
    /// The transcript's step: the chain's hash (`transcript::chain_rate`) of a state and of the stream's bytes
    /// `from..to`, the next 40-byte state.
    Hash(u32, u32, u32),
    /// The low 192 bits of a state (its bytes `16 .. 40`): a challenge.
    Low(u32),
    /// Challenge `k` (`1 ≤ k < transcript::WIDE_MAX`) of the wide draw whose hash is the state `.0`
    /// (`transcript::Channel::sample_wide`: the sponge's rate bytes `16 + 24k .. 40 + 24k`; challenge 0 is
    /// [`Node::Low`]): π1-rec4's draws, and π2's `α, γ`. Its hash's code copies it out of the sponge
    /// (`codegen`'s `WideWord`).
    Wide(u32, u8),
    /// `(v >> shift) mod 2^width` of an integer `v` (an [`Node::Input`] of at most 8 bytes, or bits of one).
    Bits(u32, u8, u8),
    /// The ring switch's weight at a point (`crate::evm::kernel`): kernel `.0` of [`Graph::kernels`], `.1`
    /// coordinates.
    RingWeight(u32, u8),
    /// A **side chain**'s first hash (the hybrid verifiers of `crates/leanvm/rec`'s `side`, docs/pareto.md): the
    /// chain's hash (`transcript::chain_rate`) of the constant prefix [`Graph::prefixes`]`[.0]` then the calldata's
    /// bytes `.1 .. .2` (offsets in the whole calldata), a 40-byte state; its value as [`Node::Hash`]'s. A side chain
    /// is not the transcript: its hashes are kept apart from it ([`Graph::assert_chain`] does not see them).
    SideSeed(u32, u32, u32),
    /// A side chain's next hash: of the side state `.0` (a [`Node::SideSeed`] or [`Node::SideHash`], the last of its
    /// chain) and the calldata's bytes `.1 .. .2`.
    SideHash(u32, u32, u32),
    /// The first 16 bytes of the side state `.0`, a 128-bit big-endian integer (as a 16-byte [`Node::Input`]).
    StateHead(u32),
    /// A run of `.3` side hashes after the side state `.0`, hash `i` of the calldata's bytes `.1 + i·.2 .. .1 + (i+1)·.2`
    /// (its state kept): one loop in the contract ([`Node::RunLow`] its challenges). Its value is its last state's, as
    /// [`Node::SideHash`]'s.
    SideRun(u32, u32, u16, u16),
    /// The challenge (`Low`) of hash `.1` of the run `.0`.
    RunLow(u32, u16),
    /// `Σ_k γ^k v_k` over `k < .2`, `γ` the node `.0` and `v_k` the 24-byte scalar at the calldata's byte `.1 + 24 k`
    /// (as [`Node::Input`] reads it, but `.1` in the whole calldata): one loop in the contract (Horner's rule from the
    /// last), the hybrid verifiers' wide ports of the side region's scalars.
    CalldataSum(u32, u32, u16),
}

#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<Node>,
    /// The phase each node was created in.
    pub phases: Vec<&'static str>,
    index: HashMap<Node, u32>,
    /// The values the verifier requires to be zero, then to be nonzero, with what it reports if one is not.
    pub zero: Vec<(u32, VerifierError)>,
    pub nonzero: Vec<(u32, VerifierError)>,
    /// Each [`Node::RingWeight`]'s operands: the point, `1 + r`, the map.
    pub kernels: Vec<Vec<u32>>,
    /// The constant prefixes of the side chains' first hashes ([`Node::SideSeed`]).
    pub prefixes: Vec<Vec<u8>>,
}

impl Graph {
    /// The transcript is one chain ([`evm_link::front::assert_chain`]): what the contract's chain code and π2's
    /// circuit, compiled from the graph, assume.
    pub fn assert_chain(&self) {
        evm_link::front::assert_chain(self.nodes.iter().map(|node| match *node {
            Node::Seed => ChainNode::Seed,
            Node::Hash(state, ..) => ChainNode::Hash(state),
            _ => ChainNode::Other,
        }));
    }
}

thread_local! {
    static GRAPH: RefCell<Graph> = RefCell::default();
}

/// Record what `f` computes.
pub fn record<R>(f: impl FnOnce() -> R) -> (R, Graph) {
    GRAPH.take();
    let result = f();
    (result, GRAPH.take())
}

/// Register a side chain's constant prefix ([`Node::SideSeed`]): its index in [`Graph::prefixes`].
pub fn prefix(bytes: &[u8]) -> u32 {
    GRAPH.with_borrow_mut(|graph| match graph.prefixes.iter().position(|p| p == bytes) {
        Some(i) => i as u32,
        None => {
            graph.prefixes.push(bytes.to_vec());
            graph.prefixes.len() as u32 - 1
        }
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sym(pub u32);

fn constant_of(node: Node) -> Option<E> {
    match node {
        Node::Const([c0, c1, c2]) => Some(E::new(c0, c1, c2)),
        _ => None,
    }
}

impl Sym {
    pub fn new(node: Node) -> Self {
        GRAPH.with_borrow_mut(|graph| {
            let next = graph.nodes.len() as u32;
            let id = *graph.index.entry(node).or_insert(next);
            if id == next {
                graph.nodes.push(node);
                graph.phases.push(phase());
            }
            Self(id)
        })
    }

    fn node(self) -> Node {
        GRAPH.with_borrow(|graph| graph.nodes[self.0 as usize])
    }

    fn value(self) -> Option<E> {
        constant_of(self.node())
    }
}

impl Add for Sym {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        match (self.value(), rhs.value()) {
            (Some(a), Some(b)) => Self::constant(a + b),
            (Some(ZERO), _) => rhs,
            (_, Some(ZERO)) => self,
            _ if self == rhs => Self::constant(ZERO),
            _ => Self::new(Node::Add(self.0.min(rhs.0), self.0.max(rhs.0))),
        }
    }
}

impl Mul for Sym {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        match (self.value(), rhs.value()) {
            (Some(a), Some(b)) => Self::constant(a * b),
            (Some(ZERO), _) | (_, Some(ZERO)) => Self::constant(ZERO),
            (Some(ONE), _) => rhs,
            (_, Some(ONE)) => self,
            _ => Self::new(Node::Mul(self.0.min(rhs.0), self.0.max(rhs.0))),
        }
    }
}

impl AddAssign for Sym {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl MulAssign for Sym {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Scalar for Sym {
    fn constant(value: E) -> Self {
        Self::new(Node::Const([value.c0, value.c1, value.c2]))
    }

    fn bits(self, shift: usize, width: usize) -> Self {
        match self.value() {
            Some(v) => Self::constant(v.bits(shift, width)),
            None => Self::new(Node::Bits(self.0, shift as u8, width.min(255) as u8)),
        }
    }

    fn ring_weight(point: &[Self], one_plus_r: &[Self], map: &[Self]) -> Self {
        assert_eq!(point.len(), one_plus_r.len());
        let operands: Vec<u32> = point.iter().chain(one_plus_r).chain(map).map(|s| s.0).collect();
        let kernel = GRAPH.with_borrow_mut(|graph| {
            graph.kernels.push(operands);
            graph.kernels.len() as u32 - 1
        });
        Self::new(Node::RingWeight(kernel, point.len() as u8))
    }
}

/// The proof as the recorder reads it: every read and every challenge is a node of the graph the contract is
/// compiled from. Its stream is the contract's: 24 bytes a scalar, 16 a root's half.
pub struct Recorder {
    state: Sym,
    /// Bytes of the stream read, and absorbed by a challenge.
    pub cursor: u32,
    absorbed: u32,
    /// Where each root starts in the stream.
    pub roots: Vec<u32>,
    /// The stream's bytes, by the phase that reads them.
    pub reads: Vec<(&'static str, u32)>,
}

impl Recorder {
    pub fn new() -> Self {
        let _phase = crate::scalar::enter(TRANSCRIPT);
        Self {
            state: Sym::new(Node::Seed),
            cursor: 0,
            absorbed: 0,
            roots: Vec::new(),
            reads: Vec::new(),
        }
    }

    pub fn statement() -> [Sym; 4] {
        let _phase = crate::scalar::enter(CALLDATA);
        std::array::from_fn(|k| Sym::new(Node::Statement(k as u8)))
    }

    fn input(&mut self, len: u8) -> Sym {
        let reader = crate::scalar::phase();
        match self.reads.iter_mut().find(|(phase, _)| *phase == reader) {
            Some((_, bytes)) => *bytes += len as u32,
            None => self.reads.push((reader, len as u32)),
        }
        let _phase = crate::scalar::enter(CALLDATA);
        let scalar = Sym::new(Node::Input {
            offset: self.cursor,
            len,
        });
        self.cursor += len as u32;
        scalar
    }
}

impl Default for Recorder {
    fn default() -> Self {
        Self::new()
    }
}

/// The phase of the transcript's nodes, and of the proof's reads.
pub const TRANSCRIPT: &str = "transcript (the chain)";
pub const CALLDATA: &str = "calldata reads";

impl Channel<Sym> for Recorder {
    fn next_scalar(&mut self) -> Result<Sym, VerifierError> {
        Ok(self.input(24))
    }

    fn next_root(&mut self) -> Result<[Sym; 2], VerifierError> {
        self.roots.push(self.cursor);
        Ok([self.input(16), self.input(24)])
    }

    fn sample(&mut self) -> Sym {
        self.sample_wide(1)[0]
    }

    fn sample_wide(&mut self, count: usize) -> Vec<Sym> {
        assert!((1..=crate::transcript::WIDE_MAX).contains(&count));
        let _phase = crate::scalar::enter(TRANSCRIPT);
        self.state = Sym::new(Node::Hash(self.state.0, self.absorbed, self.cursor));
        self.absorbed = self.cursor;
        std::iter::once(Sym::new(Node::Low(self.state.0)))
            .chain((1..count).map(|k| Sym::new(Node::Wide(self.state.0, k as u8))))
            .collect()
    }

    fn require_zero(&mut self, value: Sym, error: VerifierError) -> Result<(), VerifierError> {
        GRAPH.with_borrow_mut(|graph| graph.zero.push((value.0, error)));
        Ok(())
    }

    fn require_nonzero(&mut self, value: Sym, error: VerifierError) -> Result<(), VerifierError> {
        GRAPH.with_borrow_mut(|graph| graph.nonzero.push((value.0, error)));
        Ok(())
    }

    fn next_integer(&mut self, bytes: usize) -> Result<Sym, VerifierError> {
        assert!((1..=8).contains(&bytes));
        Ok(self.input(bytes as u8))
    }
}
