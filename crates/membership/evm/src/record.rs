// Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
// file crates/membership/evm/src/record.rs; new here: the chain's nodes (a step on a run of calldata, wide challenges)
// as `crates/leanvm/statement`'s. MIT OR Apache-2.0; see AGENTS.md.
//! A scalar that records the operations done on it, as a graph with shared subterms.

use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::{Add, Mul};

use primitives::field::F192;
use quotient::scalar::Scalar;

/// One recorded value. Operands are indices of earlier nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Const([u64; 3]),
    /// A `K`-word of the statement, the message's (0 .. 5), eight bytes big-endian each.
    Statement(u8),
    /// The big-endian number of the `len` bytes of the input at `offset`: a root's first 16 bytes or its last 24, a
    /// scalar's 24 (`quotient::transcript::root_halves`).
    Calldata { offset: u16, len: u8 },
    Add(u32, u32),
    Mul(u32, u32),
    Frobenius(u32),
    /// The transcript's seed: the chain's hash (`evm_link::chain`) of the label (`quotient::v5z::verifier::label`:
    /// the name and the IV, constants, then the resolved claim), its value the word of the state's bytes `8 .. 40`.
    Seed,
    /// The transcript's step: the chain's hash of a state's 40 bytes and of the input's bytes `from .. to`, its value
    /// as the seed's.
    Hash(u32, u16, u16),
    /// The low 192 bits of a state (its bytes `16 .. 40`): a step's first challenge.
    Low(u32),
    /// Challenge `k ≥ 1` of a step: its hash's rate bytes `16 + 24 k .. 40 + 24 k`.
    Wide(u32, u8),
}

#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<Node>,
    index: HashMap<Node, u32>,
    /// The values the verifier requires to be nonzero.
    pub nonzero: Vec<u32>,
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sym(pub u32);

fn constant_of(node: Node) -> Option<F192> {
    match node {
        Node::Const([c0, c1, c2]) => Some(F192::new(c0, c1, c2)),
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
            }
            Self(id)
        })
    }

    fn node(self) -> Node {
        GRAPH.with_borrow(|graph| graph.nodes[self.0 as usize])
    }

    fn value(self) -> Option<F192> {
        constant_of(self.node())
    }
}

impl Add for Sym {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        match (self.value(), rhs.value()) {
            (Some(a), Some(b)) => Self::constant(a + b),
            (Some(F192::ZERO), _) => rhs,
            (_, Some(F192::ZERO)) => self,
            _ if self == rhs => Self::constant(F192::ZERO),
            _ => Self::new(Node::Add(self.0.min(rhs.0), self.0.max(rhs.0))),
        }
    }
}

impl Mul for Sym {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        match (self.value(), rhs.value()) {
            (Some(a), Some(b)) => Self::constant(a * b),
            (Some(F192::ZERO), _) | (_, Some(F192::ZERO)) => Self::constant(F192::ZERO),
            (Some(F192::ONE), _) => rhs,
            (_, Some(F192::ONE)) => self,
            _ => Self::new(Node::Mul(self.0.min(rhs.0), self.0.max(rhs.0))),
        }
    }
}

impl Scalar for Sym {
    fn constant(value: F192) -> Self {
        Self::new(Node::Const([value.c0, value.c1, value.c2]))
    }

    fn frobenius(self) -> Self {
        match self.value() {
            Some(value) => Self::constant(value.frobenius()),
            None => Self::new(Node::Frobenius(self.0)),
        }
    }

    fn is_nonzero(self) -> bool {
        GRAPH.with_borrow_mut(|graph| graph.nonzero.push(self.0));
        true
    }
}
