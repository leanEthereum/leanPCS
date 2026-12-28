// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A verifier compiled to straight-line EVM code, as one contract.
//!
//! This repository's contracts are not written by hand: a verifier written on a scalar type is run on a scalar that
//! records every operation, and the recorded graph is compiled (`crates/membership/evm`, `crates/leanvm/statement`).
//! The code is straight-line, the cheapest code to run, so it grows with what the verifier computes. This crate takes
//! the compiled program, a list of [`Item`]s (code, and the values kept in memory slots), and assembles it into one
//! contract ([`assemble`]).
//!
//! # Using it from a verifier's code generator
//!
//! A code generator turns its graph into items: for each node, its operands' evaluation, its code (calldata offsets
//! as [`Item::Calldata`]) and a [`Item::Store`] if it is read again; checks with [`Item::FailIf`]; the outputs with
//! [`Item::Output`] and [`Item::CopyConst`]; then the EIP draft's `pcs_statement` of the PCS claims whose fields the
//! outputs are ([`Item::Statement`], a PIOP contract of a leanPCS proof frame, [`frame`]). [`front`] is such a
//! generator for any graph of nodes whose
//! code works on their operands on the stack ([`front::Dag`]): `crates/leanvm/statement` (`src/evm/codegen.rs`) and
//! `crates/membership/evm` (`src/codegen.rs`) give it their nodes' code, entry and outputs. [`creation_code`] deploys
//! a contract; [`sponge`] is the code of SHAKE256 (or the chain's sponge, [`chain`]) on EIP-8563's `KECCAKF1600`;
//! [`chain`] is the PIOPs' Fiat–Shamir chain. With the
//! feature `machine`, [`machine`] is the EVM the contracts run on in tests: revm with `FIELD_MUL`, `KECCAKF1600` and
//! EIP-8141's pure context.

mod assemble;
pub mod chain;
pub mod frame;
pub mod front;
#[cfg(feature = "machine")]
pub mod machine;
pub mod op;
pub mod sponge;
pub mod wire;

pub use assemble::assemble;

/// What an item's code computes, for a breakdown of the gas (a protocol's phase).
pub type Tag = &'static str;

/// One step of a straight-line program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// Instructions.
    Code(Vec<u8>),
    /// Keep the value on top of the stack in the node's memory slot too (`DUP1`, its address, `MSTORE`).
    Store(u32),
    /// Push the node's value, kept by an earlier [`Item::Store`].
    Load(u32),
    /// Pop the value into output word `k`.
    Output(usize),
    /// Copy `words` constant words, from `data` on in [`Program::data`], to output words `first` on.
    CopyConst { first: usize, words: usize, data: usize },
    /// Compute the EIP draft's `pcs_statement` ([`wire::pcs_statement`]) of a list of PCS claims and keep it to be
    /// returned ([`Ending::Statement`]): the claims' hashes `h40("leanPCS-claim", c)`, the first [`StatementSpec::given`]
    /// read from calldata, the others of [`StatementSpec::claims`] packed from output words and hashed, then
    /// `h40("leanPCS-statement", hashes || k)` (`k` the count, one byte), each `h40` SHAKE256-320 by the sponge on
    /// EIP-8563's `KECCAKF1600` ([`sponge`]). Each claim's fields are output words: the root's first 32 bytes (one word,
    /// as the claim has them), its last 8 bytes (the top 8 bytes of another word, whatever its others), the point's `n`
    /// coordinates and the value (elements of `E`, words with their top 64 bits zero);
    /// the words may be any outputs, in any order (claims may share a point's words). A claim is packed past the
    /// outputs as the EIP draft encodes it ([`wire::lean_claim_len`], `crates/pcs_claim`), after its tag.
    Statement(StatementSpec),
    /// Push `offset`, where bytes `offset..offset + len` of the call's calldata are, which the code reads.
    Calldata { offset: usize, len: usize },
    /// Pop, and revert if it is nonzero.
    FailIf,
}

/// A leanPCS claim's fields, as words of any kind (a code generator's, or the outputs' indices, [`LeanClaimWords`]):
/// its root's first 32 bytes and, in the top 8 bytes of a second word, its last 8 (its other bytes ignored: the word
/// `CALLDATALOAD` reads at the root's byte 32, say); its point's coordinates and its value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanClaim<W> {
    pub root: [W; 2],
    pub point: Vec<W>,
    pub value: W,
}

/// Where a leanPCS claim's fields are among the outputs ([`Item::Statement`]).
pub type LeanClaimWords = LeanClaim<usize>;

/// A 40-byte root as a claim's two root words: its first 32 bytes, then a word whose top 8 bytes are its last 8 and
/// whose other bytes are zero.
pub fn root_words(root: &[u8; wire::LEAN_ROOT_BYTES]) -> [[u8; 32]; 2] {
    let mut tail = [0u8; 32];
    tail[..wire::LEAN_ROOT_BYTES - 32].copy_from_slice(&root[32..]);
    [root[..32].try_into().expect("32 bytes"), tail]
}

impl<W> LeanClaim<W> {
    /// Its fields in the claim's order: the root's two words, the point, the value.
    pub fn words(&self) -> Vec<W>
    where
        W: Clone,
    {
        self.root
            .iter()
            .chain(&self.point)
            .chain([&self.value])
            .cloned()
            .collect()
    }

    /// The claim whose fields in order ([`Self::words`]) are `words`: the root's two, the point, the value.
    ///
    /// # Panics
    ///
    /// If there are fewer than three words.
    pub fn from_words(words: &[W]) -> Self
    where
        W: Clone,
    {
        assert!(words.len() >= 3, "a claim's root (two words), point and value");
        let (value, rest) = words.split_last().expect("words");
        LeanClaim {
            root: [rest[0].clone(), rest[1].clone()],
            point: rest[2..].to_vec(),
            value: value.clone(),
        }
    }

    /// The same claim, each field mapped.
    pub fn map<V>(&self, mut f: impl FnMut(&W) -> V) -> LeanClaim<V> {
        LeanClaim {
            root: [f(&self.root[0]), f(&self.root[1])],
            point: self.point.iter().map(&mut f).collect(),
            value: f(&self.value),
        }
    }

    /// The claim's bytes: `66 + 24 n`.
    pub fn claim_len(&self) -> usize {
        wire::lean_claim_len(self.point.len())
    }
}

/// The claims a contract's statement hashes ([`Item::Statement`], the EIP draft's `pcs_statement`), in order: `given`
/// claim hashes (40 bytes each) at a calldata offset, which the contract does not check (the transcript carries them,
/// a recursion's inner claims, hashed in its circuit), then `claims`, each packed from output words and hashed.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct StatementSpec {
    /// The calldata offset of the given hashes and how many there are.
    pub given: Option<(usize, usize)>,
    pub claims: Vec<LeanClaimWords>,
}

impl StatementSpec {
    /// The statement's claims, given and computed: `1` to `MAX_PCS_CLAIMS_PER_STATEMENT`.
    pub fn len(&self) -> usize {
        self.given.map_or(0, |(_, k)| k) + self.claims.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The distinct words of `claims`' fields, in the order they first appear, and each claim's fields as indices of
/// them: the outputs a program writes once each however many claims read them (claims sharing a point's
/// coordinates, or a commitment), and the [`LeanClaimWords`] its checks read.
pub fn lean_claim_outputs<W: Clone + PartialEq>(claims: &[LeanClaim<W>]) -> (Vec<W>, Vec<LeanClaimWords>) {
    let mut words: Vec<W> = Vec::new();
    let fields = claims
        .iter()
        .map(|claim| {
            claim.map(|w| match words.iter().position(|x| x == w) {
                Some(k) => k,
                None => {
                    words.push(w.clone());
                    words.len() - 1
                }
            })
        })
        .collect();
    (words, fields)
}

/// How the program ends, once its outputs are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ending {
    /// Return the outputs.
    Return,
    /// Return the 40 bytes of the statement [`Item::Statement`] computed.
    Statement,
}

/// A straight-line program: what a code generator hands to [`assemble`].
#[derive(Clone, Debug)]
pub struct Program {
    /// Each item, and what its code computes.
    pub items: Vec<(Item, Tag)>,
    /// The constants [`Item::CopyConst`] copies.
    pub data: Vec<u8>,
    /// Bytes of memory, from 0, that the code uses as scratch (hashing); the slots start there.
    pub scratch: usize,
    /// Words of the outputs region.
    pub outputs: usize,
    pub ending: Ending,
}

impl Program {
    /// The program's checks, each one `JUMPDEST` in a measuring build.
    pub fn checks(&self) -> usize {
        self.items.iter().filter(|(item, _)| *item == Item::FailIf).count()
    }
}

/// The tags of the code the assembler adds.
#[derive(Clone, Copy, Debug)]
pub struct Tags {
    /// A measuring build's `JUMPDEST` after each check.
    pub measure: Tag,
    /// The ending, once the outputs are written.
    pub ending: Tag,
    /// The revert and the data after the code.
    pub tail: Tag,
}

impl Default for Tags {
    fn default() -> Self {
        Self {
            measure: "measurement only (JUMPDEST after each check, subtracted)",
            ending: "ending",
            tail: "revert, data",
        }
    }
}

/// How code is laid out.
#[derive(Clone, Copy)]
pub struct Options {
    /// Bytes of a pushed jump destination or code offset: 2 for code under 64 KB, 3 under 16 MB.
    pub jump_width: usize,
    /// A failed check jumps to the instruction after it instead of the revert (a `JUMPDEST`), so that any calldata
    /// runs the whole code: the gas of a valid proof plus one per check.
    pub measure: bool,
    pub tags: Tags,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            jump_width: 2,
            measure: false,
            tags: Tags::default(),
        }
    }
}

/// A contract's code.
#[derive(Clone, Debug)]
pub struct Assembled {
    pub code: Vec<u8>,
    /// The tag of each byte.
    pub tags: Vec<Tag>,
    /// Memory it touches, in words.
    pub memory_words: usize,
}

/// The creation code of `runtime`, which takes no constructor arguments: it reverts on value or on init code of
/// another length, else returns `runtime`.
pub fn creation_code(runtime: &[u8]) -> Vec<u8> {
    use crate::op::*;
    // The revert is the last 4 bytes of the `prefix` bytes before the code.
    let build = |prefix: usize| {
        let length = [
            &[CODESIZE][..],
            &push_fixed(prefix + runtime.len(), 2),
            &[XOR, CALLVALUE, OR],
        ];
        let mut code = [&length.concat()[..], &push_fixed(prefix - 4, 2), &[JUMPI]].concat();
        // The code, to memory at 0.
        let copy = [
            &push_fixed(runtime.len(), 2)[..],
            &push_fixed(prefix, 2),
            &[PUSH0, CODECOPY],
        ];
        code.extend(copy.concat());
        code.extend(
            [
                &push_fixed(runtime.len(), 2)[..],
                &[PUSH0, RETURN, JUMPDEST, PUSH0, PUSH0, REVERT],
            ]
            .concat(),
        );
        code
    };
    let prefix = build(4).len();
    [build(prefix), runtime.to_vec()].concat()
}
