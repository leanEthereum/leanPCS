// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A verifier compiled to straight-line EVM code, as one contract.
//!
//! This repository's contracts are not written by hand: a verifier written on a scalar type is run on a scalar that
//! records every operation, and the recorded graph is compiled (`crates/membership/evm`, `crates/leanvm/statement`).
//! The code is straight-line, the cheapest code to run, so it grows with what the verifier computes: the membership
//! verifier is 4,912 bytes, π2's 9,936 (10,250 at 400 signatures). This crate takes the compiled program, a list of
//! [`Item`]s (code, and the values kept in memory slots), and assembles it into one contract ([`assemble`]).
//!
//! # Using it from a verifier's code generator
//!
//! A code generator turns its graph into items: for each node, its operands' evaluation, its code (calldata offsets
//! as [`Item::Calldata`]) and a [`Item::Store`] if it is read again; checks with [`Item::FailIf`]; the outputs with
//! [`Item::Output`] and [`Item::CopyConst`] and the checks of the PCS claims declared (the EIP draft's encoding,
//! packed from their fields' words, [`wire`]; a frame of PCS claims declares one list of claims by one `K320`
//! payload) with [`declared_lean_claims`]. [`front`] is such a generator for any graph of
//! nodes whose code works on their operands on the stack ([`front::Dag`]): `crates/leanvm/statement`
//! (`src/evm/codegen.rs`) and `crates/membership/evm` (`src/codegen.rs`) give it their nodes' code, entry and
//! outputs. [`creation_code`] deploys a contract. With the feature `machine`, [`machine`] is the EVM the contracts
//! run on in tests: revm with `FIELD_MUL` and EIP-8141's frames.

mod assemble;
pub mod frame;
pub mod front;
#[cfg(feature = "machine")]
pub mod machine;
pub mod op;
pub mod wire;

use assemble::assemble_program;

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
    /// With a frame's index on top of the stack: revert unless that frame's payload (40 bytes, at
    /// [`wire::PAYLOAD_AT`]) is `K320` of the list of these leanPCS claims, their encodings (the EIP draft's,
    /// [`wire::lean_claim_len`], `crates/pcs_claim`) concatenated in order. Each claim's fields are output words: the
    /// root's first 32 bytes (one word, as the claim has them), its last 8 bytes (the top 8 bytes of another word,
    /// whatever its others), the out-of-domain answer (its top 64 bits zero or the root's last 8 bytes, as a storage
    /// slot `root[32..40] || ood` holds them), the point's `n` coordinates and the value (elements of `E`, words with
    /// their top 64 bits zero). The claims' `Σ (90 + 24 n)` bytes are packed past the outputs, a suffix byte written
    /// after them, and hashed twice (`0x00`, then `0x01`): the first digest is compared with `FRAMEDATALOAD(1)`, the
    /// top 8 bytes of the second with the top 8 of `FRAMEDATALOAD(33)`. Pops the index. The words may be any outputs,
    /// in any order (claims may share a point's words).
    DeclaredLeanClaims(Vec<LeanClaimWords>),
    /// Compute the EIP draft's `pcs_statement` ([`wire::pcs_statement`]) of a list of PCS claims and keep it to be
    /// returned ([`Ending::Statement`]): the claims' hashes `h40("leanPCS-claim", c)`, the first [`StatementSpec::given`]
    /// copied from calldata, the others of [`StatementSpec::claims`] packed from output words (as
    /// [`Item::DeclaredLeanClaims`] packs them) and hashed, then `h40("leanPCS-statement", hashes)`.
    Statement(StatementSpec),
    /// Push `offset`, where bytes `offset..offset + len` of the call's calldata are, which the code reads.
    Calldata { offset: usize, len: usize },
    /// Pop, and revert if it is nonzero.
    FailIf,
    /// Pop, and jump to the other entry ([`Options::other`]; the revert if there is none) if it is nonzero.
    OtherIf,
}

/// A leanPCS claim's fields, as words of any kind (a code generator's, or the outputs' indices, [`LeanClaimWords`]):
/// its root's first 32 bytes and, in the top 8 bytes of a second word, its last 8 (its other bytes ignored: the word
/// `CALLDATALOAD` reads at the root's byte 32, or a slot `root[32..40] || ood`); its out-of-domain answer (its top 64
/// bits zero, or the root's last 8 bytes), its point's coordinates and its value; and the frame of PCS claims whose list
/// it is in ([`Item::DeclaredLeanClaims`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanClaim<W> {
    pub root: [W; 2],
    pub ood: W,
    pub point: Vec<W>,
    pub value: W,
    /// The frame of PCS claims whose list it is in, counted from the frame the caller names ([`frame_index`]): `0`
    /// that frame, `1` the next.
    pub frame: usize,
}

/// Where a leanPCS claim's fields are among the outputs ([`Item::DeclaredLeanClaims`]).
pub type LeanClaimWords = LeanClaim<usize>;

impl<W> LeanClaim<W> {
    /// Its fields in the claim's order: the root's two words, the out-of-domain answer, the point, the value.
    pub fn words(&self) -> Vec<W>
    where
        W: Clone,
    {
        self.root
            .iter()
            .chain([&self.ood])
            .chain(&self.point)
            .chain([&self.value])
            .cloned()
            .collect()
    }

    /// The same claim, each field mapped.
    pub fn map<V>(&self, mut f: impl FnMut(&W) -> V) -> LeanClaim<V> {
        LeanClaim {
            root: [f(&self.root[0]), f(&self.root[1])],
            ood: f(&self.ood),
            point: self.point.iter().map(&mut f).collect(),
            value: f(&self.value),
            frame: self.frame,
        }
    }

    /// The claim's bytes: `90 + 24 n`.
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

    /// Bytes of memory its computation takes past the outputs: a claim's buffer (30 bytes before it, the longest
    /// claim, the suffix byte), rounded to words, then the statement's (its tag's word, the hashes, the suffix).
    pub fn buffer(&self) -> usize {
        self.statement_at() + 32 + 40 * self.len() + 32
    }

    /// Where, from the start of its buffer, the statement's buffer is: past the claims' buffer.
    pub fn statement_at(&self) -> usize {
        let longest = self.claims.iter().map(LeanClaim::claim_len).max().unwrap_or(0);
        (30 + longest + 1).div_ceil(32) * 32
    }
}

/// Bytes of memory the packing of a list of claims takes past the outputs: the first claim's header word (the list's
/// bytes start at 30), the claims' bytes and the suffix byte.
pub fn list_buffer<W>(claims: &[LeanClaim<W>]) -> usize {
    30 + claims.iter().map(LeanClaim::claim_len).sum::<usize>() + 1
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
    /// Return the word 1 (after its checks of the declared claims passed).
    Attest,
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
    /// The length of calldata, which the program's entry checks.
    pub calldata_len: usize,
}

impl Program {
    /// The data a run of items needs in its code: all of it if it copies any.
    fn data_of(&self, items: &[(Item, Tag)]) -> Vec<u8> {
        let copies = items.iter().any(|(item, _)| matches!(item, Item::CopyConst { .. }));
        if copies { self.data.clone() } else { Vec::new() }
    }

    /// The program's checks, each one `JUMPDEST` in a measuring build.
    pub fn checks(&self) -> usize {
        let checks = |item: &Item| matches!(item, Item::FailIf | Item::DeclaredLeanClaims(_));
        self.items.iter().filter(|(item, _)| checks(item)).count()
    }
}

/// Items that push the index of the transaction's frame of PCS claims `frame` after the one the caller names, which
/// it gives as the last byte of the calldata (of `calldata_len` bytes): the named frame for `frame = 0`, the next for
/// `1` (π2's: π1's claims in the named frame, its own in the next). A transaction may so carry several proofs, each
/// naming its own frames.
pub fn frame_index(calldata_len: usize, frame: usize) -> Vec<Item> {
    use crate::op::{ADD, CALLDATALOAD, SHR, push_usize};
    let mut code = [&[CALLDATALOAD][..], &push_usize(248), &[SHR]].concat();
    if frame > 0 {
        code.extend(push_usize(frame));
        code.push(ADD);
    }
    vec![
        Item::Calldata {
            offset: calldata_len - 1,
            len: 1,
        },
        Item::Code(code),
    ]
}

/// Items that revert unless frame `frame` ([`frame_index`]) is a dependency verification frame of PCS claims: its mode
/// `DEP_VERIFY_FRAME_MODE`, its first byte `PCS_SCHEME`, and its length exactly `1 + 40` ([`wire::FRAME_BYTES`]:
/// `FRAMEDATALOAD` pads with zeros, so without the length a frame cut inside its payload would pass when the
/// payload's missing bytes are zero, and bytes after the payload would pass as well). Its payload then declares a list
/// of PCS claims; the same bytes elsewhere (a message hash of a leanSPHINCS frame, which its sender chooses, say)
/// declare nothing.
pub fn pcs_frame_check(calldata_len: usize, frame: usize) -> Vec<Item> {
    use crate::op::*;
    let mut items = frame_index(calldata_len, frame);
    let check = [
        &push_usize(FRAMEPARAM_MODE.into())[..],
        &[DUP2, FRAMEPARAM],
        &push_usize(DEP_VERIFY_FRAME_MODE.into()),
        &[XOR],
        &push_usize(FRAMEPARAM_LEN.into()),
        &[DUP3, FRAMEPARAM],
        &push_usize(wire::FRAME_BYTES),
        &[XOR, OR, SWAP1, PUSH0, FRAMEDATALOAD],
        &push_usize(248),
        &[SHR],
        &push_usize(PCS_SCHEME.into()),
        &[XOR, OR],
    ];
    items.push(Item::Code(check.concat()));
    items.push(Item::FailIf);
    items
}

/// Items that revert unless frame `frame`'s payload is `K320` of the list of the leanPCS claims of `claims`, in order.
pub fn declare_lean_claims(calldata_len: usize, frame: usize, claims: Vec<LeanClaimWords>) -> Vec<Item> {
    assert!(!claims.is_empty(), "a list of claims");
    let mut items = frame_index(calldata_len, frame);
    items.push(Item::DeclaredLeanClaims(claims));
    items
}

/// [`pcs_frame_check`] of each of the `frames` frames from the one the caller names on, then [`declare_lean_claims`]
/// of each frame's claims (those of `claims` whose [`LeanClaim::frame`] it is, in their order). A frame no claim is in
/// is checked a frame of PCS claims and its payload left to the code to read (π2's frame of π1's claims hashed in its
/// circuit).
pub fn declared_lean_claims(calldata_len: usize, frames: usize, claims: &[LeanClaimWords]) -> Vec<Item> {
    assert!(claims.iter().all(|c| c.frame < frames), "a claim's frame is one of the frames checked");
    let mut items: Vec<Item> = (0..frames).flat_map(|f| pcs_frame_check(calldata_len, f)).collect();
    for f in 0..frames {
        let list: Vec<LeanClaimWords> = claims.iter().filter(|c| c.frame == f).cloned().collect();
        if !list.is_empty() {
            items.extend(declare_lean_claims(calldata_len, f, list));
        }
    }
    items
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

/// Code the other entry runs: given the revert's address, its bytes, and where in them a word is to be written at
/// deployment (an owner), if anywhere.
pub type Other<'a> = &'a dyn Fn(usize) -> (Vec<u8>, Option<usize>);

/// How code is laid out.
#[derive(Clone, Copy)]
pub struct Options<'a> {
    /// Bytes of a pushed jump destination or code offset: 2 for code under 64 KB, 3 under 16 MB.
    pub jump_width: usize,
    /// A failed check jumps to the instruction after it instead of the revert (a `JUMPDEST`), so that any calldata
    /// runs the whole code: the gas of a valid proof plus one per check.
    pub measure: bool,
    /// The other entry, placed after the code and before the revert.
    pub other: Option<Other<'a>>,
    pub tags: Tags,
}

impl Default for Options<'_> {
    fn default() -> Self {
        Self {
            jump_width: 2,
            measure: false,
            other: None,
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
    /// Where [`Options::other`]'s word to write at deployment is.
    pub other_patch: Option<usize>,
    /// Memory slots it reuses.
    pub slots: usize,
}

/// The program as one contract.
pub fn assemble(program: &Program, options: &Options) -> Assembled {
    assemble_program(program, options)
}

/// The creation code of `runtime`, which the constructor's arguments follow in the init code: one word for each of
/// `slots`, which it stores there, then, with `owner_at`, an owner word, which it writes into the code at `owner_at`
/// (the word of a `PUSH32` there, [`Options::other`]'s). It reverts on value or on arguments of another length, else
/// returns `runtime`.
pub fn creation_code(runtime: &[u8], slots: &[u8], owner_at: Option<usize>) -> Vec<u8> {
    use crate::op::*;
    let arguments = 32 * (slots.len() + usize::from(owner_at.is_some()));
    // The revert is the last 4 bytes of the `prefix` bytes before the code.
    let build = |prefix: usize| {
        let length = [
            &[CODESIZE][..],
            &push_fixed(prefix + runtime.len() + arguments, 2),
            &[XOR, CALLVALUE, OR],
        ];
        let mut code = [&length.concat()[..], &push_fixed(prefix - 4, 2), &[JUMPI]].concat();
        // The code and the arguments, to memory at 0.
        let copy = [
            &push_fixed(runtime.len() + arguments, 2)[..],
            &push_fixed(prefix, 2),
            &[PUSH0, CODECOPY],
        ];
        code.extend(copy.concat());
        for (k, &slot) in slots.iter().enumerate() {
            let store = [
                &push_fixed(runtime.len() + 32 * k, 2)[..],
                &[MLOAD],
                &push_usize(slot.into()),
                &[SSTORE],
            ];
            code.extend(store.concat());
        }
        if let Some(at) = owner_at {
            let owner = [
                &push_fixed(runtime.len() + 32 * slots.len(), 2)[..],
                &[MLOAD],
                &push_fixed(at, 2),
                &[MSTORE],
            ];
            code.extend(owner.concat());
        }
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
