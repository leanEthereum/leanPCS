// Part of this repository; the assembly of a straight-line program (values kept in memory slots reused after their
// last read, one revert, constants copied from the code) is moved here from crates/membership/evm/src/codegen.rs
// (adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6) and
// crates/leanvm_statement/src/evm/codegen.rs, unchanged; new here: the checks of declared PCS claims (a frame's one
// payload `K320` of its list of claims) and the statement of a PIOP contract. MIT OR Apache-2.0; see AGENTS.md.
//! A program's code, as one contract.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use crate::op::*;
use crate::wire::{CLAIM_TAG, H40_BYTES, MAX_PCS_VARIABLES, PAYLOAD_AT, STATEMENT_TAG, VERSION};
use crate::{Assembled, Ending, Item, LeanClaim, LeanClaimWords, Options, Program, StatementSpec, Tag};

/// The memory slot of each node an [`Item::Store`] keeps, by id, and the number of slots: a slot is free again after
/// its node's last read.
fn allocate(program: &Program) -> (HashMap<u32, usize>, usize) {
    let mut reads: HashMap<u32, u32> = HashMap::new();
    for (item, _) in &program.items {
        if let Item::Load(id) = item {
            *reads.entry(*id).or_default() += 1;
        }
    }
    let mut slot = HashMap::new();
    let (mut free, mut slots) = (BinaryHeap::new(), 0);
    for (item, _) in &program.items {
        match item {
            Item::Store(id) => {
                let s = free.pop().map_or_else(
                    || {
                        slots += 1;
                        slots - 1
                    },
                    |Reverse(s)| s,
                );
                slot.insert(*id, s);
            }
            Item::Load(id) => {
                assert!(slot.contains_key(id), "node {id} is read before it is kept");
                let left = reads.get_mut(id).expect("a read");
                *left -= 1;
                if *left == 0 {
                    free.push(Reverse(slot[id]));
                }
            }
            _ => {}
        }
    }
    (slot, slots)
}

/// Code being laid out, and the tag of each of its bytes.
#[derive(Default)]
struct Out {
    code: Vec<u8>,
    tags: Vec<Tag>,
}

impl Out {
    fn put(&mut self, bytes: &[u8], tag: Tag) {
        self.code.extend_from_slice(bytes);
        self.tags.resize(self.code.len(), tag);
    }
}

/// Where the program's memory is: its scratch from 0, then its slots, its outputs (`returned`) and past them its
/// claims' packing (`pack`).
struct Memory {
    returned: usize,
    outputs: usize,
    pack: usize,
}

/// The program as one contract.
pub fn assemble(program: &Program, options: &Options) -> Assembled {
    let (slot, slots) = allocate(program);
    let w = options.jump_width;
    let returned = program.scratch + 32 * slots;
    let memory = Memory {
        returned,
        outputs: program.outputs,
        pack: returned + 32 * program.outputs,
    };
    let address = |id: u32| program.scratch + 32 * slot[&id];
    let tags = &options.tags;

    // `other`: the other entry; `fail`: the revert; `data_at`: the constants.
    let lay = |other: usize, fail: usize, data_at: usize| {
        let mut out = Out::default();
        // A check: jump to the revert if the top of the stack is nonzero, or, measuring, to the next instruction.
        let check = |out: &mut Out, tag: Tag| {
            if options.measure {
                let next = out.code.len() + w + 2;
                out.put(&[&push_fixed(next, w)[..], &[JUMPI]].concat(), tag);
                out.put(&[JUMPDEST], tags.measure);
            } else {
                out.put(&[&push_fixed(fail, w)[..], &[JUMPI]].concat(), tag);
            }
        };
        for (item, tag) in &program.items {
            let tag = *tag;
            match item {
                Item::Code(bytes) => out.put(bytes, tag),
                Item::Store(id) => out.put(&[&[DUP1][..], &push_usize(address(*id)), &[MSTORE]].concat(), tag),
                Item::Load(id) => out.put(&[&push_usize(address(*id))[..], &[MLOAD]].concat(), tag),
                Item::Output(k) => out.put(&[&push_usize(returned + 32 * k)[..], &[MSTORE]].concat(), tag),
                Item::Calldata { offset, .. } => out.put(&push_usize(*offset), tag),
                Item::CopyConst { first, words, data } => {
                    let bytes = [
                        &push_usize(32 * words)[..],
                        &push_fixed(data_at + data, w),
                        &push_usize(returned + 32 * first),
                        &[CODECOPY],
                    ];
                    out.put(&bytes.concat(), tag);
                }
                Item::DeclaredLeanClaims(claims) => {
                    out.put(&declared_claims(claims, &memory), tag);
                    check(&mut out, tag);
                }
                Item::Statement(spec) => out.put(&statement(spec, &memory), tag),
                Item::FailIf => check(&mut out, tag),
                Item::OtherIf => out.put(&[&push_fixed(other, w)[..], &[JUMPI]].concat(), tag),
            }
        }
        let ending = match program.ending {
            Ending::Return => [&push_usize(32 * program.outputs)[..], &push_usize(returned), &[RETURN]].concat(),
            // The word 1, which an account without code does not return.
            Ending::Attest => [&push_usize(1)[..], &[PUSH0, MSTORE], &push_usize(32), &[PUSH0, RETURN]].concat(),
            Ending::Statement => {
                let spec = program.items.iter().find_map(|(item, _)| match item {
                    Item::Statement(spec) => Some(spec),
                    _ => None,
                });
                let at = memory.pack + statement_at(spec.expect("a statement computed"));
                [&push_usize(H40_BYTES)[..], &push_usize(at), &[RETURN]].concat()
            }
        };
        out.put(&ending, tags.ending);
        out
    };
    // Laid out twice: every jump destination is pushed in `w` bytes, so the first pass gives the addresses.
    let body = lay(0, 0, 0).code.len();
    let fail = body + options.other.map_or(0, |other| other(0).0.len());
    let other = if options.other.is_some() { body } else { fail };
    let Out { mut code, mut tags } = lay(other, fail, fail + REVERT_CODE.len());
    let mut other_patch = None;
    if let Some(make) = options.other {
        let (tail, patch) = make(fail);
        other_patch = patch.map(|at| code.len() + at);
        code.extend(tail);
    }
    code.extend(REVERT_CODE);
    if program
        .items
        .iter()
        .any(|(item, _)| matches!(item, Item::CopyConst { .. }))
    {
        code.extend_from_slice(&program.data);
    }
    tags.resize(code.len(), options.tags.tail);
    // The memory the claims' packing takes past the outputs.
    let buffer = (program.items.iter())
        .filter_map(|(item, _)| match item {
            // The first claim's header word (the list's bytes start at 30), the claims and the suffix byte.
            Item::DeclaredLeanClaims(claims) => Some(30 + claims.iter().map(LeanClaim::claim_len).sum::<usize>() + 1),
            // The claims' buffer, then the statement's: its tag's word, the hashes, the suffix's word.
            Item::Statement(spec) => Some(statement_at(spec) + 32 + 40 * spec.len() + 32),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    Assembled {
        code,
        tags,
        memory_words: (memory.pack + buffer).div_ceil(32),
        other_patch,
    }
}

/// Where, from `pack`, an [`Item::Statement`] leaves its statement: past a claim's buffer (30 bytes before the claim,
/// the longest claim, the suffix byte), rounded to words.
fn statement_at(spec: &StatementSpec) -> usize {
    let longest = spec.claims.iter().map(LeanClaim::claim_len).max().unwrap_or(0);
    (30 + longest + 1).div_ceil(32) * 32
}

/// [`Item::DeclaredLeanClaims`], the frame's index on the stack: the claims' encodings concatenated from `pack + 30`
/// on, the last claim packed first (a claim's packing writes the 30 bytes before its start, which are the previous
/// claim's tail, packed after it); then `K320` of the list (the suffix byte after it, two hashes) and the payload's two
/// words compared. Leaves the difference, zero iff they are equal.
fn declared_claims(claims: &[LeanClaimWords], memory: &Memory) -> Vec<u8> {
    assert!(!claims.is_empty(), "a list of claims");
    let mut bytes = Vec::new();
    let mut starts = Vec::with_capacity(claims.len());
    let mut len = 0;
    for words in claims {
        starts.push(memory.pack + len);
        len += words.claim_len();
    }
    for (words, &at) in claims.iter().zip(&starts).rev() {
        bytes.extend(pack_claim(words, at, memory, &[VERSION, words.point.len() as u8]));
    }
    let start = memory.pack + 30;
    bytes.extend(two_hashes(start, start + len, len));
    // [index, h0, h1]: the payload's second word's top 8 bytes against h1's, then its first against h0.
    bytes.push(DUP3);
    bytes.extend(push_usize(PAYLOAD_AT + 32));
    bytes.extend([FRAMEDATALOAD, XOR]);
    bytes.extend(push_usize(192));
    bytes.extend([SHR, SWAP2]);
    bytes.extend(push_usize(PAYLOAD_AT));
    bytes.extend([FRAMEDATALOAD, XOR, OR]);
    bytes
}

/// [`Item::Statement`]: the statement's tag's word at `sb` (the tag in its low 17 bytes, the hashes from `sb + 32`),
/// the given hashes copied from calldata, each claim packed at `pack` after its tag (the header word `tag || VERSION
/// || n` in the low 15 bytes of the word at `pack`, the claim from `pack + 30`), hashed twice and its hash written in
/// its place (the second digest's word after the first: its 24 tail bytes overwritten by the next hash, or past the
/// hashes), then the statement's two hashes, left at `sb` (40 bytes).
fn statement(spec: &StatementSpec, memory: &Memory) -> Vec<u8> {
    let pack = memory.pack;
    let sb = pack + statement_at(spec);
    let k = spec.len();
    let mut bytes = Vec::new();
    bytes.extend(push(STATEMENT_TAG));
    bytes.extend(push_usize(sb));
    bytes.push(MSTORE);
    let given = spec.given.map_or(0, |(_, k)| k);
    if let Some((offset, count)) = spec.given {
        bytes.extend(push_usize(40 * count));
        bytes.extend(push_usize(offset));
        bytes.extend(push_usize(sb + 32));
        bytes.push(CALLDATACOPY);
    }
    for (j, words) in spec.claims.iter().enumerate() {
        let header = [CLAIM_TAG, &[VERSION, words.point.len() as u8]].concat();
        bytes.extend(pack_claim(words, pack, memory, &header));
        let len = words.claim_len();
        bytes.extend(two_hashes(
            pack + 30 - CLAIM_TAG.len(),
            pack + 30 + len,
            CLAIM_TAG.len() + len,
        ));
        let at = sb + 32 + 40 * (given + j);
        bytes.extend(push_usize(at + 32));
        bytes.push(MSTORE);
        bytes.extend(push_usize(at));
        bytes.push(MSTORE);
    }
    bytes.extend(two_hashes(
        sb + 32 - STATEMENT_TAG.len(),
        sb + 32 + 40 * k,
        STATEMENT_TAG.len() + 40 * k,
    ));
    bytes.extend(push_usize(sb + 32));
    bytes.push(MSTORE);
    bytes.extend(push_usize(sb));
    bytes.push(MSTORE);
    bytes
}

/// The code that packs a leanPCS claim at `at` (its bytes from `at + 30`) from its fields' output words: `header`
/// (big-endian, at most 30 bytes: `VERSION || n`, or a tag before them) the low bytes of the word at `at`, the 40-byte
/// root `at + 32 .. at + 72`, the elements from `at + 72` on, stored last first, each 8 bytes before its place (its
/// top 8 zero bytes land on the previous element's tail); the out-of-domain answer's word with the root's last 8
/// bytes (the tail word's top 8) as its top 8, at `at + 64`; the root's first 32 bytes at `at + 32`; then the header.
/// Writes nothing before `at` nor past the claim.
fn pack_claim(words: &LeanClaimWords, at: usize, memory: &Memory, header: &[u8]) -> Vec<u8> {
    let n = words.point.len();
    // What the packing takes of the fields' words, checked as the code is laid out: each an output word; `n` in the
    // header's one byte (1 to 32); the root's head a word of its own, its tail another (whose top 8 bytes are ORed
    // into the answer's word: the answer is that same word, a slot `root[32..40] || ood`, or an element's, its top 8
    // bytes zero). The words' top bytes themselves are the code generator's to keep so (elements read as 24 bytes or
    // computed below `2^192`).
    assert!(
        words.words().iter().all(|&w| w < memory.outputs),
        "a claim's fields are output words"
    );
    assert!(
        (1..=MAX_PCS_VARIABLES).contains(&n),
        "a claim of 1 to {MAX_PCS_VARIABLES} variables, not {n}"
    );
    assert!(
        words.root[0] != words.root[1] && words.root[0] != words.ood,
        "a claim's root head is a word of its own, not its tail's nor the answer's"
    );
    assert!(header.len() <= 30 && header.ends_with(&[VERSION, n as u8]));
    let word = |k: usize| memory.returned + 32 * k;
    let mut bytes = Vec::new();
    let elements: Vec<usize> = [words.ood]
        .into_iter()
        .chain(words.point.iter().copied())
        .chain([words.value])
        .collect();
    for (k, &w) in elements.iter().enumerate().skip(1).rev() {
        bytes.extend(push_usize(word(w)));
        bytes.push(MLOAD);
        bytes.extend(push_usize(at + 72 + 24 * k - 8));
        bytes.push(MSTORE);
    }
    bytes.extend(push_usize(word(words.root[1])));
    bytes.push(MLOAD);
    bytes.extend(push_usize(192));
    bytes.push(SHR);
    bytes.extend(push_usize(192));
    bytes.push(SHL);
    bytes.extend(push_usize(word(words.ood)));
    bytes.extend([MLOAD, OR]);
    bytes.extend(push_usize(at + 64));
    bytes.push(MSTORE);
    bytes.extend(push_usize(word(words.root[0])));
    bytes.push(MLOAD);
    bytes.extend(push_usize(at + 32));
    bytes.push(MSTORE);
    bytes.extend(push(header));
    bytes.extend(push_usize(at));
    bytes.push(MSTORE);
    bytes
}

/// The code that hashes `len` bytes from `start`, ending at `end`, twice: with the suffix byte `0x00` at `end`, then
/// `0x01`; it leaves the two digests on the stack, the second on top.
fn two_hashes(start: usize, end: usize, len: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    for suffix in [0usize, 1] {
        bytes.extend(push_usize(suffix));
        bytes.extend(push_usize(end));
        bytes.push(MSTORE8);
        bytes.extend(push_usize(len + 1));
        bytes.extend(push_usize(start));
        bytes.push(KECCAK256);
    }
    bytes
}
