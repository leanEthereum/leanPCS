// Part of this repository; the assembly of a straight-line program (values kept in memory slots reused after their
// last read, one revert, constants copied from the code, since then the checks of declared PCS claims) is moved here from
// crates/membership/evm/src/codegen.rs (adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6) and crates/leanvm_statement/src/evm/codegen.rs, unchanged; since
// 2026-12-19 a frame's one payload is `K320` of its list of claims. MIT OR Apache-2.0; see AGENTS.md.
//! A program's code, as one contract.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use crate::op::*;
use crate::{Assembled, Ending, Item, Options, Program, Tag};

/// Where the program keeps what it computes, once its slots are allocated.
struct Layout {
    /// The slot of each node kept in memory, by id.
    slot: HashMap<u32, usize>,
    slots: usize,
    /// Where the outputs start, after the slots.
    region: usize,
}

fn allocate(program: &Program) -> Layout {
    // A slot is free again after its node's last read.
    let mut reads: HashMap<u32, u32> = HashMap::new();
    for (item, _) in &program.items {
        if let Item::Load(id) = item {
            *reads.entry(*id).or_default() += 1;
        }
    }
    let mut slot = HashMap::new();
    let (mut free, mut n_slots) = (BinaryHeap::new(), 0);
    for (item, _) in &program.items {
        match item {
            Item::Store(id) => {
                let s = free.pop().map_or_else(
                    || {
                        n_slots += 1;
                        n_slots - 1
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
    Layout {
        slot,
        slots: n_slots,
        region: program.scratch + 32 * n_slots,
    }
}

/// The program's code, and the lengths it was laid out with.
pub(crate) fn assemble_program(program: &Program, options: &Options) -> Assembled {
    let layout = allocate(program);
    let w = options.jump_width;
    let address = |id: u32| -> usize { program.scratch + 32 * layout.slot[&id] };
    let returned = layout.region;
    // Where declared PCS claims are packed to be hashed: past the outputs.
    let pack = returned + 32 * program.outputs;
    let buffer = (program.items.iter())
        .filter_map(|(item, _)| match item {
            Item::DeclaredLeanClaims(claims) => Some(crate::list_buffer(claims)),
            Item::Statement(spec) => Some(spec.buffer()),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    // Where an `Item::Statement` leaves the statement, which `Ending::Statement` returns.
    let statement_at = program.items.iter().find_map(|(item, _)| match item {
        Item::Statement(spec) => Some(pack + spec.statement_at()),
        _ => None,
    });
    let tags = &options.tags;

    // `other`: the other entry; `fail`: the revert; `data_at`: the constants.
    let lay = |other: usize, fail: usize, data_at: usize| {
        let mut code: Vec<u8> = Vec::new();
        let mut tag_of: Vec<Tag> = Vec::new();
        let put = |code: &mut Vec<u8>, tag_of: &mut Vec<Tag>, bytes: &[u8], tag: Tag| {
            code.extend_from_slice(bytes);
            tag_of.resize(code.len(), tag);
        };
        // A check: jump to the revert if the top of the stack is nonzero, or, measuring, to the next instruction.
        let check_at = |code: &mut Vec<u8>, tag_of: &mut Vec<Tag>, tag: Tag| {
            if options.measure {
                let next = code.len() + w + 2;
                code.extend([&push_fixed(next, w)[..], &[JUMPI]].concat());
                tag_of.resize(code.len(), tag);
                code.push(JUMPDEST);
                tag_of.resize(code.len(), tags.measure);
            } else {
                code.extend([&push_fixed(fail, w)[..], &[JUMPI]].concat());
                tag_of.resize(code.len(), tag);
            }
        };
        for (item, tag) in &program.items {
            let tag = *tag;
            match *item {
                Item::Code(ref bytes) => put(&mut code, &mut tag_of, bytes, tag),
                Item::Store(id) => put(
                    &mut code,
                    &mut tag_of,
                    &[&[DUP1][..], &push_usize(address(id)), &[MSTORE]].concat(),
                    tag,
                ),
                Item::Load(id) => put(
                    &mut code,
                    &mut tag_of,
                    &[&push_usize(address(id))[..], &[MLOAD]].concat(),
                    tag,
                ),
                Item::Output(k) => put(
                    &mut code,
                    &mut tag_of,
                    &[&push_usize(returned + 32 * k)[..], &[MSTORE]].concat(),
                    tag,
                ),
                Item::Calldata { offset, .. } => put(&mut code, &mut tag_of, &push_usize(offset), tag),
                Item::CopyConst { first, words, data } => {
                    let bytes = [
                        &push_usize(32 * words)[..],
                        &push_fixed(data_at + data, w),
                        &push_usize(returned + 32 * first),
                        &[CODECOPY],
                    ];
                    put(&mut code, &mut tag_of, &bytes.concat(), tag);
                }
                // A list of leanPCS claims, the frame's index on the stack: their encodings concatenated from
                // `pack + 30` on, the last claim packed first (a claim's packing writes the 30 bytes before its start,
                // which are the previous claim's tail, packed after it). A claim packed at `at` (its bytes from
                // `at + 30`): the header `VERSION || n` (the low two bytes of the word at `at`), the 40-byte root,
                // `at + 32 .. at + 72`, the elements from `at + 72` on, stored last first, each 8 bytes before its
                // place (its top 8 zero bytes land on the previous element's tail); the out-of-domain answer's word
                // with the root's last 8 bytes (the tail word's top 8) as its top 8, at `at + 64`; the root's first 32
                // bytes at `at + 32`; then the header. Then `K320` of the list: the suffix byte after it, two hashes,
                // and the payload's two words compared.
                Item::DeclaredLeanClaims(ref claims) => {
                    assert!(!claims.is_empty(), "a list of claims");
                    let mut bytes = Vec::new();
                    let mut starts = Vec::with_capacity(claims.len());
                    let mut len = 0;
                    for words in claims {
                        starts.push(pack + len);
                        len += words.claim_len();
                    }
                    for (words, &at) in claims.iter().zip(&starts).rev() {
                        let header = [crate::wire::VERSION, words.point.len() as u8];
                        bytes.extend(pack_claim(words, at, returned, program.outputs, &header));
                    }
                    let (start, end) = (pack + 30, pack + 30 + len);
                    for suffix in [0usize, 1] {
                        bytes.extend(push_usize(suffix));
                        bytes.extend(push_usize(end));
                        bytes.push(MSTORE8);
                        bytes.extend(push_usize(len + 1));
                        bytes.extend(push_usize(start));
                        bytes.push(KECCAK256);
                    }
                    // [index, h0, h1]: the payload's second word's top 8 bytes against h1's, then its first against h0.
                    let at = crate::wire::PAYLOAD_AT;
                    bytes.push(DUP3);
                    bytes.extend(push_usize(at + 32));
                    bytes.extend([FRAMEDATALOAD, XOR]);
                    bytes.extend(push_usize(192));
                    bytes.extend([SHR, SWAP2]);
                    bytes.extend(push_usize(at));
                    bytes.extend([FRAMEDATALOAD, XOR, OR]);
                    put(&mut code, &mut tag_of, &bytes, tag);
                    check_at(&mut code, &mut tag_of, tag);
                }
                // The statement: its tag's word at `sb` (the tag in its low 17 bytes, the hashes from `sb + 32`), the
                // given hashes copied from calldata, each claim packed at `pack` after its tag (the header word
                // `tag || VERSION || n` in the low 15 bytes of the word at `pack`, the claim from `pack + 30`), hashed
                // twice and its hash written in its place (the second digest's word after the first: its 24 tail
                // bytes overwritten by the next hash, or past the hashes), then the statement's two hashes, left at `sb`
                // (40 bytes).
                Item::Statement(ref spec) => {
                    let sb = pack + spec.statement_at();
                    let k = spec.len();
                    let mut bytes = Vec::new();
                    let statement_tag = crate::wire::STATEMENT_TAG;
                    bytes.extend(push(statement_tag));
                    bytes.extend(push_usize(sb));
                    bytes.push(MSTORE);
                    let given = spec.given.map_or(0, |(_, k)| k);
                    if let Some((offset, count)) = spec.given {
                        bytes.extend(push_usize(40 * count));
                        bytes.extend(push_usize(offset));
                        bytes.extend(push_usize(sb + 32));
                        bytes.push(CALLDATACOPY);
                    }
                    let claim_tag = crate::wire::CLAIM_TAG;
                    for (j, words) in spec.claims.iter().enumerate() {
                        let header = [claim_tag, &[crate::wire::VERSION, words.point.len() as u8]].concat();
                        bytes.extend(pack_claim(words, pack, returned, program.outputs, &header));
                        let len = words.claim_len();
                        let start = pack + 30 - claim_tag.len();
                        bytes.extend(two_hashes(start, pack + 30 + len, claim_tag.len() + len));
                        let at = sb + 32 + 40 * (given + j);
                        bytes.extend(push_usize(at + 32));
                        bytes.push(MSTORE);
                        bytes.extend(push_usize(at));
                        bytes.push(MSTORE);
                    }
                    bytes.extend(two_hashes(sb + 32 - statement_tag.len(), sb + 32 + 40 * k, statement_tag.len() + 40 * k));
                    bytes.extend(push_usize(sb + 32));
                    bytes.push(MSTORE);
                    bytes.extend(push_usize(sb));
                    bytes.push(MSTORE);
                    put(&mut code, &mut tag_of, &bytes, tag);
                }
                Item::FailIf => check_at(&mut code, &mut tag_of, tag),
                Item::OtherIf => put(
                    &mut code,
                    &mut tag_of,
                    &[&push_fixed(other, w)[..], &[JUMPI]].concat(),
                    tag,
                ),
            }
        }
        let tail = match program.ending {
            Ending::Return => [&push_usize(32 * program.outputs)[..], &push_usize(returned), &[RETURN]].concat(),
            // The word 1, which an account without code does not return.
            Ending::Attest => [&push_usize(1)[..], &[PUSH0, MSTORE], &push_usize(32), &[PUSH0, RETURN]].concat(),
            Ending::Statement => {
                let at = statement_at.expect("a statement computed");
                [&push_usize(crate::wire::H40_BYTES)[..], &push_usize(at), &[RETURN]].concat()
            }
        };
        put(&mut code, &mut tag_of, &tail, tags.ending);
        (code, tag_of)
    };
    let body = lay(0, 0, 0).0.len();
    let tail_len = options.other.map_or(0, |other| other(0).0.len());
    let fail = body + tail_len;
    let other = if options.other.is_some() { body } else { fail };
    let (mut code, mut tag_of) = lay(other, fail, fail + REVERT_CODE.len());
    let mut other_patch = None;
    if let Some(make) = options.other {
        let (tail, patch) = make(fail);
        other_patch = patch.map(|at| code.len() + at);
        code.extend(tail);
    }
    code.extend(REVERT_CODE);
    code.extend_from_slice(&program.data_of(&program.items));
    tag_of.resize(code.len(), tags.tail);
    Assembled {
        code,
        tags: tag_of,
        memory_words: (pack + buffer).div_ceil(32),
        other_patch,
        slots: layout.slots,
    }
}

/// The code that packs a leanPCS claim at `at` (its bytes from `at + 30`) from its fields' output words (the outputs
/// from `returned`): `header` (big-endian, at most 30 bytes: `VERSION || n`, or a tag before them) the low bytes of the
/// word at `at`, the 40-byte root `at + 32 .. at + 72`, the elements from `at + 72` on, stored last first, each 8
/// bytes before its place (its top 8 zero bytes land on the previous element's tail); the out-of-domain answer's word
/// with the root's last 8 bytes (the tail word's top 8) as its top 8, at `at + 64`; the root's first 32 bytes at
/// `at + 32`; then the header. Writes nothing before `at` nor past the claim.
fn pack_claim(words: &crate::LeanClaimWords, at: usize, returned: usize, outputs: usize, header: &[u8]) -> Vec<u8> {
    let n = words.point.len();
    // What the packing takes of the fields' words, checked as the code is laid out: each an output word; `n` in the
    // header's one byte (1 to 32); the root's head a word of its own, its tail another (whose top 8 bytes are ORed
    // into the answer's word: the answer is that same word, a slot `root[32..40] || ood`, or an element's, its top 8
    // bytes zero). The words' top bytes themselves are the code generator's to keep so (elements read as 24 bytes or
    // computed below `2^192`).
    assert!(words.words().iter().all(|&w| w < outputs), "a claim's fields are output words");
    assert!(
        (1..=crate::wire::MAX_PCS_VARIABLES).contains(&n),
        "a claim of 1 to {} variables, not {n}",
        crate::wire::MAX_PCS_VARIABLES
    );
    assert!(
        words.root[0] != words.root[1] && words.root[0] != words.ood,
        "a claim's root head is a word of its own, not its tail's nor the answer's"
    );
    assert!(header.len() <= 30 && header.ends_with(&[crate::wire::VERSION, n as u8]));
    let mut bytes = Vec::new();
    let elements: Vec<usize> = [words.ood]
        .into_iter()
        .chain(words.point.iter().copied())
        .chain([words.value])
        .collect();
    for (k, &w) in elements.iter().enumerate().skip(1).rev() {
        bytes.extend(push_usize(returned + 32 * w));
        bytes.push(MLOAD);
        bytes.extend(push_usize(at + 72 + 24 * k - 8));
        bytes.push(MSTORE);
    }
    bytes.extend(push_usize(returned + 32 * words.root[1]));
    bytes.push(MLOAD);
    bytes.extend(push_usize(192));
    bytes.push(SHR);
    bytes.extend(push_usize(192));
    bytes.push(SHL);
    bytes.extend(push_usize(returned + 32 * words.ood));
    bytes.extend([MLOAD, OR]);
    bytes.extend(push_usize(at + 64));
    bytes.push(MSTORE);
    bytes.extend(push_usize(returned + 32 * words.root[0]));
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
