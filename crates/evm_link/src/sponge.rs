// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Keccak sponge on EIP-8563's `KECCAKF1600`: straight-line code that hashes a message (SHAKE256 with the padding
//! byte `0x1F`, Keccak-256 with `0x01`) into a 200-byte state in memory, its digest the state's first bytes.
//!
//! [`Sponge`] lays the code out as the message comes, its position in the block known as the code is written: bytes of
//! memory ([`Sponge::absorb_memory`]), of calldata ([`Sponge::absorb_calldata`]), constants ([`Sponge::absorb_const`])
//! or a word on the stack ([`Sponge::absorb_stack`], [`Sponge::absorb_top`], [`Sponge::absorb_low`]), a block permuted
//! as soon as it is full; [`Sponge::finish`] pads (`pad10*1` at the rate of 136 bytes: the padding byte right after the
//! message, `0x80` in the block's last byte, one byte `first | 0x80` when the message ends one byte short of a block)
//! and permutes. [`absorb`] is the sponge on a message in memory.
//!
//! What makes it cheap:
//! - **The first block is written, not XORed.** A fresh state is zero, so the first block's bytes are copied into it
//!   (`MCOPY`, `CALLDATACOPY`: 3 gas a word) or stored, whatever memory held; what the message did not write is zeroed
//!   with the padding just before the first permutation, by the cheapest of constant words (8 or 9 gas a word) and a
//!   `CALLDATACOPY` from past the calldata (`11 + 3` a word). A state whose first bytes are already the message's (a
//!   chain whose next message starts with its last state, [`Sponge::fresh_keeping`]) costs nothing to start.
//! - **After it, the message is XORed a word at a time** (21 gas a word: load, `MLOAD`, `XOR`, `MSTORE`); a block's
//!   last partial word is masked by one `AND`, read as the word ending at the block's end, so that its window is
//!   `104 .. 136`.
//! - **The padding is a constant folded into the last word**: XORed into the message's last partial word while it is
//!   still on the stack (6 gas), else one constant word XORed (18).
//!
//! **No message byte is ever written to the capacity** (bytes `136 .. 200`; EIP-8563's warning on an unmasked
//! `MSTORE` of a rate's final partial word): a word of message data XORed or stored into the state has its bytes past
//! the rate zero (masked, or past the data of a top-aligned word), and every write's window is inside the state
//! (`at .. at + 200`). Only zeros are stored there, in the first block, where the capacity is zero.

use crate::op::{
    AND, CALLDATACOPY, CALLDATALOAD, CALLDATASIZE, DUP1, KECCAKF1600, MCOPY, MLOAD, MSTORE, MSTORE8, PUSH0, SHL, XOR,
    push, push_usize,
};

/// The sponge's rate, in bytes: SHAKE256's and Keccak-256's.
pub const RATE: usize = 136;
/// The bytes of a Keccak-f\[1600\] state.
pub const STATE_BYTES: usize = 200;
/// SHAKE256's padding byte (FIPS 202: the suffix `1111`, then `pad10*1`'s first bit).
pub const SHAKE_PAD: u8 = 0x1f;
/// Keccak-256's padding byte (`KECCAK256`'s).
pub const KECCAK_PAD: u8 = 0x01;
/// `pad10*1`'s last bit, in the block's last byte.
const PAD_LAST: u8 = 0x80;
/// Where the last word inside the rate starts: `104 .. 136`.
const TAIL: usize = RATE - 32;
/// The last word inside the state starts here: `168 .. 200`.
const LAST_WORD: usize = STATE_BYTES - 32;

/// The bytes of a message of `len` bytes padded: whole blocks, at least one byte of padding.
pub fn padded_len(len: usize) -> usize {
    (len / RATE + 1) * RATE
}

/// The bytes of memory [`absorb`] may read from the message's start: the message, and up to 31 bytes past it (a last
/// partial word read whole, its bytes past the message masked). It writes none of them.
pub fn message_extent(len: usize) -> usize {
    len + 31
}

/// Code: the sponge (padding byte `first`) on the `len` bytes of memory at `message`, its state after the last block
/// left at `state` (200 bytes; the digest is its first bytes, the rate its first 136). It reads the message (and up to
/// 31 bytes around it, [`message_extent`]) and writes the state's 200 bytes alone; the two must not overlap. The stack
/// is left as it was.
pub fn absorb(message: usize, len: usize, state: usize, first: u8) -> Vec<u8> {
    let mut sponge = Sponge::fresh(state, first);
    sponge.absorb_memory(message, len);
    sponge.finish()
}

/// A word of 32 bytes whose bytes `from .. to` are `0xff`, the others zero.
fn mask(from: usize, to: usize) -> [u8; 32] {
    let mut word = [0; 32];
    word[from..to].fill(0xff);
    word
}

/// Where a word of data is read from.
#[derive(Clone, Copy, Debug)]
enum Source {
    Memory,
    Calldata,
}

impl Source {
    fn load(self) -> u8 {
        match self {
            Self::Memory => MLOAD,
            Self::Calldata => CALLDATALOAD,
        }
    }

    fn copy(self) -> u8 {
        match self {
            Self::Memory => MCOPY,
            Self::Calldata => CALLDATACOPY,
        }
    }
}

/// A Keccak sponge (padding byte `pad`) whose state is the 200 bytes of memory at [`Sponge::at`], laid out as code.
///
/// Its code is its own until [`Sponge::finish`] returns it: other code between its steps goes through
/// [`Sponge::code`], so that a value it keeps on the stack across a step (the last word, for the padding to fold into)
/// is never under the caller's.
#[derive(Debug)]
pub struct Sponge {
    at: usize,
    pad: u8,
    /// Message bytes in the current block, `< RATE`.
    pos: usize,
    /// In the first block (the state still zero past `pos`): memory holds the state's bytes before `pos`, and zeros on
    /// `pos .. zeroed`; past them anything. `None` after the first permutation: memory holds the whole state.
    fresh: Option<usize>,
    /// A word on top of the stack, not yet in the state: the window `at + o .. at + o + 32` of the state, its bytes
    /// outside the data it carries zero; stored there in the first block, XORed in after.
    pending: Option<usize>,
    code: Vec<u8>,
}

impl Sponge {
    /// A fresh sponge at `at`, whatever the 200 bytes there hold: no code yet.
    pub fn fresh(at: usize, pad: u8) -> Self {
        Self::fresh_keeping(at, 0, pad)
    }

    /// A fresh sponge at `at` whose message starts with the `kept < RATE` bytes already at `at` (a previous state's
    /// first bytes, say), whatever the buffer holds past them: no code yet.
    pub fn fresh_keeping(at: usize, kept: usize, pad: u8) -> Self {
        assert!(kept < RATE, "at most a block less one byte kept");
        Self {
            at,
            pad,
            pos: kept,
            fresh: Some(kept),
            pending: None,
            code: Vec::new(),
        }
    }

    /// Where the state is: `at .. at + 200`. After [`Self::finish`], the digest is its first bytes.
    pub fn at(&self) -> usize {
        self.at
    }

    /// Message bytes in the current block.
    pub fn position(&self) -> usize {
        self.pos
    }

    /// Append other code (which may use the stack, and must leave it as it found it, or push the word a following
    /// [`Self::absorb_stack`] takes); it runs after every step before it.
    pub fn code(&mut self, bytes: &[u8]) {
        self.flush();
        self.code.extend_from_slice(bytes);
    }

    fn push(&mut self, value: usize) {
        self.code.extend(push_usize(value));
    }

    /// The pending word into the state.
    fn flush(&mut self) {
        if let Some(o) = self.pending.take() {
            let at = self.at + o;
            if let Some(zeroed) = &mut self.fresh {
                self.code.extend(push_usize(at));
                self.code.push(MSTORE);
                // Its bytes past the data are zero (`o + 32 <= 167`).
                *zeroed = (*zeroed).max(o + 32);
            } else {
                self.code.extend(push_usize(at));
                self.code.push(MLOAD);
                self.code.push(XOR);
                self.code.extend(push_usize(at));
                self.code.push(MSTORE);
            }
        }
    }

    /// The word on top of the stack goes to the state's window `o .. o + 32`, carrying the message's bytes
    /// `data_from .. data_to` of it (its others zero). The pending word before it is flushed first.
    fn put(&mut self, o: usize, data_from: usize, data_to: usize) {
        assert!(o + 32 <= STATE_BYTES, "a window inside the state");
        assert!(
            o <= data_from && data_from < data_to && data_to <= o + 32 && data_to <= RATE,
            "data inside the rate"
        );
        if self.fresh.is_some() {
            // Stored: it zeroes its window past the data, so it must not start before the data (no state byte
            // written before it is overwritten).
            assert_eq!(o, data_from, "a stored word starts at its data");
        }
        self.pending = Some(o);
    }

    /// The input reached `pos + len`: permute at the block's end.
    fn advance(&mut self, len: usize) {
        self.pos += len;
        assert!(self.pos <= RATE);
        if self.pos == RATE {
            self.permute();
        }
    }

    /// Permute the full block: in the first, zero the capacity first (memory does not hold it).
    fn permute(&mut self) {
        self.flush();
        if let Some(zeroed) = self.fresh.take() {
            let mut start = zeroed.max(RATE);
            while start < STATE_BYTES {
                let o = start.min(LAST_WORD);
                self.code.push(PUSH0);
                self.push(self.at + o);
                self.code.push(MSTORE);
                start = o + 32;
            }
        }
        self.push(self.at);
        self.code.push(KECCAKF1600);
        self.pos = 0;
    }

    /// Absorb `len` bytes of memory from `src`, outside the state. After the first block it reads whole words: up to 31
    /// bytes before or past the bytes absorbed, masked.
    pub fn absorb_memory(&mut self, src: usize, len: usize) {
        assert!(
            len == 0 || src + len <= self.at || self.at + STATE_BYTES <= src,
            "the message is outside the state"
        );
        self.absorb_bytes(src, len, Source::Memory);
    }

    /// Absorb `len` bytes of calldata from `offset`.
    pub fn absorb_calldata(&mut self, offset: usize, len: usize) {
        self.absorb_bytes(offset, len, Source::Calldata);
    }

    fn absorb_bytes(&mut self, mut src: usize, mut len: usize, source: Source) {
        while len > 0 {
            let chunk = len.min(RATE - self.pos);
            if self.fresh.is_some() {
                // Copied, exactly its bytes.
                self.flush();
                self.push(chunk);
                self.push(src);
                self.push(self.at + self.pos);
                self.code.push(source.copy());
            } else {
                for i in (0..chunk).step_by(32) {
                    let w = (chunk - i).min(32);
                    let (from, to) = (self.pos + i, self.pos + i + w);
                    if w == 32 {
                        self.flush();
                        self.push(src + i);
                        self.code.push(source.load());
                        self.put(from, from, to);
                    } else if to == RATE && src + i + w >= 32 {
                        // The block's last partial word, read as the word ending at the block's end: window
                        // `104 .. 136`, its first bytes masked off.
                        self.flush();
                        self.push(src + i + w - 32);
                        self.code.push(source.load());
                        self.code.extend(push(&mask(32 - w, 32)));
                        self.code.push(AND);
                        self.put(TAIL, from, to);
                    } else {
                        // A partial word, top-aligned: window `from .. from + 32` (the padding may fold into it).
                        self.flush();
                        self.push(src + i);
                        self.code.push(source.load());
                        self.code.extend(push(&mask(0, w)));
                        self.code.push(AND);
                        self.put(from, from, to);
                    }
                }
            }
            if let Some(zeroed) = &mut self.fresh {
                // A copy writes its bytes alone: memory past them is what it was.
                if *zeroed < self.pos + chunk {
                    *zeroed = self.pos + chunk;
                }
            }
            self.advance(chunk);
            (src, len) = (src + chunk, len - chunk);
        }
    }

    /// Absorb constant bytes: words pushed and stored (the first block) or XORed (after it; words of zeros skipped).
    pub fn absorb_const(&mut self, bytes: &[u8]) {
        let mut rest = bytes;
        while !rest.is_empty() {
            let chunk = rest.len().min(RATE - self.pos);
            for i in (0..chunk).step_by(32) {
                let w = (chunk - i).min(32);
                let mut word = [0u8; 32];
                word[..w].copy_from_slice(&rest[i..i + w]);
                if self.fresh.is_none() && word == [0; 32] {
                    continue;
                }
                self.flush();
                self.code.extend(push(&word));
                let from = self.pos + i;
                self.put(from, from, from + w);
            }
            self.advance(chunk);
            rest = &rest[chunk..];
        }
    }

    /// Absorb the low `len` bytes (`1 ..= 32`) of the word on top of the stack, popped; its other bytes are ignored.
    pub fn absorb_stack(&mut self, len: usize) {
        assert!((1..=32).contains(&len), "1 to 32 bytes of a word");
        self.flush();
        if len < 32 {
            self.push(8 * (32 - len));
            self.code.push(SHL);
        }
        self.absorb_top(len);
    }

    /// Absorb the low `len` bytes (`1 ..= 32`) of the word on top of the stack, popped, whose other bytes are zero
    /// (a field element below `2^192`, say): after the first block, XORed as it is, its window the word ending at its
    /// last byte, when that word is inside the state's block (`len` bytes from the block's `pos`, `pos + len >= 32`).
    pub fn absorb_low(&mut self, len: usize) {
        assert!((1..=32).contains(&len), "1 to 32 bytes of a word");
        self.flush();
        let end = self.pos + len;
        if self.fresh.is_none() && (32..=RATE).contains(&end) {
            self.put(end - 32, self.pos, end);
            self.advance(len);
        } else {
            if len < 32 {
                self.push(8 * (32 - len));
                self.code.push(SHL);
            }
            self.absorb_top(len);
        }
    }

    /// Absorb the first `len` bytes (`1 ..= 32`) of the word on top of the stack, popped, whose other bytes are zero.
    pub fn absorb_top(&mut self, len: usize) {
        assert!((1..=32).contains(&len), "1 to 32 bytes of a word");
        self.flush();
        let head = len.min(RATE - self.pos);
        let from = self.pos;
        if head == len {
            self.put(from, from, from + len);
            self.advance(len);
        } else {
            // The block's last `head` bytes (the rest masked off: they would reach the capacity), then the rest at the
            // next block's start.
            self.code.push(DUP1);
            self.code.extend(push(&mask(0, head)));
            self.code.push(AND);
            self.put(from, from, RATE);
            self.advance(head);
            self.push(8 * head);
            self.code.push(SHL);
            self.put(0, 0, len - head);
            self.advance(len - head);
        }
    }

    /// Pad and permute: the sponge's state after its last block at [`Self::at`] (the digest its first bytes); the
    /// code.
    pub fn finish(mut self) -> Vec<u8> {
        let p = self.pos;
        // The padding's bytes, by position in the state.
        let mut padding = [0u8; STATE_BYTES];
        padding[p] ^= self.pad;
        padding[RATE - 1] ^= PAD_LAST;
        // Folded into the pending word: its window's padding bytes, XORed while it is on the stack.
        if let Some(o) = self.pending {
            let mut word = [0u8; 32];
            word.copy_from_slice(&padding[o..o + 32]);
            if word != [0; 32] {
                self.code.extend(push(&word));
                self.code.push(XOR);
                padding[o..o + 32].fill(0);
            }
            self.flush();
        }
        if let Some(zeroed) = self.fresh {
            self.pad_fresh(p, zeroed.max(p), &padding);
        } else {
            // XOR the padding's words: one if both bytes are in a word from `p`.
            let left: Vec<usize> = (0..RATE).filter(|&i| padding[i] != 0).collect();
            let mut i = 0;
            while i < left.len() {
                let o = left[i].min(TAIL);
                let mut word = [0u8; 32];
                word.copy_from_slice(&padding[o..o + 32]);
                self.code.extend(push(&word));
                self.put(o, left[i], left[i] + 1);
                self.flush();
                while i < left.len() && left[i] < o + 32 {
                    i += 1;
                }
            }
        }
        self.pending = None;
        self.permute();
        self.code
    }

    /// The first block's padding: memory holds the state before `p` and zeros on `p .. zeroed`; the state from `p` is
    /// `padding` (the bytes already in memory cleared from it). Written the cheapest way: a `CALLDATACOPY` of zeros from
    /// past the calldata on `y .. 200` (`11 + 3` gas a word) unless `y = 200`, then words of the padding from `zeroed`
    /// on until they reach `y` (8 gas a zero word, 9 another; the last one at most at `168`), then each padding byte
    /// left (before `zeroed`, or past the words) by `MSTORE8` (9).
    fn pad_fresh(&mut self, p: usize, zeroed: usize, padding: &[u8; STATE_BYTES]) {
        // The words' windows from `zeroed` to `y`, and the gas of the plan.
        let plan = |y: usize| {
            let mut windows = vec![];
            let mut gas = if y < STATE_BYTES {
                11 + 3 * (STATE_BYTES - y).div_ceil(32)
            } else {
                0
            };
            let mut start = zeroed;
            while start < y {
                let o = start.min(LAST_WORD);
                gas += if padding[o..o + 32] == [0; 32] { 8 } else { 9 };
                windows.push(o);
                start = o + 32;
            }
            let covered = windows.last().map_or(zeroed, |&o| o + 32);
            let bytes: Vec<usize> = (p..STATE_BYTES)
                .filter(|&i| padding[i] != 0 && (i < zeroed || i >= covered))
                .collect();
            gas += 9 * bytes.len();
            (gas, windows, bytes)
        };
        let ys = (zeroed..STATE_BYTES).step_by(32).chain([STATE_BYTES]);
        let (y, (_, windows, bytes)) = ys.map(|y| (y, plan(y))).min_by_key(|(_, plan)| plan.0).expect("a plan");
        if y < STATE_BYTES {
            self.push(STATE_BYTES - y);
            self.code.push(CALLDATASIZE);
            self.push(self.at + y);
            self.code.push(CALLDATACOPY);
        }
        for o in windows {
            self.code.extend(push(&padding[o..o + 32]));
            self.push(self.at + o);
            self.code.push(MSTORE);
        }
        for i in bytes {
            self.push(usize::from(padding[i]));
            self.push(self.at + i);
            self.code.push(MSTORE8);
        }
        // The capacity is written: permute writes nothing more.
        self.fresh = Some(STATE_BYTES);
    }
}

#[cfg(all(test, feature = "machine"))]
mod tests {
    use super::*;
    use crate::machine::call;
    use crate::op::{CALLDATACOPY, CALLDATASIZE, RETURN};

    /// Code that copies its calldata to `message` and returns the first `out` bytes of the sponge's state.
    fn program(message: usize, len: usize, state: usize, first: u8, out: usize) -> Vec<u8> {
        [
            &[CALLDATASIZE, PUSH0][..],
            &push_usize(message),
            &[CALLDATACOPY],
            &absorb(message, len, state, first),
            &push_usize(out),
            &push_usize(state),
            &[RETURN],
        ]
        .concat()
    }

    /// The sponge's code computes SHAKE256 and Keccak-256 (`KECCAK256`'s), at every length around the block
    /// boundaries (the one-byte padding at 135 and 271 bytes), the message and the state at unaligned offsets, on
    /// either side of each other.
    #[test]
    fn the_sponge_is_shake256_and_keccak256() {
        for len in [
            0, 1, 31, 32, 40, 104, 134, 135, 136, 137, 176, 200, 270, 271, 272, 273, 300, 407, 408,
        ] {
            let data: Vec<u8> = (0..len).map(|i| (7 * i + 3) as u8).collect();
            for (message, state) in [(0, 700), (5, 1001), (600, 13), (1000, 0)] {
                let shake = call(&program(message, len, state, SHAKE_PAD, 136), &[], &data);
                let mut expected = [0u8; 136];
                primitives::hash::shake256(&[&data], &mut expected);
                assert_eq!(shake.output.as_deref(), Some(&expected[..]), "SHAKE256, {len} bytes");
                let keccak = call(&program(message, len, state, KECCAK_PAD, 32), &[], &data);
                let expected = primitives::hash::hash(&data);
                assert_eq!(keccak.output.as_deref(), Some(&expected[..]), "Keccak-256, {len} bytes");
            }
        }
    }

    /// The padded message's extent.
    #[test]
    fn padding_lengths() {
        assert_eq!(padded_len(0), 136);
        assert_eq!(padded_len(135), 136);
        assert_eq!(padded_len(136), 272);
        assert_eq!(message_extent(200), 231);
    }

    /// Where the tests' state is, the memory the tests fill with a pattern no code may change but the state's, and
    /// where the message is copied to in memory.
    const AT: usize = 96;
    const MEMORY: usize = 1600;
    const SRC: usize = 480;

    /// A piece of the message, of its length: how it is absorbed.
    #[derive(Clone, Copy, Debug)]
    enum Part {
        Memory(usize),
        Calldata(usize),
        Const(usize),
        /// The word ending at the piece's end, its bytes before it left there ([`Sponge::absorb_stack`]).
        Stack(usize),
        /// The piece top-aligned, zeros after ([`Sponge::absorb_top`]).
        Top(usize),
        /// The piece low-aligned, zeros before ([`Sponge::absorb_low`]).
        Low(usize),
    }

    impl Part {
        fn len(self) -> usize {
            match self {
                Self::Memory(n) | Self::Calldata(n) | Self::Const(n) | Self::Stack(n) | Self::Top(n) | Self::Low(n) => {
                    n
                }
            }
        }
    }

    /// FIPS 202 by hand: the 200-byte state after the sponge (padding byte `first`) on `message`.
    fn reference(message: &[u8], first: u8) -> [u8; STATE_BYTES] {
        let mut padded = message.to_vec();
        padded.push(first);
        padded.resize(padded.len().div_ceil(RATE) * RATE, 0);
        *padded.last_mut().expect("a block") ^= PAD_LAST;
        let mut lanes = [0u64; 25];
        for block in padded.chunks(RATE) {
            for (lane, chunk) in lanes.iter_mut().zip(block.chunks(8)) {
                *lane ^= u64::from_le_bytes(chunk.try_into().expect("8 bytes"));
            }
            primitives::hash::keccak_f(&mut lanes);
        }
        let mut state = [0; STATE_BYTES];
        for (bytes, lane) in state.chunks_mut(8).zip(lanes) {
            bytes.copy_from_slice(&lane.to_le_bytes());
        }
        state
    }

    /// The memory's pattern before the sponge runs.
    fn pattern(i: usize) -> u8 {
        (i * 37 + 11) as u8 | 0x80
    }

    /// Run the sponge on the calldata `data` (its first `kept` bytes copied to the state first, the state's others the
    /// pattern), absorbing the rest in `parts`; memory `0 .. MEMORY` after.
    fn run(data: &[u8], kept: usize, parts: &[Part], first: u8) -> Vec<u8> {
        let mut code = Vec::new();
        for at in (0..MEMORY).step_by(32) {
            let word: Vec<u8> = (at..at + 32).map(pattern).collect();
            code.extend([&push(&word)[..], &push_usize(at), &[MSTORE]].concat());
        }
        code.extend(
            [
                &push_usize(data.len() - kept)[..],
                &push_usize(kept),
                &push_usize(SRC + kept),
                &[CALLDATACOPY],
            ]
            .concat(),
        );
        code.extend([&push_usize(kept)[..], &[PUSH0], &push_usize(AT), &[CALLDATACOPY]].concat());
        let mut sponge = Sponge::fresh_keeping(AT, kept, first);
        let mut at = kept;
        for &part in parts {
            let n = part.len();
            match part {
                Part::Memory(n) => sponge.absorb_memory(SRC + at, n),
                Part::Calldata(n) => sponge.absorb_calldata(at, n),
                Part::Const(n) => sponge.absorb_const(&data[at..at + n]),
                Part::Stack(n) => {
                    sponge.code(&[&push_usize(SRC + at + n - 32)[..], &[MLOAD]].concat());
                    sponge.absorb_stack(n);
                }
                Part::Top(n) => {
                    sponge.code(&[&push_usize(SRC + at)[..], &[MLOAD], &push(&mask(0, n)), &[AND]].concat());
                    sponge.absorb_top(n);
                }
                Part::Low(n) => {
                    sponge.code(
                        &[
                            &push_usize(SRC + at + n - 32)[..],
                            &[MLOAD],
                            &push(&mask(32 - n, 32)),
                            &[AND],
                        ]
                        .concat(),
                    );
                    sponge.absorb_low(n);
                }
            }
            at += n;
        }
        assert_eq!(at, data.len());
        code.extend(sponge.finish());
        code.extend([&push_usize(MEMORY)[..], &[PUSH0, RETURN]].concat());
        call(&code, &[], data).output.expect("the code runs")
    }

    /// The sponge's state is FIPS 202's, and no other byte of memory changed (the message's included).
    fn check(data: &[u8], kept: usize, parts: &[Part]) {
        for first in [SHAKE_PAD, KECCAK_PAD] {
            let out = run(data, kept, parts, first);
            let mut expected: Vec<u8> = (0..MEMORY).map(pattern).collect();
            expected[SRC + kept..SRC + data.len()].copy_from_slice(&data[kept..]);
            expected[AT..AT + STATE_BYTES].copy_from_slice(&reference(data, first));
            assert_eq!(
                out,
                expected,
                "{} bytes, {kept} kept, {parts:?}, pad {first:#x}",
                data.len()
            );
        }
        let out = run(data, kept, parts, SHAKE_PAD);
        let mut shake = [0; RATE];
        primitives::hash::shake256(&[data], &mut shake);
        assert_eq!(out[AT..AT + RATE], shake);
        let out = run(data, kept, parts, KECCAK_PAD);
        assert_eq!(out[AT..AT + 32], primitives::hash::hash(data));
    }

    fn data(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i * 131 + 7) as u8 | 1).collect()
    }

    /// Every length to past three blocks, whole, from memory, from calldata and as constants, fresh and kept.
    /// Constants with words of zeros (skipped in the first block, whose state is zeroed with the padding; XORed as any
    /// word after it is not needed): in the first block, across its end and in a later block, fresh and kept.
    #[test]
    fn zero_constant_words() {
        for len in [64usize, 136, 200, 300] {
            let mut d = data(len);
            for (i, byte) in d.iter_mut().enumerate() {
                if (32..96).contains(&i) || (128..176).contains(&i) || (224..288).contains(&i) {
                    *byte = 0;
                }
            }
            check(&d, 0, &[Part::Const(len)]);
            check(&d, 0, &[Part::Const(len.min(100)), Part::Memory(len - len.min(100))]);
            if len > 40 {
                check(&d, 40, &[Part::Const(len - 40)]);
            }
        }
    }

    #[test]
    fn whole_messages() {
        for len in 0..=3 * RATE + 2 {
            for kept in [0, 1, 40, 135] {
                if kept > len {
                    continue;
                }
                let rest = len - kept;
                if rest == 0 {
                    check(&data(len), kept, &[]);
                    continue;
                }
                for part in [Part::Memory(rest), Part::Calldata(rest), Part::Const(rest)] {
                    check(&data(len), kept, &[part]);
                }
            }
        }
    }

    /// Words from the stack of every size, at every position of two blocks, and the single-byte padding.
    #[test]
    fn stack_words() {
        for size in 1..=32 {
            for lead in 0..RATE + 8 {
                let make: [fn(usize) -> Part; 3] = [Part::Stack, Part::Top, Part::Low];
                for kind in make {
                    let mut parts = vec![Part::Memory(lead), kind(size), kind(size)];
                    parts.retain(|p| p.len() > 0);
                    check(&data(lead + 2 * size), 0, &parts);
                }
            }
        }
        for len in [RATE - 1, 2 * RATE - 1, RATE, 2 * RATE, RATE + 1] {
            let mut parts: Vec<Part> = vec![Part::Low(24); len / 24];
            if len % 24 > 0 {
                parts.push(Part::Top(len % 24));
            }
            check(&data(len), 0, &parts);
        }
    }

    /// Kept bytes, then pieces of every kind across block boundaries.
    #[test]
    fn kept_and_mixed() {
        for kept in [0, 1, 40, 104, 135] {
            for len in [0, 1, 31, 95, 96, 97, 136, 200, 231, 232, 300, 420] {
                let (a, b, c) = (len / 4, len / 5, len / 6);
                let mut parts = vec![Part::Calldata(a), Part::Memory(b), Part::Const(c)];
                let mut rest = len - a - b - c;
                let mut toggle = 0;
                while rest > 0 {
                    let w = rest.min(24);
                    parts.push([Part::Low(w), Part::Stack(w), Part::Top(w)][toggle % 3]);
                    toggle += 1;
                    rest -= w;
                }
                parts.retain(|p| p.len() > 0);
                check(&data(kept + len), kept, &parts);
            }
        }
    }

    /// The sponge before this one (for the gas benchmark): the message padded in place, then XORed a word at a
    /// time, the fifth word of a block cut by `SHR`/`SHL`, the first block's capacity zeroed by two words.
    fn old_absorb(message: usize, len: usize, state: usize, first: u8) -> Vec<u8> {
        let padded = padded_len(len);
        let mut code = vec![];
        for at in (message + len..message + padded).step_by(32) {
            code.extend([&[PUSH0][..], &push_usize(at), &[MSTORE]].concat());
        }
        if len % RATE == RATE - 1 {
            code.extend(
                [
                    &push_usize(usize::from(first | 0x80))[..],
                    &push_usize(message + len),
                    &[MSTORE8],
                ]
                .concat(),
            );
        } else {
            code.extend(
                [
                    &push_usize(usize::from(first))[..],
                    &push_usize(message + len),
                    &[MSTORE8],
                ]
                .concat(),
            );
            code.extend([&push_usize(0x80)[..], &push_usize(message + padded - 1), &[MSTORE8]].concat());
        }
        for block in 0..padded / RATE {
            let from = message + RATE * block;
            for word in 0..5 {
                code.extend([&push_usize(from + 32 * word)[..], &[MLOAD]].concat());
                if word == 4 {
                    code.extend([&push_usize(192)[..], &[crate::op::SHR], &push_usize(192), &[SHL]].concat());
                }
                if block > 0 {
                    code.extend([&push_usize(state + 32 * word)[..], &[MLOAD, XOR]].concat());
                }
                code.extend([&push_usize(state + 32 * word)[..], &[MSTORE]].concat());
            }
            if block == 0 {
                for at in [160, 168] {
                    code.extend([&[PUSH0][..], &push_usize(state + at), &[MSTORE]].concat());
                }
            }
            code.extend([&push_usize(state)[..], &[KECCAKF1600]].concat());
        }
        code
    }

    /// The gas of `code` run after memory is laid out to 4 KiB (no expansion) and the calldata copied to `message`,
    /// and the state it leaves at `state`.
    fn gas_of(code: &[u8], data: &[u8], message: usize, state: usize) -> (u64, Vec<u8>) {
        let setup = [
            &push_usize(0)[..],
            &push_usize(4095),
            &[MSTORE8, CALLDATASIZE, PUSH0],
            &push_usize(message),
            &[CALLDATACOPY],
        ]
        .concat();
        let end = [&push_usize(STATE_BYTES)[..], &push_usize(state), &[RETURN]].concat();
        let base = call(&[&setup[..], &end].concat(), &[], data).execution;
        let run = call(&[&setup[..], code, &end].concat(), &[], data);
        (run.execution - base, run.output.expect("the code runs"))
    }

    /// Gas a hash, before and after, of the contracts' patterns (`--ignored --nocapture`): a message in memory
    /// ([`absorb`]); a claim's `h40` (the tag's word, then the packed claim, `90 + 24n` bytes); the statement's
    /// (`32 + 40k`); a transcript chain's step (its 40-byte state kept, then calldata) and seed (constants, then
    /// calldata).
    #[test]
    #[ignore]
    fn gas_report() {
        let (message, state) = (1024, 512);
        let tag = crate::wire::tag32(b"leanPCS-claim");
        // The message: its first 32 bytes the claim's tag (a claim's hash absorbs it as a constant).
        let report = |name: &str, len: usize, old: &[u8], new: &[u8]| {
            let mut data = data(len);
            if len >= 32 {
                data[..32].copy_from_slice(&tag);
            }
            let (old_gas, old_state) = gas_of(old, &data, message, state);
            let (new_gas, new_state) = gas_of(new, &data, message, state);
            assert_eq!(old_state[..40], new_state[..40], "{name} {len}");
            println!(
                "{name:<22} {len:>4} B {:>2} blocks: {old_gas:>5} -> {new_gas:>5} gas ({:+})",
                padded_len(len) / RATE,
                new_gas as i64 - old_gas as i64
            );
        };
        println!("pattern                 bytes   blocks   before -> after");
        for len in [40, 104, 129, 136, 152, 176, 200, 224, 256, 272, 424] {
            report(
                "memory (absorb)",
                len,
                &old_absorb(message, len, state, SHAKE_PAD),
                &absorb(message, len, state, SHAKE_PAD),
            );
        }
        for n in 16..=28 {
            let len = 32 + 90 + 24 * n;
            // Before: the tag's word stored before the claim, the whole hashed in place. After: the tag a constant,
            // the claim from memory.
            let old = [
                &push(&tag)[..],
                &push_usize(message),
                &[MSTORE],
                &old_absorb(message, len, state, SHAKE_PAD),
            ]
            .concat();
            let mut sponge = Sponge::fresh(state, SHAKE_PAD);
            sponge.absorb_const(&tag);
            sponge.absorb_memory(message + 32, len - 32);
            report(&format!("claim h40 n = {n}"), len, &old, &sponge.finish());
        }
        for k in [3, 6] {
            let len = 32 + 40 * k;
            let old = [
                &push(&tag)[..],
                &push_usize(message),
                &[MSTORE],
                &old_absorb(message, len, state, SHAKE_PAD),
            ]
            .concat();
            let mut sponge = Sponge::fresh(state, SHAKE_PAD);
            sponge.absorb_const(&tag);
            sponge.absorb_memory(message + 32, len - 32);
            report(&format!("statement k = {k}"), len, &old, &sponge.finish());
        }
        // A chain's step: the state's 40 bytes at `state`, then calldata. Before: the 40 bytes copied to the message,
        // the calldata after them, the message hashed. After: kept, the calldata absorbed.
        for len in [40, 104, 136, 176, 200, 224, 256, 424] {
            let d = data(len);
            let prefix = [&push_usize(40)[..], &[PUSH0], &push_usize(state), &[CALLDATACOPY]].concat();
            let copy = |o: usize| {
                [
                    &push_usize(state + o)[..],
                    &[MLOAD],
                    &push_usize(message + o),
                    &[MSTORE],
                ]
                .concat()
            };
            let old = [
                &prefix[..],
                &copy(0),
                &copy(8),
                &push_usize(len - 40),
                &push_usize(40),
                &push_usize(message + 40),
                &[CALLDATACOPY],
                &old_absorb(message, len, state, SHAKE_PAD),
            ]
            .concat();
            let mut sponge = Sponge::fresh_keeping(state, 40, SHAKE_PAD);
            sponge.absorb_calldata(40, len - 40);
            let new = [&prefix[..], &sponge.finish()].concat();
            let (prefix_gas, _) = gas_of(&prefix, &d, 3000, 3200);
            let (old_gas, _) = gas_of(&old, &d, 3000, 3200);
            let (new_gas, _) = gas_of(&new, &d, 3000, 3200);
            let (old_gas, new_gas) = (old_gas - prefix_gas, new_gas - prefix_gas);
            let check_old = call(
                &[&old[..], &push_usize(40), &push_usize(state), &[RETURN]].concat(),
                &[],
                &d,
            );
            let check_new = call(
                &[&new[..], &push_usize(40), &push_usize(state), &[RETURN]].concat(),
                &[],
                &d,
            );
            assert_eq!(check_old.output, check_new.output);
            println!(
                "chain step            {len:>4} B {:>2} blocks: {old_gas:>5} -> {new_gas:>5} gas ({:+})",
                padded_len(len) / RATE,
                new_gas as i64 - old_gas as i64
            );
        }
        // A chain's seed: a 23-byte name and the 40-byte IV (three words), then 66 bytes of calldata.
        {
            let (l, cd) = (23, 66);
            let len = l + 40 + cd;
            let head = data(len);
            let d = head[l + 40..].to_vec();
            let word = |bytes: &[u8], to: usize| [&push(bytes)[..], &push_usize(to), &[MSTORE]].concat();
            let old = [
                &word(&head[..32], message)[..],
                &word(&head[l..l + 32], message + l),
                &word(&head[l + 8..l + 40], message + l + 8),
                &push_usize(cd),
                &[PUSH0],
                &push_usize(message + l + 40),
                &[CALLDATACOPY],
                &old_absorb(message, len, state, SHAKE_PAD),
            ]
            .concat();
            let mut sponge = Sponge::fresh(state, SHAKE_PAD);
            sponge.absorb_const(&head[..l + 40]);
            sponge.absorb_calldata(0, cd);
            let new = sponge.finish();
            let (old_gas, old_state) = gas_of(&old, &d, 3000, state);
            let (new_gas, new_state) = gas_of(&new, &d, 3000, state);
            assert_eq!(old_state[..40], new_state[..40]);
            let mut expected = [0u8; 40];
            primitives::hash::shake256(&[&head], &mut expected);
            assert_eq!(new_state[..40], expected);
            println!(
                "chain seed            {len:>4} B {:>2} blocks: {old_gas:>5} -> {new_gas:>5} gas ({:+})",
                padded_len(len) / RATE,
                new_gas as i64 - old_gas as i64
            );
        }
    }
}
