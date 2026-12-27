// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! SHAKE256 on EIP-8563's `KECCAKF1600`: straight-line code that hashes a message into a 200-byte state in memory, its
//! digest the state's first bytes.
//!
//! [`Sponge`] lays the code out as the message comes, its position in the block known as the code is written: bytes of
//! memory ([`Sponge::absorb_memory`]), of calldata ([`Sponge::absorb_calldata`]) or constants
//! ([`Sponge::absorb_const`]), a block permuted as soon as it is full; [`Sponge::finish`] pads (`pad10*1` at the rate
//! of 136 bytes: [`SHAKE_PAD`] right after the message, `0x80` in the block's last byte, one byte `0x9F` when the
//! message ends one byte short of a block) and permutes.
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
//!   still on the stack (6 gas), else one constant word XORed (18). A constant tail of the message (a statement's
//!   count byte, [`Sponge::finish_with_const`]) is part of that constant.
//!
//! **No message byte is ever written to the capacity** (bytes `136 .. 200`; EIP-8563's warning on an unmasked
//! `MSTORE` of a rate's final partial word): a word of message data XORed or stored into the state has its bytes past
//! the rate zero (masked, or past the data of a top-aligned word), and every write's window is inside the state
//! (`at .. at + 200`). Only zeros are stored there, in the first block, where the capacity is zero.

use crate::op::{
    ADD, AND, CALLDATACOPY, CALLDATALOAD, CALLDATASIZE, DUP2, GT, JUMPDEST, JUMPI, KECCAKF1600, MCOPY, MLOAD, MSTORE,
    MSTORE8, PC, POP, PUSH0, SHL, SHR, SWAP1, XOR, push, push_usize,
};

/// The sponge's rate, in bytes: SHAKE256's.
pub use primitives::hash::RATE;
/// The bytes of a Keccak-f\[1600\] state.
pub const STATE_BYTES: usize = 200;
/// SHAKE256's padding byte (FIPS 202: the suffix `1111`, then `pad10*1`'s first bit).
pub const SHAKE_PAD: u8 = 0x1f;
/// `pad10*1`'s last bit, in the block's last byte.
const PAD_LAST: u8 = 0x80;
/// Where the last word inside the rate starts: `104 .. 136`.
const TAIL: usize = RATE - 32;
/// The last word inside the state starts here: `168 .. 200`.
const LAST_WORD: usize = STATE_BYTES - 32;

/// The bytes of memory [`Sponge::absorb_memory`] may read around a message of `len` bytes from its start: the message,
/// and up to 31 bytes past it (a last partial word read whole, its bytes past the message masked). It writes none of
/// them.
pub fn message_extent(len: usize) -> usize {
    len + 31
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

/// A SHAKE256 sponge whose state is the 200 bytes of memory from its `at`, laid out as code.
///
/// Its code is its own until [`Sponge::finish`] returns it (it keeps a value on the stack across a step: the last word,
/// for the padding to fold into).
#[derive(Debug)]
pub struct Sponge {
    at: usize,
    /// Message bytes in the current block, `< RATE`.
    pos: usize,
    /// In the first block (the state still zero past `pos`): memory holds the state's bytes before `pos`, and zeros on
    /// `pos .. zeroed`; past them anything. `None` after the first permutation: memory holds the whole state.
    fresh: Option<usize>,
    /// A word on top of the stack, not yet in the state: the window `at + o .. at + o + 32` of the state, its bytes
    /// outside the data it carries zero; stored there in the first block, XORed in after.
    pending: Option<usize>,
    /// The padding's first byte: [`SHAKE_PAD`], or a chain's domain byte ([`Sponge::with_domain`]).
    domain: u8,
    /// Built for size ([`Sponge::compact`]).
    compact: bool,
    code: Vec<u8>,
}

impl Sponge {
    /// A fresh sponge at `at`, whatever the 200 bytes there hold: no code yet.
    pub fn fresh(at: usize) -> Self {
        Self::fresh_keeping(at, 0)
    }

    /// A fresh sponge at `at` whose message starts with the `kept < RATE` bytes already at `at` (a previous state's
    /// first bytes, say), whatever the buffer holds past them: no code yet.
    pub fn fresh_keeping(at: usize, kept: usize) -> Self {
        assert!(kept < RATE, "at most a block less one byte kept");
        Self {
            at,
            pos: kept,
            fresh: Some(kept),
            pending: None,
            domain: SHAKE_PAD,
            compact: false,
            code: Vec::new(),
        }
    }

    /// The same sponge with `domain` as its padding's first byte in place of SHAKE256's (the chain's
    /// [`crate::chain::CHAIN_DOMAIN`]): `domain` right after the message, `0x80` in the block's last byte.
    pub fn with_domain(mut self, domain: u8) -> Self {
        assert!((1..0x80).contains(&domain), "a domain byte of 0x01 ..= 0x7F");
        self.domain = domain;
        self
    }

    /// The same sponge, its code built for size rather than gas (a contract past EIP-170 otherwise: `leanvm_statement`'s
    /// compact contracts): a partial word masked by two shifts rather than an `AND` with a pushed mask, a constant word
    /// of few nonzero bytes (the padding) built by shifts rather than pushed whole. The same state; a few gas more.
    pub fn compact(mut self) -> Self {
        self.compact = true;
        self
    }

    fn push(&mut self, value: usize) {
        self.code.extend(push_usize(value));
    }

    /// Push a constant word: whole, or, compact, each nonzero byte shifted to its place and XORed, when shorter.
    fn push_word(&mut self, word: &[u8]) {
        let whole = push(word);
        if self.compact {
            let mut code = Vec::new();
            for (k, (i, &b)) in word.iter().enumerate().filter(|(_, b)| **b != 0).enumerate() {
                code.extend(push_usize(usize::from(b)));
                if i < 31 {
                    code.extend(push_usize(8 * (31 - i)));
                    code.push(SHL);
                }
                if k > 0 {
                    code.push(XOR);
                }
            }
            if !code.is_empty() && code.len() < whole.len() {
                self.code.extend(code);
                return;
            }
        }
        self.code.extend(whole);
    }

    /// Keep the word on top of the stack's bytes `from .. to` (of 32), zero the others: `AND` with a pushed mask, or,
    /// compact, two shifts.
    fn keep(&mut self, from: usize, to: usize) {
        if !self.compact {
            self.code.extend(push(&mask(from, to)));
            self.code.push(AND);
            return;
        }
        if from == 0 {
            // The top bytes: shifted down and back up.
            self.push(8 * (32 - to));
            self.code.push(SHR);
            self.push(8 * (32 - to));
            self.code.push(SHL);
        } else {
            assert_eq!(to, 32, "a top or a bottom run of bytes");
            self.push(8 * from);
            self.code.push(SHL);
            self.push(8 * from);
            self.code.push(SHR);
        }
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
            // Compact: two whole blocks of calldata or more at a block's start, in a loop.
            if self.compact && self.fresh.is_none() && self.pos == 0 && matches!(source, Source::Calldata) {
                let blocks = len / RATE;
                if blocks >= 2 {
                    self.calldata_blocks(src, blocks);
                    (src, len) = (src + RATE * blocks, len - RATE * blocks);
                    continue;
                }
            }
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
                        self.keep(32 - w, 32);
                        self.put(TAIL, from, to);
                    } else {
                        // A partial word, top-aligned: window `from .. from + 32` (the padding may fold into it).
                        self.flush();
                        self.push(src + i);
                        self.code.push(source.load());
                        self.keep(0, w);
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

    /// Compact: `blocks` whole blocks of calldata from `src`, the state's whole (after its first permutation, at a
    /// block's start), XORed and permuted in a loop, the words as [`Sponge::absorb_bytes`] reads them (four, then the
    /// last 8 bytes as the word ending at the block's end). Position-independent: the loop's head is found by `PC`.
    fn calldata_blocks(&mut self, src: usize, blocks: usize) {
        assert!(self.fresh.is_none() && self.pos == 0 && self.pending.is_none());
        // Stack: the block's offset `s`, the loop's head `L`.
        self.push(src);
        self.code.push(PC);
        self.push(4);
        self.code.extend([ADD, JUMPDEST]);
        for i in (0..RATE).step_by(32) {
            let w = (RATE - i).min(32);
            // The word's window and where it is read from, past `s`.
            let (o, read) = if w == 32 { (i, i) } else { (TAIL, RATE - 32) };
            self.code.push(DUP2);
            if read > 0 {
                self.push(read);
                self.code.push(ADD);
            }
            self.code.push(CALLDATALOAD);
            if w < 32 {
                self.keep(32 - w, 32);
            }
            self.push(self.at + o);
            self.code.push(MLOAD);
            self.code.push(XOR);
            self.push(self.at + o);
            self.code.push(MSTORE);
        }
        self.push(self.at);
        self.code.push(KECCAKF1600);
        self.code.push(SWAP1);
        self.push(RATE);
        self.code.extend([ADD, SWAP1, DUP2]);
        self.push(src + RATE * blocks);
        self.code.extend([GT, DUP2, JUMPI, POP, POP]);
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

    /// Pad and permute: the sponge's state after its last block at `at .. at + 200` (the digest its first bytes); the
    /// code.
    pub fn finish(self) -> Vec<u8> {
        self.finish_with_const(&[])
    }

    /// Absorb the constant `tail`, then pad and permute ([`Sponge::finish`]). When the tail and the padding's first
    /// byte fit in the block, the tail is part of the padding's constant (no code of its own: a statement's count).
    pub fn finish_with_const(mut self, tail: &[u8]) -> Vec<u8> {
        if self.pos + tail.len() >= RATE {
            self.absorb_const(tail);
            return self.finish();
        }
        let p = self.pos;
        // The padding's bytes, by position in the state: the tail, the domain byte, `0x80`.
        let mut padding = [0u8; STATE_BYTES];
        padding[p..p + tail.len()].copy_from_slice(tail);
        padding[p + tail.len()] ^= self.domain;
        padding[RATE - 1] ^= PAD_LAST;
        // Folded into the pending word: its window's padding bytes, XORed while it is on the stack.
        if let Some(o) = self.pending {
            let mut word = [0u8; 32];
            word.copy_from_slice(&padding[o..o + 32]);
            if word != [0; 32] {
                self.push_word(&word);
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
                self.push_word(&word);
                self.put(o, left[i], left[i] + 1);
                self.flush();
                // XORed once: a later window (the last, `104 .. 136`) may overlap this one.
                padding[o..o + 32].fill(0);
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
            self.push_word(&padding[o..o + 32]);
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

    /// The sponge on the `len` bytes of memory at `message`, its state left at `state`.
    fn absorb(message: usize, len: usize, state: usize) -> Vec<u8> {
        let mut sponge = Sponge::fresh(state);
        sponge.absorb_memory(message, len);
        sponge.finish()
    }

    /// Code that copies its calldata to `message` and returns the first `out` bytes of the sponge's state.
    fn program(message: usize, len: usize, state: usize, out: usize) -> Vec<u8> {
        [
            &[CALLDATASIZE, PUSH0][..],
            &push_usize(message),
            &[CALLDATACOPY],
            &absorb(message, len, state),
            &push_usize(out),
            &push_usize(state),
            &[RETURN],
        ]
        .concat()
    }

    /// The sponge's code computes SHAKE256, at every length around the block boundaries (the one-byte padding at 135
    /// and 271 bytes), the message and the state at unaligned offsets, on either side of each other.
    #[test]
    fn the_sponge_is_shake256() {
        for len in [
            0, 1, 31, 32, 40, 104, 134, 135, 136, 137, 176, 200, 270, 271, 272, 273, 300, 407, 408,
        ] {
            let data: Vec<u8> = (0..len).map(|i| (7 * i + 3) as u8).collect();
            for (message, state) in [(0, 700), (5, 1001), (600, 13), (1000, 0)] {
                let shake = call(&program(message, len, state, RATE), &[], &data);
                let mut expected = [0u8; RATE];
                primitives::hash::shake256(&[&data], &mut expected);
                assert_eq!(shake.output.as_deref(), Some(&expected[..]), "SHAKE256, {len} bytes");
            }
        }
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
        /// The message's last bytes, by [`Sponge::finish_with_const`].
        Tail(usize),
    }

    impl Part {
        fn len(self) -> usize {
            match self {
                Self::Memory(n) | Self::Calldata(n) | Self::Const(n) | Self::Tail(n) => n,
            }
        }
    }

    /// FIPS 202 by hand: the 200-byte state after SHAKE256's sponge on `message`.
    fn reference(message: &[u8]) -> [u8; STATE_BYTES] {
        let mut padded = message.to_vec();
        padded.push(SHAKE_PAD);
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
    fn run(data: &[u8], kept: usize, parts: &[Part]) -> Vec<u8> {
        run_with(data, kept, parts, SHAKE_PAD)
    }

    /// [`run`] with `domain` as the padding's first byte ([`Sponge::with_domain`]).
    fn run_with(data: &[u8], kept: usize, parts: &[Part], domain: u8) -> Vec<u8> {
        run_full(data, kept, parts, domain, false)
    }

    /// [`run_with`], the sponge [`Sponge::compact`] if `compact`.
    fn run_full(data: &[u8], kept: usize, parts: &[Part], domain: u8, compact: bool) -> Vec<u8> {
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
        let mut sponge = Sponge::fresh_keeping(AT, kept).with_domain(domain);
        if compact {
            sponge = sponge.compact();
        }
        let mut at = kept;
        let mut tail: &[u8] = &[];
        for &part in parts {
            let n = part.len();
            match part {
                Part::Memory(n) => sponge.absorb_memory(SRC + at, n),
                Part::Calldata(n) => sponge.absorb_calldata(at, n),
                Part::Const(n) => sponge.absorb_const(&data[at..at + n]),
                Part::Tail(n) => tail = &data[at..at + n],
            }
            at += n;
        }
        assert_eq!(at, data.len());
        code.extend(sponge.finish_with_const(tail));
        code.extend([&push_usize(MEMORY)[..], &[PUSH0, RETURN]].concat());
        call(&code, &[], data).output.expect("the code runs")
    }

    /// The sponge's state is FIPS 202's (its rate SHAKE256's output), and no other byte of memory changed (the
    /// message's included).
    fn check(data: &[u8], kept: usize, parts: &[Part]) {
        // Review (pareto-p1): the compact sponge too, the same state and memory.
        for compact in [false, true] {
            let out = run_full(data, kept, parts, SHAKE_PAD, compact);
            let mut expected: Vec<u8> = (0..MEMORY).map(pattern).collect();
            expected[SRC + kept..SRC + data.len()].copy_from_slice(&data[kept..]);
            expected[AT..AT + STATE_BYTES].copy_from_slice(&reference(data));
            assert_eq!(out, expected, "{} bytes, {kept} kept, {parts:?}, compact {compact}", data.len());
            let mut shake = [0; RATE];
            primitives::hash::shake256(&[data], &mut shake);
            assert_eq!(out[AT..AT + RATE], shake);
        }
    }

    /// Review (pareto-p1): the compact sponge's calldata loop (two whole blocks or more at a block's start), at every
    /// length to past six blocks, kept or not, after constants or memory ending anywhere in a block.
    #[test]
    fn compact_long_calldata() {
        for len in 0..=6 * RATE + 2 {
            for kept in [0, 1, 40, 135] {
                if kept > len {
                    continue;
                }
                let rest = len - kept;
                check(&data(len), kept, &[Part::Calldata(rest)]);
                for head in [1usize, 31, 32, 100, 136, 137] {
                    if head <= rest {
                        check(&data(len), kept, &[Part::Const(head), Part::Calldata(rest - head)]);
                        check(&data(len), kept, &[Part::Memory(head), Part::Calldata(rest - head)]);
                    }
                }
            }
        }
    }

    fn data(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i * 131 + 7) as u8 | 1).collect()
    }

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

    /// With the chain's domain byte, the sponge's rate is the chain's hash (`chain::chain_rate`) and no other byte of
    /// memory but the state's changed, as the contracts run it: a seed (fresh, constants then calldata) and a step (the
    /// 40-byte state kept, then calldata), at every padding case (the one byte `0x82` at 135 and 271 bytes).
    #[test]
    fn the_chain_sponge_is_the_chain() {
        let domain = crate::chain::CHAIN_DOMAIN;
        for len in [40usize, 41, 95, 96, 134, 135, 136, 137, 175, 176, 271, 272, 400, 407, 408, 409, 543, 544, 680, 1000] {
            let d = data(len);
            let seed = vec![Part::Const(len.min(56)), Part::Calldata(len - len.min(56))];
            for (kept, mut parts) in [(0, seed), (40, vec![Part::Calldata(len - 40)])] {
                parts.retain(|p| p.len() > 0);
                let out = run_with(&d, kept, &parts, domain);
                let mut expected: Vec<u8> = (0..MEMORY).map(pattern).collect();
                expected[SRC + kept..SRC + len].copy_from_slice(&d[kept..]);
                expected[AT..AT + RATE].copy_from_slice(&crate::chain::chain_rate(&[&d]));
                expected[AT + RATE..AT + STATE_BYTES].copy_from_slice(&out[AT + RATE..AT + STATE_BYTES]);
                assert_eq!(out, expected, "{len} bytes, {kept} kept");
                // Review (pareto-p1): the compact sponge leaves the same memory.
                assert_eq!(run_full(&d, kept, &parts, domain, true), out, "{len} bytes, {kept} kept, compact");
            }
        }
    }

    /// Every length to past three blocks, whole, from memory, from calldata and as constants, fresh and kept.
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
                    parts.push([Part::Const(w), Part::Calldata(w), Part::Memory(w)][toggle % 3]);
                    toggle += 1;
                    rest -= w;
                }
                parts.retain(|p| p.len() > 0);
                check(&data(kept + len), kept, &parts);
            }
        }
    }

    /// A constant tail by `finish_with_const`, of 1 to 3 bytes, after memory, calldata or constants ending anywhere in
    /// the first two blocks (the tail in the padding's constant, or absorbed when it does not fit with it), fresh and
    /// kept.
    #[test]
    fn constant_tails() {
        for tail in 1..=3 {
            for len in 0..=2 * RATE + 2 {
                for kept in [0, 40] {
                    if kept > len {
                        continue;
                    }
                    let rest = len - kept;
                    let d = data(len + tail);
                    if rest == 0 {
                        check(&d, kept, &[Part::Tail(tail)]);
                        continue;
                    }
                    for part in [Part::Memory(rest), Part::Calldata(rest), Part::Const(rest)] {
                        check(&d, kept, &[part, Part::Tail(tail)]);
                    }
                }
            }
            // Messages in two parts, so that the later blocks' words start off the multiples of 32 and the padding's
            // windows overlap (a tail before byte 104 whose window reaches the last one, `104 .. 136`).
            for kept in [0, 40] {
                for a in [1, 7, 31, 33, 95, 96, 100, 135, 142] {
                    for b in [1, 5, 31, 64, 70, 96, 97] {
                        let d = data(kept + a + b + tail);
                        for (x, y) in [
                            (Part::Memory(a), Part::Memory(b)),
                            (Part::Calldata(a), Part::Memory(b)),
                            (Part::Memory(a), Part::Calldata(b)),
                        ] {
                            check(&d, kept, &[x, y, Part::Tail(tail)]);
                        }
                    }
                }
            }
        }
    }

    /// The gas of `code` run after memory is laid out to 4 KiB (no expansion) and the calldata copied to `message`,
    /// and the digest it leaves at `state`.
    fn gas_of(code: &[u8], data: &[u8], message: usize, state: usize) -> (u64, Vec<u8>) {
        let setup = [
            &push_usize(0)[..],
            &push_usize(4095),
            &[MSTORE8, CALLDATASIZE, PUSH0],
            &push_usize(message),
            &[CALLDATACOPY],
        ]
        .concat();
        let end = [&push_usize(40)[..], &push_usize(state), &[RETURN]].concat();
        let base = call(&[&setup[..], &end].concat(), &[], data).execution;
        let run = call(&[&setup[..], code, &end].concat(), &[], data);
        (run.execution - base, run.output.expect("the code runs"))
    }

    /// Gas a hash, of the contracts' patterns (`--ignored --nocapture`): a message in memory; a claim's `h40` (the
    /// tag's word, then the packed claim, `90 + 24n` bytes); the statement's (`33 + 40k`, its count a constant tail);
    /// a transcript chain's step (its 40-byte state kept, then calldata) and seed (constants, then calldata). Each
    /// digest checked.
    #[test]
    #[ignore]
    fn gas_report() {
        let (message, state) = (1024, 512);
        let tag = crate::wire::tag32(b"leanPCS-claim");
        let report = |name: &str, len: usize, code: &[u8], d: &[u8], hashed: &[u8]| {
            let (gas, digest) = gas_of(code, d, message, state);
            let mut expected = [0u8; 40];
            primitives::hash::shake256(&[hashed], &mut expected);
            assert_eq!(digest, expected, "{name} {len}");
            println!(
                "{name:<22} {len:>4} B {:>2} blocks: {gas:>5} gas",
                primitives::hash::permutations(len)
            );
        };
        println!("pattern                 bytes   blocks      gas");
        for len in [40, 104, 129, 136, 152, 176, 200, 224, 256, 272, 424] {
            let d = data(len);
            report("memory", len, &absorb(message, len, state), &d, &d);
        }
        // A claim's and a statement's `h40`: the tag a constant, the rest from memory, then a constant tail (the
        // statement's count byte).
        let tagged = |name: &str, len: usize, tail: &[u8]| {
            let d = data(len - 32 - tail.len());
            let mut sponge = Sponge::fresh(state);
            sponge.absorb_const(&tag);
            sponge.absorb_memory(message, d.len());
            report(
                name,
                len,
                &sponge.finish_with_const(tail),
                &d,
                &[&tag[..], &d, tail].concat(),
            );
        };
        for n in 16..=28 {
            tagged(&format!("claim h40 n = {n}"), 32 + 90 + 24 * n, &[]);
        }
        for k in [3u8, 6] {
            tagged(&format!("statement k = {k}"), 33 + 40 * usize::from(k), &[k]);
        }
        // A chain's step: the state's 40 bytes at `state` (copied from calldata first, not counted), kept, then
        // calldata absorbed.
        for len in [40, 104, 136, 176, 200, 224, 256, 424] {
            let d = data(len);
            let prefix = [&push_usize(40)[..], &[PUSH0], &push_usize(state), &[CALLDATACOPY]].concat();
            let mut sponge = Sponge::fresh_keeping(state, 40);
            sponge.absorb_calldata(40, len - 40);
            let (prefix_gas, _) = gas_of(&prefix, &d, message, state + 400);
            let (gas, digest) = gas_of(&[&prefix[..], &sponge.finish()].concat(), &d, message, state);
            let mut expected = [0u8; 40];
            primitives::hash::shake256(&[&d], &mut expected);
            assert_eq!(digest, expected, "chain step {len}");
            println!(
                "chain step            {len:>4} B {:>2} blocks: {:>5} gas",
                primitives::hash::permutations(len),
                gas - prefix_gas
            );
        }
        // A chain's seed: a 23-byte name and the 40-byte IV, constants, then 66 bytes of calldata.
        let (l, cd) = (23, 66);
        let head = data(l + 40 + cd);
        let mut sponge = Sponge::fresh(state);
        sponge.absorb_const(&head[..l + 40]);
        sponge.absorb_calldata(0, cd);
        report("chain seed", head.len(), &sponge.finish(), &head[l + 40..], &head);
    }
}
