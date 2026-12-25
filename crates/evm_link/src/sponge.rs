// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Keccak sponge on EIP-8563's `KECCAKF1600`: code that hashes a message laid out in memory (SHAKE256 with the
//! padding byte `0x1F`, Keccak-256 with `0x01`), its last state left in memory, the digest its first bytes.
//!
//! The message is padded in place (`pad10*1` at the rate of 136 bytes: the padding byte right after the message, `0x80`
//! XORed into the block's last byte, one byte `first | 0x80` when the message ends one byte short of a block) and
//! absorbed block by block into a 200-byte state elsewhere in memory. Every write is a whole word or a byte, so the
//! code never writes a capacity byte with message data (EIP-8563's warning): a block's fifth word, bytes `128 .. 160`,
//! is cut to its top 8 bytes before it is XORed in.

use crate::op::{KECCAKF1600, MLOAD, MSTORE, MSTORE8, PUSH0, SHL, SHR, XOR, push_usize};

/// The sponge's rate, in bytes: SHAKE256's and Keccak-256's.
pub const RATE: usize = 136;
/// The bytes of a Keccak-f\[1600\] state.
pub const STATE_BYTES: usize = 200;
/// SHAKE256's padding byte (FIPS 202: the suffix `1111`, then `pad10*1`'s first bit).
pub const SHAKE_PAD: u8 = 0x1f;
/// Keccak-256's padding byte (`KECCAK256`'s).
pub const KECCAK_PAD: u8 = 0x01;

/// The bytes of a message of `len` bytes padded: whole blocks, at least one byte of padding.
pub fn padded_len(len: usize) -> usize {
    (len / RATE + 1) * RATE
}

/// The bytes of memory [`absorb`] may write from the message's start: the message padded, and up to 31 bytes past it
/// (its last zero word).
pub fn message_extent(len: usize) -> usize {
    padded_len(len) + 31
}

/// Code: the sponge (padding byte `first`) on the `len` bytes of memory at `message`, its state after the last block
/// left at `state` (200 bytes; the digest is its first bytes, the rate its first 136). It writes the message's padding
/// in place (memory `message + len .. message + message_extent(len)`: zeros, then the padding bytes) and the state's
/// 200 bytes, and reads the padded message; the two regions must not overlap. The stack is left as it was.
pub fn absorb(message: usize, len: usize, state: usize, first: u8) -> Vec<u8> {
    let padded = padded_len(len);
    let mut code = vec![];
    // Zeros from the message's end to the padded block's.
    for at in (message + len..message + padded).step_by(32) {
        code.extend([&[PUSH0][..], &push_usize(at), &[MSTORE]].concat());
    }
    // The padding: `first` after the message, `0x80` in the block's last byte (one byte if they are the same).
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
                // The block's last 8 bytes, the word's top: the capacity's bytes zero.
                code.extend([&push_usize(192)[..], &[SHR], &push_usize(192), &[SHL]].concat());
            }
            if block > 0 {
                code.extend([&push_usize(state + 32 * word)[..], &[MLOAD, XOR]].concat());
            }
            code.extend([&push_usize(state + 32 * word)[..], &[MSTORE]].concat());
        }
        if block == 0 {
            // The rest of the capacity, bytes 160 .. 200: zero.
            for at in [160, 168] {
                code.extend([&[PUSH0][..], &push_usize(state + at), &[MSTORE]].concat());
            }
        }
        code.extend([&push_usize(state)[..], &[KECCAKF1600]].concat());
    }
    code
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
        assert_eq!(message_extent(200), 303);
    }
}
