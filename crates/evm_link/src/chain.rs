// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Fiat–Shamir chain every PIOP of this repository runs (π1's, π2's, membership's): one implementation, on bytes.
//!
//! **The chain's hash** ([`chain_rate`]) is SHAKE256's sponge (Keccak-f\[1600\], rate 136, capacity 512) with its own
//! domain byte [`CHAIN_DOMAIN`] in place of SHAKE's `0x1F`: the byte XORed right after the message, `0x80` in the
//! block's last byte (one byte `0x82` when the message ends one byte short of a block), read as its whole rate after
//! the last permutation. A message padded with one domain byte is never a message padded with another (the padding is
//! injective on the pair), so a chain hash and a SHAKE256 hash (leanPCS's trees, claim seeds, `h40`) are never the same
//! sponge input, whatever the lengths: distinct queries of the hash oracle (as in any sponge, a non-final block of one
//! may still equal a final block of the other). The domain byte is TurboSHAKE's convention (a byte of `0x01 ..= 0x7F`:
//! suffix bits, then `pad10*1`'s first bit) on the full Keccak-f; `0x02` is the suffix `0`, which no FIPS 202 or SP
//! 800-185 function uses on byte strings (Keccak-256 `0x01`, SHA-3 `0x06`, SHAKE `0x1F`, cSHAKE `0x04`, RawSHAKE
//! `0x07`).
//!
//! **A step** ([`step`]) hashes the 40-byte state and the bytes sent since the last challenge, as they are: the next
//! state is the rate's first [`STATE_BYTES`], challenge `k` (`k < count ≤` [`WIDE_MAX`]) the rate's bytes
//! `16 + 24k .. 40 + 24k` ([`challenge_bytes`]; challenge 0 the state's last 24 bytes). **A seed** ([`chain_seed`]) is
//! the state of a hash of its parts concatenated (a name, an IV, the public input or resolved claim). An IV is such a
//! seed of the deployment's constants.

use primitives::hash::{RATE, keccak_f};

/// The chain's domain byte, in place of SHAKE256's `0x1F` (module documentation).
pub const CHAIN_DOMAIN: u8 = 0x02;

/// The chain's state: the first 40 bytes of a chain hash.
pub const STATE_BYTES: usize = 40;

/// A challenge's bytes: an element of `E`, big-endian.
pub const CHALLENGE_BYTES: usize = 24;

/// The most challenges one step gives: five of 24 bytes in the rate's bytes `16 .. 136`.
pub const WIDE_MAX: usize = 5;

/// The sponge's padding byte after the message (`pad10*1`'s last bit, `0x80`, is in the block's last byte).
const PAD_LAST: u8 = 0x80;

/// **The chain's hash**: the sponge with [`CHAIN_DOMAIN`] of `parts` concatenated, its whole rate after the last
/// permutation. Every chain step, seed and IV goes through here.
pub fn chain_rate(parts: &[&[u8]]) -> [u8; RATE] {
    let mut state = [0u64; 25];
    let mut block = [0u8; RATE];
    let mut pos = 0;
    let absorb = |state: &mut [u64; 25], block: &[u8; RATE]| {
        for (lane, bytes) in state.iter_mut().zip(block.as_chunks::<8>().0) {
            *lane ^= u64::from_le_bytes(*bytes);
        }
        keccak_f(state);
    };
    for byte in parts.iter().flat_map(|part| part.iter()) {
        block[pos] = *byte;
        pos += 1;
        if pos == RATE {
            absorb(&mut state, &block);
            pos = 0;
        }
    }
    block[pos..].fill(0);
    block[pos] ^= CHAIN_DOMAIN;
    block[RATE - 1] ^= PAD_LAST;
    absorb(&mut state, &block);
    let mut out = [0; RATE];
    for (bytes, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    out
}

/// The state a chain hash leaves: its rate's first [`STATE_BYTES`].
pub fn state_of(out: &[u8; RATE]) -> [u8; STATE_BYTES] {
    out[..STATE_BYTES].try_into().expect("40 bytes")
}

/// Challenge `k` of a chain hash's rate: its bytes `16 + 24k .. 40 + 24k`; challenge 0 is the state's last 24 bytes.
pub fn challenge_bytes(out: &[u8; RATE], k: usize) -> [u8; CHALLENGE_BYTES] {
    assert!(k < WIDE_MAX, "five challenges a step");
    out[16 + 24 * k..40 + 24 * k].try_into().expect("24 bytes")
}

/// The chain's seed of `parts` concatenated: the state of their hash.
pub fn chain_seed(parts: &[&[u8]]) -> [u8; STATE_BYTES] {
    state_of(&chain_rate(parts))
}

/// A chain step from `state` on `data`, the bytes sent since the last challenge: the next state and `count` challenges
/// of one hash (`1 ≤ count ≤` [`WIDE_MAX`]).
pub fn step(state: &[u8; STATE_BYTES], data: &[u8], count: usize) -> ([u8; STATE_BYTES], Vec<[u8; CHALLENGE_BYTES]>) {
    assert!((1..=WIDE_MAX).contains(&count), "one to five challenges a step");
    let out = chain_rate(&[state, data]);
    (state_of(&out), (0..count).map(|k| challenge_bytes(&out, k)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sponge with the domain byte `0x1F` is SHAKE256, at every padding case; with [`CHAIN_DOMAIN`] it differs.
    fn sponge(data: &[u8], domain: u8) -> [u8; RATE] {
        let mut state = [0u64; 25];
        let mut padded = data.to_vec();
        padded.push(domain);
        padded.resize(padded.len().next_multiple_of(RATE), 0);
        *padded.last_mut().unwrap() ^= PAD_LAST;
        for block in padded.chunks(RATE) {
            for (lane, bytes) in state.iter_mut().zip(block.chunks(8)) {
                *lane ^= u64::from_le_bytes(bytes.try_into().unwrap());
            }
            keccak_f(&mut state);
        }
        let mut out = [0; RATE];
        for (bytes, lane) in out.chunks_mut(8).zip(state) {
            bytes.copy_from_slice(&lane.to_le_bytes());
        }
        out
    }

    #[test]
    fn chain_rate_is_the_sponge_with_its_domain_byte() {
        for len in [0usize, 1, 39, 40, 95, 96, 134, 135, 136, 137, 271, 272, 273, 1000] {
            let data: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
            let mut shake = [0u8; RATE];
            primitives::hash::shake256(&[&data], &mut shake);
            assert_eq!(sponge(&data, 0x1f), shake, "the reference sponge is SHAKE256 at {len} bytes");
            let (head, tail) = data.split_at(len / 3);
            assert_eq!(chain_rate(&[head, tail]), sponge(&data, CHAIN_DOMAIN), "{len} bytes");
            assert_ne!(chain_rate(&[&data]), shake, "{len} bytes: not SHAKE256");
        }
    }

    /// Challenge 0 is the state's last 24 bytes; one step's five challenges are distinct.
    #[test]
    fn steps_and_challenges() {
        let seed = chain_seed(&[b"chain test", &[7; 40]]);
        let (state, challenges) = step(&seed, &[1, 2, 3], WIDE_MAX);
        assert_eq!(challenges[0][..], state[16..]);
        assert!((0..WIDE_MAX).all(|j| (0..j).all(|i| challenges[i] != challenges[j])));
        let (again, one) = step(&seed, &[1, 2, 3], 1);
        assert_eq!((again, one[0]), (state, challenges[0]));
    }
}
