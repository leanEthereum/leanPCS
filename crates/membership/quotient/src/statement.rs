// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/membership.rs (`Statement`, `Secret`),
// with the SHAKE256-320 statement (new here). MIT OR Apache-2.0; see AGENTS.md.
//! The statement: the tag `y = h40("membership-y", x)` and a Merkle path of depth [`DEPTH`] from the leaf
//! `h40("membership-leaf", x)` up to `root`, each node `h40("membership-node", left | right)`; the proof frame's
//! message is `msg = h40("membership-msg", y | root)`, the one public value. `h40(tag, m)` is the EIP draft's
//! SHAKE256-320 of `tag32 | m` (40 bytes; `evm_link::wire::h40`), one Keccak-f each (64 and 112 bytes). A consumer
//! holds `root` and `y` and recomputes `msg` (`docs/frame.md`). The tags, not the lengths, keep these hashes apart from
//! the other SHAKE256-320 calls of the same lengths (the transcripts' chain steps: a state's first 32 bytes would have
//! to equal a `tag32`).

pub use evm_link::wire::{TAG_BYTES, h40, tag32};
use primitives::field::F64;

pub const DEPTH: usize = 32;

/// The bytes of a hash: `y`, a node, the root, a sibling, the message.
pub const HASH_BYTES: usize = 40;

/// A hash: SHAKE256-320's 40 bytes.
pub type Hash = [u8; HASH_BYTES];

/// The tags of `y`, of a leaf, of a node and of the message: they keep the four uses apart, and apart from leanPCS's
/// trees (untagged) and the frame's `h40`s (`leanPCS-claim`, `leanPCS-statement`).
pub const Y_TAG: &[u8] = b"membership-y";
pub const LEAF_TAG: &[u8] = b"membership-leaf";
pub const NODE_TAG: &[u8] = b"membership-node";
pub const MSG_TAG: &[u8] = b"membership-msg";

/// A node: `h40("membership-node", left | right)`.
pub fn pair(left: &Hash, right: &Hash) -> Hash {
    h40(NODE_TAG, &[*left, *right].concat())
}

/// A leaf: `h40("membership-leaf", x)`.
pub fn leaf(x: &[u8; 32]) -> Hash {
    h40(LEAF_TAG, x)
}

/// The tag `y = h40("membership-y", x)`.
pub fn tag_of(x: &[u8; 32]) -> Hash {
    h40(Y_TAG, x)
}

/// The frame's message `h40("membership-msg", y | root)`.
pub fn msg_of(y: &Hash, root: &Hash) -> Hash {
    h40(MSG_TAG, &[*y, *root].concat())
}

const _: () = assert!(
    TAG_BYTES + 2 * HASH_BYTES < primitives::hash::RATE,
    "a node and the message are one Keccak-f"
);

/// The PIOP contract's address in the tests, examples and Lean data: any 20 nonzero bytes, as a deployed address has
/// about.
pub const TEST_PIOP: [u8; 20] = [0x5c; 20];

/// The bytes of a proof frame's key: the PIOP contract's 20-byte address, then its `piop_key`, 12 zero bytes (none: the
/// EIP draft's `k = 32`). The one constant to change for another key length.
pub const KEY_BYTES: usize = 32;

/// Where the resolved claim's message starts: after `k`, `m` and the key.
pub const MSG_AT: usize = 2 + KEY_BYTES;

/// The bytes of a membership proof frame's resolved claim ([`Statement::resolved_claim`]).
pub const RESOLVED_CLAIM_BYTES: usize = MSG_AT + MSG_BYTES;

/// The bytes of the frame's message ([`msg_of`]).
pub const MSG_BYTES: usize = HASH_BYTES;

/// Whether `key` is a PIOP contract's address with an empty `piop_key` (its bytes after the address all zero): the
/// only key the membership contract and verifier accept.
pub(crate) fn key_is_empty(key: &[u8; KEY_BYTES]) -> bool {
    key[20..].iter().all(|&b| b == 0)
}

/// The key of the PIOP contract at `address`: the address, then zeros (an empty `piop_key`).
pub fn key_of(address: [u8; 20]) -> [u8; KEY_BYTES] {
    let mut key = [0; KEY_BYTES];
    key[..20].copy_from_slice(&address);
    key
}

/// The public values: the frame's message ([`msg_of`] of `y` and the Merkle root), and the PIOP contract the proof
/// is for (the key of its leanPCS proof frame, `docs/frame.md`), whose transcript absorbs the frame's resolved claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub msg: Hash,
    /// The proof frame's key: the PIOP contract's address, then its `piop_key` (12 zero bytes: none; [`key_of`]).
    pub piop: [u8; KEY_BYTES],
}

impl Statement {
    /// The statement of `y` and `root` for the PIOP contract whose key is `piop`.
    pub fn of(y: &Hash, root: &Hash, piop: [u8; KEY_BYTES]) -> Self {
        Self {
            msg: msg_of(y, root),
            piop,
        }
    }

    /// The proof frame's resolved claim (the EIP draft's `k || m || key || msg`): `32 || 40 || piop || msg`.
    pub fn resolved_claim(&self) -> [u8; RESOLVED_CLAIM_BYTES] {
        let mut claim = [0; RESOLVED_CLAIM_BYTES];
        claim[..2].copy_from_slice(&[KEY_BYTES as u8, MSG_BYTES as u8]);
        claim[2..MSG_AT].copy_from_slice(&self.piop);
        claim[MSG_AT..].copy_from_slice(&self.msg);
        claim
    }

    /// The message as its [`MSG_WORDS`] [`words`]: the `K`-words the circuit packs its public bits into and the
    /// verifier pins (`quotient::v5z`).
    pub fn words(&self) -> [F64; MSG_WORDS] {
        words(&self.msg)
    }
}

/// What the prover knows. Bit `i` of `directions` says the sibling is on the left at level `i`.
#[derive(Clone, Debug)]
pub struct Secret {
    pub x: [u8; 32],
    pub siblings: [Hash; DEPTH],
    pub directions: u32,
}

impl Secret {
    /// A random secret (tests and benchmarks): each byte of `x` and of the siblings the low byte of a `next_u64`, then
    /// `directions`, or a draw's low 32 bits.
    pub fn random(rng: &mut impl rand::RngCore, directions: Option<u32>) -> Self {
        Self {
            x: std::array::from_fn(|_| rng.next_u64() as u8),
            siblings: std::array::from_fn(|_| std::array::from_fn(|_| rng.next_u64() as u8)),
            directions: directions.unwrap_or_else(|| rng.next_u64() as u32),
        }
    }

    /// The tag `y` of the leaf.
    pub fn y(&self) -> Hash {
        tag_of(&self.x)
    }

    /// The root the path reaches.
    pub fn root(&self) -> Hash {
        self.siblings
            .iter()
            .enumerate()
            .fold(leaf(&self.x), |node, (i, sibling)| {
                if (self.directions >> i) & 1 == 1 {
                    pair(sibling, &node)
                } else {
                    pair(&node, sibling)
                }
            })
    }

    /// The statement this secret proves, by hashing natively, for no PIOP contract in particular (its `piop` zero:
    /// [`Self::statement_for`] names one).
    pub fn statement(&self) -> Statement {
        self.statement_for(key_of([0; 20]))
    }

    /// The statement this secret proves, for the PIOP contract whose key is `piop` ([`key_of`] its address).
    pub fn statement_for(&self, piop: [u8; KEY_BYTES]) -> Statement {
        Statement::of(&self.y(), &self.root(), piop)
    }
}

/// The `K`-words of the message.
pub const MSG_WORDS: usize = MSG_BYTES / 8;

/// `8 N` bytes as `N` `K`-words, eight bytes each read as a big-endian number: bit `j` of word `k` is bit `j % 8` of
/// byte `8 k + 7 - j / 8`.
pub fn words<const B: usize, const N: usize>(bytes: &[u8; B]) -> [F64; N] {
    const { assert!(B == 8 * N) };
    std::array::from_fn(|k| F64(u64::from_be_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap())))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// A known answer, computed independently (Python's `hashlib.shake_256`): `x = 00 01 .. 1f`, sibling `i` the byte
    /// `i + 1` forty times, directions `0x5A3C96F0`. It pins the tags, the left/right order and the message's bytes.
    #[test]
    fn statement_known_answer() {
        let secret = Secret {
            x: std::array::from_fn(|i| i as u8),
            siblings: std::array::from_fn(|i| [i as u8 + 1; HASH_BYTES]),
            directions: 0x5A3C_96F0,
        };
        assert_eq!(
            hex(&leaf(&secret.x)),
            "02139ab091701bab9c38da1c03c384de8ae801d4f3259594a8af4187f29bf4265070a7b4c6c3b31b"
        );
        assert_eq!(
            hex(&secret.root()),
            "16368b5047100f96da535beddf33373a6243dc188b2fbfbc2d1d70b0725b2b03f43e5baf312f5929"
        );
        assert_eq!(
            hex(&secret.y()),
            "837a505042355867c00d81096b9397a4302cfb6fe2b9c4f681ee305e2d5a252c0a9a887b87888590"
        );
        let statement = secret.statement_for(key_of(TEST_PIOP));
        assert_eq!(
            hex(&statement.msg),
            "cf0c7b463eb4f46ad57c601e7461e0d68da96133f5bc134201bfb754fe1e7d26383291779745279d"
        );
        assert_eq!(statement.resolved_claim()[..2], [32, 40]);
        assert_eq!(statement.resolved_claim()[MSG_AT..], statement.msg);
    }
}
