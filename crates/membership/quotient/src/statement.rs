// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/membership.rs (`Statement`, `Secret`),
// with the SHAKE256-320 statement (new here). MIT OR Apache-2.0; see AGENTS.md.
//! The statement: `y`, the first [`Y_BYTES`] bytes of `h40("membership-y", x)`, and a Merkle path of depth [`DEPTH`] from the leaf
//! `h40("membership-leaf", x)` up to `root`, each node `h40("membership-node", left | right)`: `h40(tag, m)` the EIP
//! draft's SHAKE256-320 of `tag32 | m` (40 bytes; `evm_link::wire::h40`), one Keccak-f each (64 and 112 bytes).

use primitives::field::F64;

pub const DEPTH: usize = 32;

/// The bytes of a hash: `y`, a node, the root, a sibling.
pub const HASH_BYTES: usize = 40;

/// A hash: SHAKE256-320's 40 bytes.
pub type Hash = [u8; HASH_BYTES];

/// The bytes of a tag as hashed (`tag32`).
pub const TAG_BYTES: usize = 32;

/// The tags of `y`, of a leaf and of a node: they keep the three uses apart, and apart from leanPCS's trees (untagged)
/// and the frame's `h40`s (`leanPCS-claim`, `leanPCS-statement`).
pub const Y_TAG: &[u8] = b"membership-y";
pub const LEAF_TAG: &[u8] = b"membership-leaf";
pub const NODE_TAG: &[u8] = b"membership-node";

/// A tag, then zeros to [`TAG_BYTES`].
pub fn tag32(tag: &[u8]) -> [u8; TAG_BYTES] {
    assert!(tag.len() <= TAG_BYTES);
    let mut out = [0; TAG_BYTES];
    out[..tag.len()].copy_from_slice(tag);
    out
}

/// The EIP draft's `h40(tag, m)`: SHAKE256 of `tag32 | m`, its first 40 bytes.
pub fn h40(tag: &[u8], m: &[u8]) -> Hash {
    let mut out = [0; HASH_BYTES];
    primitives::hash::shake256(&[&tag32(tag), m], &mut out);
    out
}

/// A node: `h40("membership-node", left | right)`.
pub fn pair(left: &Hash, right: &Hash) -> Hash {
    h40(NODE_TAG, &[*left, *right].concat())
}

/// A leaf: `h40("membership-leaf", x)`.
pub fn leaf(x: &[u8; 32]) -> Hash {
    h40(LEAF_TAG, x)
}

/// The bytes of `y`: the frame's `msg = y || root` is at most 64 bytes (EIP-8141's `32 <= m <= 64`), so `y` is
/// `h40`'s first 24 bytes (its collisions at `2^96` only give two of one's own leaves one tag; another's `y` is a
/// second preimage, `2^192`) and `root` its whole 40 (the tree's binding).
pub const Y_BYTES: usize = 24;

/// The tag `y`: the first [`Y_BYTES`] bytes of `h40("membership-y", x)`.
pub type Tag = [u8; Y_BYTES];

/// The tag `y` of `x`.
pub fn tag_of(x: &[u8; 32]) -> Tag {
    h40(Y_TAG, x)[..Y_BYTES].try_into().unwrap()
}

/// The bytes of a proof frame's key: the PIOP contract's 20-byte address, then its `piop_key`, 12 zero bytes (none: the
/// EIP draft's `k = 32`). The one constant to change for another key length.
pub const KEY_BYTES: usize = 32;

/// Where the resolved claim's message starts: after `k`, `m` and the key.
pub const MSG_AT: usize = 2 + KEY_BYTES;

/// The bytes of a membership proof frame's resolved claim ([`Statement::resolved_claim`]).
pub const RESOLVED_CLAIM_BYTES: usize = MSG_AT + MSG_BYTES;

/// The bytes of the frame's message `y || root`.
pub const MSG_BYTES: usize = Y_BYTES + HASH_BYTES;

const _: () = assert!(MSG_BYTES >= 32 && MSG_BYTES <= 64 && MSG_BYTES.is_multiple_of(8));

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

/// The public values: `y` and the Merkle root, and the PIOP contract the proof is for (the key of its leanPCS proof
/// frame, `docs/frame.md`), whose transcript absorbs the frame's resolved claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub y: Tag,
    pub root: Hash,
    /// The proof frame's key: the PIOP contract's address, then its `piop_key` (12 zero bytes: none; [`key_of`]).
    pub piop: [u8; KEY_BYTES],
}

impl Statement {
    /// The proof frame's message: `y || root`.
    pub fn msg(&self) -> [u8; MSG_BYTES] {
        let mut msg = [0; MSG_BYTES];
        msg[..Y_BYTES].copy_from_slice(&self.y);
        msg[Y_BYTES..].copy_from_slice(&self.root);
        msg
    }

    /// The proof frame's resolved claim (the EIP draft's `k || m || key || msg`): `32 || 80 || piop || y || root`.
    pub fn resolved_claim(&self) -> [u8; RESOLVED_CLAIM_BYTES] {
        let mut claim = [0; RESOLVED_CLAIM_BYTES];
        claim[..2].copy_from_slice(&[KEY_BYTES as u8, MSG_BYTES as u8]);
        claim[2..MSG_AT].copy_from_slice(&self.piop);
        claim[MSG_AT..].copy_from_slice(&self.msg());
        claim
    }

    /// The message `y || root` as its [`MSG_WORDS`] [`words`] (`y`'s three, then `root`'s five): the `K`-words the
    /// circuit packs its public bits into and the verifier pins (`quotient::v5z`).
    pub fn words(&self) -> [F64; MSG_WORDS] {
        words(&self.msg())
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
    /// The statement this secret proves, by hashing natively, for no PIOP contract in particular (its `piop` zero:
    /// [`Self::statement_for`] names one).
    pub fn statement(&self) -> Statement {
        self.statement_for(key_of([0; 20]))
    }

    /// The statement this secret proves, for the PIOP contract whose key is `piop` ([`key_of`] its address).
    pub fn statement_for(&self, piop: [u8; KEY_BYTES]) -> Statement {
        let root = self.siblings.iter().enumerate().fold(leaf(&self.x), |node, (i, sibling)| {
            if (self.directions >> i) & 1 == 1 {
                pair(sibling, &node)
            } else {
                pair(&node, sibling)
            }
        });
        Statement {
            y: tag_of(&self.x),
            root,
            piop,
        }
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
