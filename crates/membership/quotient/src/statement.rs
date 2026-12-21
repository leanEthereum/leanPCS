// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/membership.rs (`Statement`, `Secret`),
// with the Keccak-256 statement (new here). MIT OR Apache-2.0; see AGENTS.md.
//! The statement: `y = H(x | 0x11^32)`, and a Merkle path of depth [`DEPTH`] from `H(x | 0x22^32)` up to
//! `root`, with `H` = Keccak-256 (Ethereum's `keccak256`) of a 64-byte block.

use primitives::field::F64;
use primitives::hash::hash as keccak256;

pub const DEPTH: usize = 32;

/// The domain constants the leaf and `y` are hashed with.
pub const Y_PAD: u8 = 0x11;
pub const LEAF_PAD: u8 = 0x22;

/// `H(left | right)`.
pub fn pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    keccak256(&[*left, *right].concat())
}

/// The bytes of a proof frame's key: the PIOP contract's 20-byte address, then its `piop_key`, 12 zero bytes (none: the
/// EIP draft's `k = 32`). The one constant to change for another key length.
pub const KEY_BYTES: usize = 32;

/// Where the resolved claim's message starts: after `k`, `m` and the key.
pub const MSG_AT: usize = 2 + KEY_BYTES;

/// The bytes of a membership proof frame's resolved claim ([`Statement::resolved_claim`]).
pub const RESOLVED_CLAIM_BYTES: usize = MSG_AT + 64;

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
/// frame, `docs/night/eipfaithful.md`), whose transcript absorbs the frame's resolved claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub y: [u8; 32],
    pub root: [u8; 32],
    /// The proof frame's key: the PIOP contract's address, then its `piop_key` (12 zero bytes: none; [`key_of`]).
    pub piop: [u8; KEY_BYTES],
}

impl Statement {
    /// The proof frame's message: `y || root`.
    pub fn msg(&self) -> [u8; 64] {
        let mut msg = [0; 64];
        msg[..32].copy_from_slice(&self.y);
        msg[32..].copy_from_slice(&self.root);
        msg
    }

    /// The proof frame's resolved claim (the EIP draft's `k || m || key || msg`): `32 || 64 || piop || y || root`.
    pub fn resolved_claim(&self) -> [u8; RESOLVED_CLAIM_BYTES] {
        let mut claim = [0; RESOLVED_CLAIM_BYTES];
        claim[..2].copy_from_slice(&[KEY_BYTES as u8, 64]);
        claim[2..MSG_AT].copy_from_slice(&self.piop);
        claim[MSG_AT..].copy_from_slice(&self.msg());
        claim
    }

    /// `y` then `root`, each as its four [`words`]: the eight `K`-words the circuit packs its public bits into and
    /// the verifier pins (`quotient::v5z`).
    pub fn words(&self) -> [F64; 8] {
        let ([a, b, c, d], [e, f, g, h]) = (words(&self.y), words(&self.root));
        [a, b, c, d, e, f, g, h]
    }
}

/// What the prover knows. Bit `i` of `directions` says the sibling is on the left at level `i`.
#[derive(Clone, Debug)]
pub struct Secret {
    pub x: [u8; 32],
    pub siblings: [[u8; 32]; DEPTH],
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
        let leaf = pair(&self.x, &[LEAF_PAD; 32]);
        let root = self.siblings.iter().enumerate().fold(leaf, |node, (i, sibling)| {
            if (self.directions >> i) & 1 == 1 {
                pair(sibling, &node)
            } else {
                pair(&node, sibling)
            }
        });
        Statement {
            y: pair(&self.x, &[Y_PAD; 32]),
            root,
            piop,
        }
    }
}

/// A 32-byte value as four `K`-words, eight bytes each read as a big-endian number: bit `j` of word `k` is bit
/// `j % 8` of byte `8 k + 7 - j / 8`.
pub fn words(bytes: &[u8; 32]) -> [F64; 4] {
    std::array::from_fn(|k| F64(u64::from_be_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap())))
}
