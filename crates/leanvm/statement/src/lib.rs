// Adapted from leanVM (https://github.com/leanEthereum/leanVM), commit 42422001, file crates/verifier/src/lib.rs: its
// errors (those reported here). MIT OR Apache-2.0; see AGENTS.md.
//! The verifier pieces generic over the scalar they compute on, shared by `leanvm_rec_1` (π1) and `leanvm_rec_2` (π2).
//! See `README.md`.
//!
//! - [`field`], [`multilinear`], [`scalar`]: the field `E`, multilinear helpers and the scalar a verifier computes on.
//! - [`transcript`]: the SHAKE256 Fiat–Shamir chain (a 40-byte state) ([`transcript::ChainChannel`],
//!   [`transcript::ChainWriter`]).
//! - [`evm`]: the recorder that runs a verifier on a symbolic scalar, the nodes' code for `evm_link`, and a revm
//!   machine with `FIELD_MUL` and EIP-8141's pure context.
//! - [`FastMap`], [`FastSet`]: the hash maps of the setups.

#![forbid(unsafe_code)]

pub mod evm;
pub mod field;
pub mod multilinear;
pub mod scalar;
pub mod transcript;

pub use field::{E, K};

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    StreamExhausted,
    StreamNotConsumed,
    /// New here: the stack claims' batching sumcheck does not close.
    StackBatchTerminal,
    /// New here (`crates/leanvm/rec_2`, π2): a denominator of π2's verifier vanishes at its challenges.
    RecDegenerate,
    /// New here (`crates/leanvm/rec_2`, π2): the proof frame's resolved claim is not π2's (`k = 32`, `m = 32`, 66
    /// bytes).
    RecClaim,
}

impl std::fmt::Display for VerifierError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VerifierError {}

fn require(condition: bool, error: VerifierError) -> Result<(), VerifierError> {
    if condition { Ok(()) } else { Err(error) }
}

/// A map keyed by cells, words or positions of a setup, where SipHash's resistance to chosen keys buys nothing.
pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<Fold>>;

/// The set of [`FastMap`].
pub type FastSet<K> = HashSet<K, BuildHasherDefault<Fold>>;

/// One folded multiply per eight bytes of a key. Adapted from leanVM (commit 10a632c8, file
/// `crates/prover/lean_vm_core/src/cpu/execute.rs`), whose `Fold` takes a slice one byte at a time.
#[derive(Default)]
pub struct Fold(u64);

impl Hasher for Fold {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    #[inline(always)]
    fn write_u32(&mut self, k: u32) {
        self.write_u64(k.into());
    }
    #[inline(always)]
    fn write_u64(&mut self, k: u64) {
        let p = u128::from(self.0 ^ k) * 0x9e37_79b9_7f4a_7c15;
        self.0 = p as u64 ^ (p >> 64) as u64;
    }
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}
