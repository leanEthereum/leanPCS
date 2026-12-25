// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, `FiatShamirState::keccak` (crates/fiat_shamir/src/lib.rs); new here: the
// chain SHAKE256-320 with a 40-byte state (`chain_hash`) in place of Keccak-256. MIT OR Apache-2.0; see AGENTS.md.
//! The reduction's transcript: a SHAKE256-320 chain (as leanPCS's trees), which its verifier, an EVM contract,
//! computes with EIP-8563's `KECCAKF1600`.
//!
//! The state is 40 bytes, first [`chain_hash`] of the label. A challenge is [`chain_hash`] of the state and of every
//! scalar sent since the last challenge, each a 32-byte big-endian word (limb 0 lowest, which is how the EVM holds a
//! field element); the digest is the new state, and its low 192 bits (its bytes `16..40`, big-endian) the challenge
//! (as π1's and π2's chains, `leanvm_statement::transcript`). The protocol fixes how many scalars precede each
//! challenge, so no length or tag is hashed. A commitment's 40-byte root (leanPCS's) rides the stream as the two
//! scalars of [`root_halves`]; the seed is [`chain_hash`] of a label that holds the statement (its name, the
//! transcript's version, separates it from every other chain).
//!
//! The chaining function is [`chain_hash`] alone (here, in the contract's code generator and in the Lean's
//! `Spec.Membership.Transcript`): a 40-byte digest of one sponge, so that a state reused by two messages costs a
//! 320-bit collision.

use pcs_claim::lean_pcs::Root;
use primitives::field::F192;

/// The bytes of the chain's state.
pub const STATE_BYTES: usize = 40;

/// **The chaining function**: SHAKE256 (FIPS 202) of `data`, its first 40 bytes (`lean_pcs_verifier::shake256_320`,
/// leanPCS's hash). The state of the chain is its digest, the label's first, then each step's.
pub fn chain_hash(data: &[u8]) -> [u8; STATE_BYTES] {
    let mut out = [0u8; STATE_BYTES];
    primitives::hash::shake256(&[data], &mut out);
    out
}

/// A 40-byte root as the two scalars the membership stream carries: its first 16 bytes as a big-endian number (`c1`
/// its first 8 bytes, `c0` the next 8, `c2` zero), then its last 24 as an element (`pcs_claim::element_of`: `c2`
/// bytes 16..24, `c1` 24..32, `c0` 32..40). As 32-byte words, as the chain hashes them: the root's first 16 bytes
/// right-aligned (`CALLDATALOAD(at) >> 128` in the EVM), then its last 24 right-aligned (the low 24 bytes of
/// `CALLDATALOAD(at + 8)`).
pub fn root_halves(root: &Root) -> [F192; 2] {
    let word = |at: usize| u64::from_be_bytes(root[at..at + 8].try_into().expect("8 bytes"));
    [
        F192::new(word(8), word(0), 0),
        pcs_claim::element_of(root[16..].try_into().expect("24 bytes")),
    ]
}

/// The root two scalars of [`root_halves`] stand for, if the first is a 128-bit number (no third limb).
pub fn halves_root(scalars: &[F192; 2]) -> Result<Root, TranscriptError> {
    if scalars[0].c2 != 0 {
        return Err(TranscriptError::NotARoot);
    }
    let mut root = [0u8; 40];
    root[..8].copy_from_slice(&scalars[0].c1.to_be_bytes());
    root[8..16].copy_from_slice(&scalars[0].c0.to_be_bytes());
    root[16..].copy_from_slice(&pcs_claim::element_bytes(scalars[1]));
    Ok(root)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TranscriptError {
    /// The stream ended before the verifier read all it needs.
    Exhausted,
    /// The stream holds more than the verifier reads.
    Trailing,
    /// A commitment's first scalar is not a 128-bit number.
    NotARoot,
}

/// A proof: the scalars, in the order sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub stream: Vec<F192>,
}

/// The chain itself, shared by both sides.
#[derive(Clone, Debug)]
struct Chain {
    state: [u8; STATE_BYTES],
    pending: Vec<F192>,
    draws: usize,
}

#[cfg(test)]
thread_local! {
    /// Test-only: challenges every chain of this thread returns in place of its draws, `k`-th for its `k`-th draw
    /// (the hiding test fixes the challenges to see the proof as a function of the prover's randomness).
    pub(crate) static FIXED: std::cell::RefCell<Option<Vec<F192>>> = const { std::cell::RefCell::new(None) };
}

impl Chain {
    fn new(label: &[u8]) -> Self {
        Self {
            state: chain_hash(label),
            pending: Vec::new(),
            draws: 0,
        }
    }

    fn sample(&mut self) -> F192 {
        // A step absorbs 32 bytes a scalar, never 40: its input is never 80 bytes, a leanPCS Merkle parent's (as
        // `leanvm_statement::transcript::assert_step_length` asserts for π1's and π2's chains).
        let mut input = Vec::with_capacity(STATE_BYTES + 32 * self.pending.len());
        input.extend_from_slice(&self.state);
        for x in self.pending.drain(..) {
            input.extend_from_slice(&[0u8; 8]);
            input.extend_from_slice(&pcs_claim::element_bytes(x));
        }
        self.state = chain_hash(&input);
        self.draws += 1;
        #[cfg(test)]
        if let Some(x) = FIXED.with(|fixed| fixed.borrow().as_ref().map(|f| f[self.draws - 1])) {
            return x;
        }
        pcs_claim::element_of(self.state[16..].try_into().unwrap())
    }
}

/// The prover's side: sends scalars and draws challenges.
#[derive(Clone)]
pub struct ProverChain {
    chain: Chain,
    stream: Vec<F192>,
}

impl ProverChain {
    pub fn new(label: &[u8]) -> Self {
        Self {
            chain: Chain::new(label),
            stream: Vec::new(),
        }
    }

    pub fn send(&mut self, x: F192) {
        self.chain.pending.push(x);
        self.stream.push(x);
    }

    pub fn send_root(&mut self, root: &Root) {
        root_halves(root).into_iter().for_each(|x| self.send(x));
    }

    pub fn sample(&mut self) -> F192 {
        self.chain.sample()
    }

    pub fn into_proof(self) -> Proof {
        Proof { stream: self.stream }
    }
}

/// The verifier's side: reads scalars off a proof and draws the same challenges.
pub struct VerifierChain<'a> {
    chain: Chain,
    stream: &'a [F192],
}

#[allow(clippy::should_implement_trait)]
impl<'a> VerifierChain<'a> {
    pub fn new(label: &[u8], proof: &'a Proof) -> Self {
        Self {
            chain: Chain::new(label),
            stream: &proof.stream,
        }
    }

    pub fn next(&mut self) -> Result<F192, TranscriptError> {
        let (&x, rest) = self.stream.split_first().ok_or(TranscriptError::Exhausted)?;
        self.stream = rest;
        self.chain.pending.push(x);
        Ok(x)
    }

    pub fn next_root(&mut self) -> Result<[F192; 2], TranscriptError> {
        let scalars = [self.next()?, self.next()?];
        halves_root(&scalars).map(|_| scalars)
    }

    pub fn sample(&mut self) -> F192 {
        self.chain.sample()
    }

    pub fn finish(&self) -> Result<(), TranscriptError> {
        if self.stream.is_empty() {
            Ok(())
        } else {
            Err(TranscriptError::Trailing)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_round_trip_and_sides_agree() {
        let root: Root = std::array::from_fn(|i| (7 * i + 3) as u8);
        assert_eq!(halves_root(&root_halves(&root)), Ok(root));
        let mut p = ProverChain::new(b"label");
        p.send_root(&root);
        let a = p.sample();
        p.send(F192::new(1, 2, 3));
        let b = p.sample();
        let proof = p.into_proof();
        let mut v = VerifierChain::new(b"label", &proof);
        assert_eq!(v.next_root(), Ok(root_halves(&root)));
        assert_eq!(v.sample(), a);
        assert_eq!(v.next(), Ok(F192::new(1, 2, 3)));
        assert_eq!(v.sample(), b);
        assert_eq!(v.finish(), Ok(()));
    }
}
