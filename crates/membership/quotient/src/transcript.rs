// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, `FiatShamirState::keccak` (crates/fiat_shamir/src/lib.rs); new here: the
// PIOPs' one chain (`evm_link::chain`, SHAKE256's sponge with its own domain byte) on the stream's bytes, a 40-byte
// state, wide draws. MIT OR Apache-2.0; see AGENTS.md.
//! The reduction's transcript: the PIOPs' one Fiat–Shamir chain ([`evm_link::chain`], as π1's and π2's), which its
//! verifier, an EVM contract, computes with EIP-8563's `KECCAKF1600`.
//!
//! The state is 40 bytes, first the chain's seed of a label that holds the statement ([`crate::v5z::verifier::label`]:
//! the transcript's name and version, the circuit's IV, the frame's resolved claim). A challenge is a chain step on the
//! state and the stream's bytes sent since the last challenge, exactly as the frame's transcript holds them: a
//! commitment's 40-byte root, a scalar's 24 bytes (big-endian, `pcs_claim::element_bytes`). One step gives up to
//! [`WIDE_MAX`] challenges ([`ProverChain::sample_wide`]): challenge `k` the rate's bytes `16 + 24k .. 40 + 24k`, the
//! first the new state's last 24 bytes. The protocol fixes how many bytes precede each challenge, so no length or tag
//! is hashed. A root rides the scalar stream as the two scalars of [`root_halves`] (its bytes, read back by
//! [`halves_root`]).

pub use evm_link::chain::{STATE_BYTES, WIDE_MAX};
use pcs_claim::lean_pcs::Root;
use primitives::field::F192;

/// A 40-byte root as the two scalars the membership stream carries: its first 16 bytes as a big-endian number (`c1`
/// its first 8 bytes, `c0` the next 8, `c2` zero), then its last 24 as an element (`pcs_claim::element_of`: `c2`
/// bytes 16..24, `c1` 24..32, `c0` 32..40). The stream's bytes of the two are the root's.
pub fn root_halves(root: &Root) -> [F192; 2] {
    let word = |at: usize| u64::from_be_bytes(root[at..at + 8].try_into().expect("8 bytes"));
    [
        F192::new(word(8), word(0), 0),
        pcs_claim::element_of(root[16..].try_into().expect("24 bytes")),
    ]
}

/// The root two scalars stand for, if the first is a 128-bit number (no third limb).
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

/// A proof: the scalars, in the order sent (a root as its two [`root_halves`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub stream: Vec<F192>,
}

/// The chain itself, shared by both sides: its state and the stream's bytes since the last challenge.
#[derive(Clone, Debug)]
struct Chain {
    state: [u8; STATE_BYTES],
    pending: Vec<u8>,
    draws: usize,
}

#[cfg(test)]
thread_local! {
    /// Test-only: challenges every chain of this thread returns in place of its draws, `k`-th for its `k`-th challenge
    /// (the hiding test fixes the challenges to see the proof as a function of the prover's randomness).
    pub(crate) static FIXED: std::cell::RefCell<Option<Vec<F192>>> = const { std::cell::RefCell::new(None) };
}

impl Chain {
    fn new(seed: [u8; STATE_BYTES]) -> Self {
        Self {
            state: seed,
            pending: Vec::new(),
            draws: 0,
        }
    }

    fn sample_wide(&mut self, count: usize) -> Vec<F192> {
        let (state, challenges) = evm_link::chain::step(&self.state, &self.pending, count);
        self.state = state;
        self.pending.clear();
        challenges
            .iter()
            .map(|bytes| {
                self.draws += 1;
                #[cfg(test)]
                if let Some(x) = FIXED.with(|fixed| fixed.borrow().as_ref().map(|f| f[self.draws - 1])) {
                    return x;
                }
                pcs_claim::element_of(bytes)
            })
            .collect()
    }
}

/// The prover's side: sends scalars and roots and draws challenges.
#[derive(Clone)]
pub struct ProverChain {
    chain: Chain,
    stream: Vec<F192>,
}

impl ProverChain {
    /// The chain from its seed ([`evm_link::chain::chain_seed`] of the label).
    pub fn new(seed: [u8; STATE_BYTES]) -> Self {
        Self {
            chain: Chain::new(seed),
            stream: Vec::new(),
        }
    }

    pub fn send(&mut self, x: F192) {
        self.chain.pending.extend(pcs_claim::element_bytes(x));
        self.stream.push(x);
    }

    pub fn send_root(&mut self, root: &Root) {
        self.chain.pending.extend(root);
        self.stream.extend(root_halves(root));
    }

    pub fn sample(&mut self) -> F192 {
        self.chain.sample_wide(1)[0]
    }

    /// `count` challenges of one step (at most [`WIDE_MAX`]).
    pub fn sample_wide(&mut self, count: usize) -> Vec<F192> {
        self.chain.sample_wide(count)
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
    /// The chain from its seed, on a proof.
    pub fn new(seed: [u8; STATE_BYTES], proof: &'a Proof) -> Self {
        Self {
            chain: Chain::new(seed),
            stream: &proof.stream,
        }
    }

    fn take(&mut self) -> Result<F192, TranscriptError> {
        let (&x, rest) = self.stream.split_first().ok_or(TranscriptError::Exhausted)?;
        self.stream = rest;
        Ok(x)
    }

    pub fn next(&mut self) -> Result<F192, TranscriptError> {
        let x = self.take()?;
        self.chain.pending.extend(pcs_claim::element_bytes(x));
        Ok(x)
    }

    pub fn next_root(&mut self) -> Result<[F192; 2], TranscriptError> {
        let scalars = [self.take()?, self.take()?];
        self.chain.pending.extend(halves_root(&scalars)?);
        Ok(scalars)
    }

    pub fn sample(&mut self) -> F192 {
        self.chain.sample_wide(1)[0]
    }

    pub fn sample_wide(&mut self, count: usize) -> Vec<F192> {
        self.chain.sample_wide(count)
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
    use evm_link::chain::{chain_rate, chain_seed, challenge_bytes, state_of};

    /// Both sides agree, and a step hashes the state and the stream's bytes as they are: a root's 40, a scalar's 24;
    /// a wide draw's second challenge is the rate's bytes `40 .. 64`.
    #[test]
    fn roots_round_trip_and_sides_agree() {
        let root: Root = std::array::from_fn(|i| (7 * i + 3) as u8);
        assert_eq!(halves_root(&root_halves(&root)), Ok(root));
        let seed = chain_seed(&[b"label"]);
        let x = F192::new(1, 2, 3);
        let mut p = ProverChain::new(seed);
        p.send_root(&root);
        let a = p.sample();
        p.send(x);
        let [b, c] = p.sample_wide(2)[..] else { unreachable!() };
        let proof = p.into_proof();
        let mut v = VerifierChain::new(seed, &proof);
        assert_eq!(v.next_root(), Ok(root_halves(&root)));
        assert_eq!(v.sample(), a);
        assert_eq!(v.next(), Ok(x));
        assert_eq!(v.sample_wide(2), vec![b, c]);
        assert_eq!(v.finish(), Ok(()));

        let first = chain_rate(&[&seed, &root]);
        assert_eq!(a, pcs_claim::element_of(&challenge_bytes(&first, 0)));
        let second = chain_rate(&[&state_of(&first), &pcs_claim::element_bytes(x)]);
        assert_eq!(b, pcs_claim::element_of(&second[16..40].try_into().unwrap()));
        assert_eq!(c, pcs_claim::element_of(&second[40..64].try_into().unwrap()));
    }
}
