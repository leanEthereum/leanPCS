// CREDIT: the pruning idea is scaraven's (https://github.com/scaraven).

//! Proof transport and Fiat-Shamir.
//!
//! A proof is bytes read by two cursors until they meet: 24 bytes a scalar, 8 a word. The front cursor reads every
//! absorbed value, in transcript order. The back cursor reads the Merkle openings from the end, a token at a time
//! ([`Transcript::back`]), which the tree ([`crate::Tree`]) authenticates.

use crate::field::{E, K};
use crate::hash::{Digest, STATE_LANES, keccak_f};
use crate::multilinear::poly_eval;
use crate::{VerifierError, require};

const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;
/// Scalars that wait to be absorbed: four, a scalar taking four rate lanes, its three limbs and a tag.
pub const RATE_SCALARS: usize = 4;

/// A duplex sponge over Keccak-f\[1600\], in overwrite mode. The rate is lanes 0..16 and the capacity lanes 16..25. A
/// permutation writes waiting scalar `i` over lanes `4i..4i+4`, zeroes the rest of the rate and keeps the capacity. A
/// fifth scalar, or a challenge, permutes what waits, and every challenge takes a permutation of its own.
#[derive(Debug)]
pub struct Sponge {
    state: [u64; STATE_LANES],
    pending: [(E, u64); RATE_SCALARS],
    n_pending: usize,
    /// The challenge a grind's permutation drew, which the next [`Self::sample`] returns.
    ground: Option<E>,
}

impl Sponge {
    /// One permutation of the IV and the public input, from the zero state.
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest) -> Self {
        let mut state = [0u64; STATE_LANES];
        state[..4].copy_from_slice(&fiat_shamir_iv.words());
        state[4..8].copy_from_slice(&public_input.words());
        Self {
            state: {
                keccak_f(&mut state);
                state
            },
            pending: [(E::ZERO, 0); RATE_SCALARS],
            n_pending: 0,
            ground: None,
        }
    }

    fn duplex(&mut self) {
        self.state[..4 * RATE_SCALARS].fill(0);
        for (i, &(value, tag)) in self.pending[..self.n_pending].iter().enumerate() {
            self.state[4 * i..4 * i + 4].copy_from_slice(&[value.c0, value.c1, value.c2, tag]);
        }
        keccak_f(&mut self.state);
        self.n_pending = 0;
    }

    fn absorb(&mut self, value: E, tag: u64) {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        self.pending[self.n_pending] = (value, tag);
        self.n_pending += 1;
    }

    pub fn observe(&mut self, value: E) {
        self.absorb(value, DS_OBSERVE);
    }

    pub fn sample(&mut self) -> E {
        self.ground.take().unwrap_or_else(|| {
            self.duplex();
            self.challenge()
        })
    }

    /// The challenge a permutation's output gives: its first two cells as words, `cell_0 + y^2 cell_1`, that is
    /// `sum_(i < 4) lane_i y^i`, whose limbs are `lane_0 + lane_3`, `lane_1 + lane_3` and `lane_2`.
    fn challenge(&self) -> E {
        let s = &self.state;
        E::new(s[0] ^ s[3], s[1] ^ s[3], s[2])
    }

    /// Absorb a grinding nonce and permute: the output gives the next challenge, kept for [`Self::sample`], and its
    /// fourth lane is returned, the proof of work. The challenge stays uniform given that lane.
    fn absorb_nonce(&mut self, nonce: E) -> u64 {
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(self.challenge());
        self.state[3]
    }
}

/// Round-by-round target (bits): every verifier message's error is at most `2^-SECURITY_BITS`. Outside the PCS an
/// error is `N / |E|`, with no list factor as the root's OOD sample binds the commitment to one polynomial: `N < 2^64`
/// (at most the bus fingerprint's `2^mu`, `mu <= MAX_STACKED_LOG`) and `|E| = 2^192`, so no such message grinds.
pub const SECURITY_BITS: u32 = 128;

/// What a walk read of the proof: its scalars.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Read {
    pub scalars: Vec<E>,
}

pub struct Transcript<'a> {
    /// The bytes between the cursors.
    proof: &'a [u8],
    sponge: Sponge,
    read: Read,
    checked: bool, // false for a replay, which walks the proof and checks none of it
}

impl<'a> Transcript<'a> {
    pub fn new(proof: &'a [u8], fiat_shamir_iv: Digest, public_input: Digest, checked: bool) -> Self {
        Self {
            proof,
            sponge: Sponge::new(fiat_shamir_iv, public_input),
            read: Read::default(),
            checked,
        }
    }

    /// Whether the proof's checks run. Every one a replay skips is behind this, and nothing else is but
    /// work only a check reads.
    pub fn checked(&self) -> bool {
        self.checked
    }

    pub fn sample(&mut self) -> E {
        self.sponge.sample()
    }

    pub fn samples(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.sample()).collect()
    }

    fn bytes<const N: usize>(&mut self) -> Result<[u8; N], VerifierError> {
        let (bytes, rest) = self.proof.split_first_chunk().ok_or(VerifierError::ProofExhausted)?;
        self.proof = rest;
        Ok(*bytes)
    }

    fn word(&mut self) -> Result<K, VerifierError> {
        Ok(K(u64::from_le_bytes(self.bytes()?)))
    }

    /// The last `n` bytes left, for the back cursor. They are not absorbed: the caller authenticates them, as a
    /// Merkle opening does against its root.
    pub fn back(&mut self, n: usize) -> Result<&'a [u8], VerifierError> {
        let at = self.proof.len().checked_sub(n).ok_or(VerifierError::ProofExhausted)?;
        let (rest, token) = self.proof.split_at(at);
        self.proof = rest;
        Ok(token)
    }

    fn next(&mut self) -> Result<E, VerifierError> {
        let value = E::new(self.word()?.0, self.word()?.0, self.word()?.0);
        self.read.scalars.push(value);
        Ok(value)
    }

    pub fn next_scalar(&mut self) -> Result<E, VerifierError> {
        let value = self.next()?;
        self.sponge.observe(value);
        Ok(value)
    }

    pub fn next_scalars(&mut self, count: usize) -> Result<Vec<E>, VerifierError> {
        (0..count).map(|_| self.next_scalar()).collect()
    }

    /// The nonce is absorbed with its own tag, and the permutation that draws the next challenge must leave its fourth
    /// lane with the low `bits` bits zero. A grind of zero bits is nothing: no nonce, no permutation.
    pub fn grind_check(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits == 0 {
            return Ok(());
        }
        let nonce = self.next()?;
        let pow = self.sponge.absorb_nonce(nonce);
        if self.checked {
            let mask = 1u64.checked_shl(bits).map_or(u64::MAX, |bit| bit - 1);
            require(pow & mask == 0, VerifierError::GrindingNonce)?;
        }
        Ok(())
    }

    /// returns q(X) := c0 + c1X + c2X^2 + ...
    pub fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        eq_factor: Option<E>,
    ) -> Result<Vec<E>, VerifierError> {
        Ok(match eq_factor {
            // `q(0) + q(1) == claim`. The transcript contains c0, c2, c3 ...
            None => {
                let constant = self.next_scalar()?;
                let tail = self.next_scalars(count - 2)?;
                [vec![constant, claim + tail.iter().sum()], tail].concat()
            }
            // `(1 + r) q(0) + r q(1) == claim`. The transcript contains c1, c2, c3 ... (r := eq_factor)
            Some(eq_factor) => {
                let tail = self.next_scalars(count - 1)?;
                [vec![claim + eq_factor * tail.iter().sum::<E>()], tail].concat()
            }
        })
    }

    /// The cursors meet, nothing of the proof left unread: what the walk read.
    pub fn finish(self) -> Result<Read, VerifierError> {
        require(self.proof.is_empty(), VerifierError::ProofNotConsumed)?;
        Ok(self.read)
    }
}

pub fn sumcheck(
    transcript: &mut Transcript,
    mut claim: E,
    count: usize,
    equalities: &[Option<E>],
) -> Result<(Vec<E>, E), VerifierError> {
    let mut point = Vec::with_capacity(equalities.len());
    for &equality in equalities {
        let message = transcript.sumcheck_round_poly(count, claim, equality)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(&message, challenge);
    }
    Ok((point, claim))
}

