// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 179bd99f, crates/verifier/src/transcript.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! The circuit implements the duplex transcript with Keccak-f calls and represents the proof words as free cells.

use crate::builder::{Val, Word, bits, keccak_f};
use crate::class::{assert_eq_if, mux};
use crate::multilinear::poly_eval;
use leanvm_verifier::keccak::STATE_LANES;
use leanvm_verifier::{E, RATE_SCALARS, VerifierError};

const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;

/// A digest as its four words.
pub type Digest = [Word; 4];

/// A value that a switched step returns, and its selection `sel ? self : keep`.
pub trait Mux {
    fn mux(self, sel: Val, keep: Self) -> Self;
}

impl Mux for () {
    fn mux(self, _: Val, (): Self) -> Self {}
}

impl Mux for Val {
    fn mux(self, sel: Val, keep: Self) -> Self {
        mux(sel, self, keep)
    }
}

impl<T: Mux> Mux for Vec<T> {
    fn mux(self, sel: Val, keep: Self) -> Self {
        assert_eq!(self.len(), keep.len());
        self.into_iter().zip(keep).map(|(on, off)| on.mux(sel, off)).collect()
    }
}

/// Three words of `K` share one selection in `E`.
impl<const N: usize> Mux for [Word; N] {
    fn mux(self, sel: Val, keep: Self) -> Self {
        let zero = Word::constant(0);
        let words: Vec<Word> = (self.chunks(3).zip(keep.chunks(3)))
            .flat_map(|(on, off)| {
                let limbs = |words: &[Word]| Val::from_limbs([0, 1, 2].map(|i| words.get(i).copied().unwrap_or(zero)));
                mux(sel, limbs(on), limbs(off)).limbs().into_iter().take(on.len())
            })
            .collect();
        words.try_into().expect("N words")
    }
}

impl<A: Mux, B: Mux> Mux for (A, B) {
    fn mux(self, sel: Val, keep: Self) -> Self {
        (self.0.mux(sel, keep.0), self.1.mux(sel, keep.1))
    }
}

impl<A: Mux, B: Mux, C: Mux> Mux for (A, B, C) {
    fn mux(self, sel: Val, keep: Self) -> Self {
        (
            self.0.mux(sel, keep.0),
            self.1.mux(sel, keep.1),
            self.2.mux(sel, keep.2),
        )
    }
}

/// Before each permutation the sponge writes pending scalar `i` over lanes `4i..4i+4`, zeroes the unused rate lanes
/// and keeps the capacity.
#[derive(Clone)]
struct Sponge {
    state: [Word; STATE_LANES],
    pending: Vec<(Val, u64)>,
    /// The next [`Self::sample`] returns the challenge from this grind.
    ground: Option<Val>,
}

impl Sponge {
    /// One permutation of the IV and the public input, from the zero state.
    fn new(fiat_shamir_iv: [u8; 32], public_input: Digest) -> Self {
        let mut state = [Word::constant(0); STATE_LANES];
        for (lane, bytes) in state.iter_mut().zip(fiat_shamir_iv.as_chunks::<8>().0) {
            *lane = Word::constant(u64::from_le_bytes(*bytes));
        }
        state[4..8].copy_from_slice(&public_input);
        Self {
            state: keccak_f(state),
            pending: Vec::with_capacity(RATE_SCALARS),
            ground: None,
        }
    }

    fn duplex(&mut self) {
        let mut input = self.state;
        input[..4 * RATE_SCALARS].fill(Word::constant(0));
        for (lanes, (value, tag)) in input.chunks_mut(4).zip(self.pending.drain(..)) {
            let [c0, c1, c2] = value.limbs();
            lanes.copy_from_slice(&[c0, c1, c2, Word::constant(tag)]);
        }
        self.state = keccak_f(input);
    }

    fn absorb(&mut self, value: Val, tag: u64) {
        assert!(self.ground.is_none(), "a grind is followed by a challenge");
        if self.pending.len() == RATE_SCALARS {
            self.duplex();
        }
        self.pending.push((value, tag));
    }

    fn observe(&mut self, value: Val) {
        self.absorb(value, DS_OBSERVE);
    }

    fn sample(&mut self) -> Val {
        self.ground.take().unwrap_or_else(|| {
            self.duplex();
            self.challenge()
        })
    }

    /// `(lane_0 + lane_3, lane_1 + lane_3, lane_2)`, one gate.
    fn challenge(&self) -> Val {
        let [s0, s1, s2, s3] = [0, 1, 2, 3].map(|lane| self.state[lane]);
        Val::from_limbs([s0, s1, s2]) + Val::from_limbs([s3, s3, Word::constant(0)])
    }

    /// Absorbs a grinding nonce, retains the challenge and returns the fourth lane of the permutation output.
    fn absorb_nonce(&mut self, nonce: Val) -> Word {
        self.absorb(nonce, DS_POW_NONCE);
        self.duplex();
        self.ground = Some(self.challenge());
        self.state[3]
    }
}

/// The sponge of a switched step selects each lane, each pending value and the retained challenge. Both branches
/// must leave the pending tags and the retained grind the same.
impl Mux for Sponge {
    fn mux(self, sel: Val, keep: Self) -> Self {
        let tags = |sponge: &Self| sponge.pending.iter().map(|&(_, tag)| tag).collect::<Vec<_>>();
        assert_eq!(tags(&self), tags(&keep), "a switched step keeps the pending tags");
        assert_eq!(
            self.ground.is_some(),
            keep.ground.is_some(),
            "a switched step keeps the grind"
        );
        let pending = (self.pending.iter().zip(&keep.pending))
            .map(|(&(on, tag), &(off, _))| (mux(sel, on, off), tag))
            .collect();
        Self {
            state: self.state.mux(sel, keep.state),
            pending,
            ground: self.ground.zip(keep.ground).map(|(on, off)| mux(sel, on, off)),
        }
    }
}

/// The proof's bytes between the two cursors, and the sponge. A read past the bytes gives zeros, and
/// [`Self::finish`] reports it, so that a circuit is built from an empty proof too. Inside an inactive switched step a
/// read gives zeros and takes no byte.
pub struct Transcript<'a> {
    proof: &'a [u8],
    error: Option<VerifierError>,
    reads: bool,
    sponge: Sponge,
}

impl<'a> Transcript<'a> {
    pub fn new(proof: &'a [u8], fiat_shamir_iv: [u8; 32], public_input: Digest) -> Self {
        Self {
            proof,
            error: None,
            reads: true,
            sponge: Sponge::new(fiat_shamir_iv, public_input),
        }
    }

    /// Records the first error, which [`Self::finish`] reports.
    pub fn reject(&mut self, error: VerifierError) {
        self.error.get_or_insert(error);
    }

    /// Whether a read takes proof bytes, false inside an inactive switched step.
    pub fn reads(&self) -> bool {
        self.reads
    }

    /// Runs `step` where `sel` is one and keeps `keep` and the sponge where it is zero: the step records its cells and
    /// calls on both branches, its reads take bytes only where the hint of `sel` is one, and its output and the whole
    /// sponge are `mux(sel, new, old)`. A constant selector records the step alone or nothing.
    pub fn switched<T: Mux>(&mut self, sel: Val, keep: T, step: impl FnOnce(&mut Self) -> T) -> T {
        match sel {
            _ if sel == Val::ONE => return step(self),
            _ if sel == Val::ZERO => return keep,
            _ => {}
        }
        let (sponge, reads) = (self.sponge.clone(), self.reads);
        self.reads &= sel.value() == E::ONE;
        let output = step(self);
        self.reads = reads;
        self.sponge = self.sponge.clone().mux(sel, sponge);
        output.mux(sel, keep)
    }

    pub fn sample(&mut self) -> Val {
        self.sponge.sample()
    }

    pub fn samples(&mut self, count: usize) -> Vec<Val> {
        (0..count).map(|_| self.sample()).collect()
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        match self.proof.split_first_chunk() {
            _ if !self.reads => [0; N],
            Some((bytes, rest)) => {
                self.proof = rest;
                *bytes
            }
            None => {
                self.reject(VerifierError::ProofExhausted);
                [0; N]
            }
        }
    }

    fn word(&mut self) -> Word {
        Word::free(u64::from_le_bytes(self.bytes()))
    }

    /// The last `n` bytes left, for the back cursor. They are not absorbed.
    pub fn back(&mut self, n: usize) -> Vec<u8> {
        match self.proof.len().checked_sub(n) {
            _ if !self.reads => vec![0; n],
            Some(at) => {
                let (rest, token) = self.proof.split_at(at);
                self.proof = rest;
                token.to_vec()
            }
            None => {
                self.reject(VerifierError::ProofExhausted);
                vec![0; n]
            }
        }
    }

    fn next(&mut self) -> Val {
        Val::from_limbs([(); 3].map(|()| self.word()))
    }

    /// A digest, its four words, observed as its two halves.
    pub fn next_digest(&mut self) -> Digest {
        let digest: Digest = [(); 4].map(|()| self.word());
        let zero = Word::constant(0);
        for half in [[digest[0], digest[1], zero], [digest[2], digest[3], zero]] {
            self.sponge.observe(Val::from_limbs(half));
        }
        digest
    }

    pub fn next_scalar(&mut self) -> Val {
        let value = self.next();
        self.sponge.observe(value);
        value
    }

    pub fn next_scalars(&mut self, count: usize) -> Vec<Val> {
        (0..count).map(|_| self.next_scalar()).collect()
    }

    /// [`Self::next_scalar`], or `padding` in the same cells inside an inactive switched step.
    pub fn next_scalar_or(&mut self, padding: E) -> Val {
        let value = if self.reads { self.next() } else { Val::free(padding) };
        self.sponge.observe(value);
        value
    }

    /// The nonce is absorbed with its own tag, and the permutation that draws the next challenge must leave its fourth
    /// lane with the low `bits` bits zero. A grind of zero bits is nothing.
    pub fn grind_check(&mut self, grinding_bits: u32) {
        if grinding_bits == 0 {
            return;
        }
        let nonce = self.next();
        let pow = self.sponge.absorb_nonce(nonce);
        bits(pow, grinding_bits as usize);
    }

    /// [`Self::grind_check`] where `sel` is one. Where it is zero the nonce is free, since no nonce can be shown to
    /// exist for a sponge of an inactive step.
    pub fn grind_check_if(&mut self, sel: Val, grinding_bits: u32) {
        if sel == Val::ONE || grinding_bits == 0 {
            return self.grind_check(grinding_bits);
        }
        let nonce = self.next();
        let pow = self.sponge.absorb_nonce(nonce);
        for bit in &bits(pow, 0)[..grinding_bits as usize] {
            assert_eq_if(sel, *bit, Val::ZERO);
        }
    }

    /// The proof supplies the coefficients `c0, c2, c3, ...` when `q(0) + q(1) = claim`. With an equality factor `r`
    /// it supplies `c1, c2, ...` and `(1 + r) q(0) + r q(1) = claim` fixes `c0`.
    pub fn sumcheck_round_poly(&mut self, count: usize, claim: Val, eq_factor: Option<Val>) -> Vec<Val> {
        match eq_factor {
            None => {
                let constant = self.next_scalar();
                let tail = self.next_scalars(count - 2);
                [vec![constant, claim + tail.iter().sum()], tail].concat()
            }
            Some(eq_factor) => {
                let tail = self.next_scalars(count - 1);
                [vec![claim + eq_factor * tail.iter().sum()], tail].concat()
            }
        }
    }

    /// Accepts when the two cursors meet without an exhausted read or another error.
    pub fn finish(self) -> Result<(), VerifierError> {
        self.error.map_or(Ok(()), Err)?;
        leanvm_verifier::require(self.proof.is_empty(), VerifierError::ProofNotConsumed)
    }
}

pub fn sumcheck(
    transcript: &mut Transcript,
    mut claim: Val,
    count: usize,
    equalities: &[Option<Val>],
) -> (Vec<Val>, Val) {
    let mut point = Vec::with_capacity(equalities.len());
    for &equality in equalities {
        let message = transcript.sumcheck_round_poly(count, claim, equality);
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(&message, challenge);
    }
    (point, claim)
}

/// The sumcheck of [`sumcheck`] with a selector for each round. An inactive round gives the challenge zero and keeps
/// the claim.
pub fn switched_sumcheck(
    transcript: &mut Transcript,
    mut claim: Val,
    count: usize,
    rounds: &[(Val, Option<Val>)],
) -> (Vec<Val>, Val) {
    let mut point = Vec::with_capacity(rounds.len());
    for &(sel, equality) in rounds {
        let challenge;
        (challenge, claim) = transcript.switched(sel, (Val::ZERO, claim), |t| {
            let message = t.sumcheck_round_poly(count, claim, equality);
            let challenge = t.sample();
            (challenge, poly_eval(&message, challenge))
        });
        point.push(challenge);
    }
    (point, claim)
}
