// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6, crates/flock/src/membership.rs (`Scalar`, `Channel`, `VerifyError`); moved
// here from the earlier membership protocol's `protocol.rs`, unchanged. MIT OR Apache-2.0; see AGENTS.md.
//! What the verifier ([`crate::v5z::verifier::reduce`]) computes with and reads from: its scalar ([`Scalar`]: the
//! field, or a recorder of its operations, which is how the EVM contract is written), its channel ([`Channel`], and
//! [`Stream`], the proof as the field verifier reads it), its errors, and the field facts it uses (`inverse`,
//! [`extension`]).

use std::ops::{Add, Mul};

use primitives::field::F192;

use crate::circuit::PUBLIC_WORDS;
use crate::statement::Statement;
use crate::transcript::{TranscriptError, VerifierChain};

/// Why the reduction rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    Transcript(TranscriptError),
    /// A denominator of the claims is zero.
    Degenerate,
    /// A circuit size the layouts do not support (`crate::v5z::Variant::supported`).
    Shape,
    /// The proof frame's `piop_key` is not empty: the key's bytes after the address are not all zero (the EIP draft's
    /// empty `piop_key`, 12 zero bytes; `crate::statement::KEY_BYTES`).
    Key,
}

/// What the verifier computes with: the field, or a recorder of its operations, which is how the EVM contract is
/// written (`crates/membership/evm`).
pub trait Scalar: Copy + Add<Output = Self> + Mul<Output = Self> {
    fn constant(value: F192) -> Self;
    /// `self^(2^64)`.
    fn frobenius(self) -> Self;
    /// A recorder answers yes, and records that the verifier requires it.
    fn is_nonzero(self) -> bool;
}

impl Scalar for F192 {
    fn constant(value: F192) -> Self {
        value
    }

    fn frobenius(self) -> Self {
        F192::frobenius(self)
    }

    fn is_nonzero(self) -> bool {
        self != F192::ZERO
    }
}

/// Where the verifier reads the statement and the proof, and draws its challenges.
pub trait Channel<S> {
    /// The statement's five `K`-words ([`Statement::words`]): the message's.
    fn statement(&mut self) -> [S; PUBLIC_WORDS];
    /// A commitment's root, as the two scalars it rides the proof as.
    fn next_root(&mut self) -> Result<[S; 2], TranscriptError>;
    fn next(&mut self) -> Result<S, TranscriptError>;
    fn sample(&mut self) -> S;
    /// `count` challenges of one chain step (`crate::transcript::WIDE_MAX` at most); the first is [`Channel::sample`]'s.
    fn sample_wide(&mut self, count: usize) -> Vec<S>;
    /// Nothing is left unread.
    fn finish(&mut self) -> Result<(), TranscriptError>;
}

/// The proof as the field verifier reads it.
pub struct Stream<'a> {
    pub chain: VerifierChain<'a>,
    pub statement: Statement,
}

impl Channel<F192> for Stream<'_> {
    fn statement(&mut self) -> [F192; PUBLIC_WORDS] {
        self.statement.words().map(F192::from)
    }

    fn next_root(&mut self) -> Result<[F192; 2], TranscriptError> {
        self.chain.next_root()
    }

    fn next(&mut self) -> Result<F192, TranscriptError> {
        self.chain.next()
    }

    fn sample(&mut self) -> F192 {
        self.chain.sample()
    }

    fn sample_wide(&mut self, count: usize) -> Vec<F192> {
        self.chain.sample_wide(count)
    }

    fn finish(&mut self) -> Result<(), TranscriptError> {
        self.chain.finish()
    }
}

/// `x^-1` for a nonzero `x`, by its norm to `GF(2^64)`: `m = x^(2^64) x^(2^128)` makes `x m` the norm, whose
/// inverse is its power `2^64 - 2`, reached through the powers `2^k - 1`.
pub(crate) fn inverse<S: Scalar>(x: S) -> S {
    let m = x.frobenius() * x.frobenius().frobenius();
    let norm = x * m;
    let (mut ones, mut k) = (norm, 1);
    for bit in (0..5).rev() {
        let mut shifted = ones;
        for _ in 0..k {
            shifted = shifted * shifted;
        }
        (ones, k) = (shifted * ones, 2 * k);
        if (63 >> bit) & 1 == 1 {
            (ones, k) = (ones * ones * norm, k + 1);
        }
    }
    debug_assert_eq!(k, 63);
    m * (ones * ones)
}

/// The two coordinates of the extension over the base field, and the scale of their weights `(1, Y, Y^2, Y^3)`
/// (`crates/leanvm/rec_2`'s π2 reads its quotient table's limbs with them).
pub fn extension() -> ([F192; 2], F192) {
    let (y, y2) = (F192::Y, F192::Y * F192::Y);
    let (d0, d1) = (F192::ONE + y, F192::ONE + y2);
    ([y * d0.inv(), y2 * d1.inv()], (d0 * d1).inv())
}

#[cfg(test)]
mod tests {
    use rand::{Rng as _, SeedableRng as _, rngs::StdRng};

    use super::*;

    /// [`inverse`] is the field's inverse.
    #[test]
    fn inverse_is_the_fields() {
        let mut rng = StdRng::seed_from_u64(0x1A5);
        for _ in 0..100 {
            let x: F192 = rng.random::<F192>();
            if x != F192::ZERO {
                assert_eq!(inverse(x), x.inv());
            }
        }
    }
}
