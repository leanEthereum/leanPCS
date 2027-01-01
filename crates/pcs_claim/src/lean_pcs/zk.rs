//! The zero-knowledge layout of leanPCS: data of `2^(n-2)` words inside a committed table of `2^n` words whose other
//! words are uniform in `K`.
//!
//! The table has `64` lanes of `2^(n-6)` cells. The data lies in the lanes of even index, in the half of their cells
//! whose top bit is one. A claim on the data at a point `p` is the claim on the table at [`point`]`(p)`, and its
//! opening is an ordinary opening: [`::lean_pcs::verify`] checks it.
//!
//! An opening made in this layout hides the data beyond the claim's value from an honest verifier if `p` [`hides`] and
//! no fold challenge of level 0 lies in `K` ([`good_opening`]). The prover gives no opening otherwise.

use ::lean_pcs::{LeanPcsClaim as PcsClaim, MAX_VARIABLES, claim_seed, config, verify_with};
use leanvm_verifier::{E, INITIAL_FOLDING_FACTOR, Transcript, VerifierError};
use primitives::field::F64;
use rand::{CryptoRng, Rng};

/// The least number of variables `n` of a table in the layout.
pub const MIN_VARIABLES: usize = 18;

/// Whether `x` lies in `K`.
fn in_k(x: E) -> bool {
    x.c1 == 0 && x.c2 == 0
}

/// The index in a table of `2^n` words of word `j` of the data: cell `x + 2^(n-7)` of lane `2 u`, for
/// `j = x + 2^(n-7) u` with `x < 2^(n-7)`.
pub fn data_index(n: usize, j: usize) -> usize {
    let half = 1 << (n - INITIAL_FOLDING_FACTOR - 1);
    (j % half + half) + ((2 * (j / half)) << (n - INITIAL_FOLDING_FACTOR))
}

/// The point of the table at which it takes the value of the data at `p`: `p` with the coordinate one at the top
/// cell bit and the coordinate zero at the first lane bit, before its last five coordinates.
pub fn point(p: &[E]) -> Vec<E> {
    let cells = p.len() - (INITIAL_FOLDING_FACTOR - 1);
    [&p[..cells], &[E::ONE, E::ZERO], &p[cells..]].concat()
}

/// Whether an opening at the data point `p` hides the data: two of the cell coordinates of `p`, all but its last
/// five, are outside `K`.
pub fn hides(p: &[E]) -> bool {
    let cells = p.len().saturating_sub(INITIAL_FOLDING_FACTOR - 1);
    p[..cells].iter().filter(|&&x| !in_k(x)).count() >= 2
}

/// Whether no fold challenge of level 0 of an opening lies in `K`.
///
/// # Errors
///
/// Returns the error of the first check of the opening that fails.
pub fn good_opening(claim: &PcsClaim, proof: &[u8]) -> Result<bool, VerifierError> {
    let config = config(claim.n()).ok_or(VerifierError::WhirShape)?;
    verify_with(claim, &config, proof)?;
    let [iv, public_input] = claim_seed(claim);
    let mut transcript = Transcript::new(proof, iv, public_input, false);
    let mut folds = Vec::with_capacity(INITIAL_FOLDING_FACTOR);
    for _ in 0..INITIAL_FOLDING_FACTOR {
        transcript.next_scalars(2)?;
        transcript.grind_check(config.fold_grinding_bits[0])?;
        folds.push(transcript.sample());
    }
    Ok(!folds[..INITIAL_FOLDING_FACTOR].iter().copied().any(in_k))
}

/// A commitment in the zero-knowledge layout, and the prover's state for [`open`].
pub struct Committed(::lean_pcs::Committed);

impl Committed {
    /// Returns the public commitment.
    pub fn commitment(&self) -> ::lean_pcs::Commitment {
        self.0.commitment()
    }
}

/// Commits to `2^(n-2)` words of data inside a table of `2^n` words, `18 <= n <= 32`, whose other words are drawn
/// from `rng`.
///
/// Use true randomness, fresh for each commitment.
///
/// # Panics
///
/// If the length of the data is not an admitted power of two.
pub fn commit(data: &[F64], rng: &mut impl CryptoRng) -> Committed {
    assert!(data.len().is_power_of_two(), "2^(n-2) words");
    let n = data.len().trailing_zeros() as usize + 2;
    assert!(
        (MIN_VARIABLES..=MAX_VARIABLES).contains(&n),
        "a supported number of words"
    );
    let mut table: Vec<u64> = (0..1usize << n).map(|_| rng.random()).collect();
    for (j, &word) in data.iter().enumerate() {
        table[data_index(n, j)] = word.0;
    }
    Committed(::lean_pcs::commit(table))
}

/// Opens the data at the point `p` of `n - 2` coordinates: the claim on the table at [`point`]`(p)` and its proof.
/// It gives `None`, and the caller commits again, if a fold challenge of level 0 lies in `K`. It gives `None` for a
/// point that does not hide the data ([`hides`]).
///
/// One opening per commitment.
///
/// # Panics
///
/// If `p` does not have `n - 2` coordinates, or a grind finds no nonce below
/// `fiat_shamir_prover::GRIND_TRIES`, which a grind of at most 17 bits does with probability below `2^-300`.
pub fn open(committed: Committed, p: &[E]) -> Option<(PcsClaim, Vec<u8>)> {
    if !hides(p) {
        return None;
    }
    let (claim, proof) = ::lean_pcs::open(committed.0, &point(p));
    let good = good_opening(&claim, &proof).expect("an honest opening verifies");
    good.then_some((claim, proof))
}

/// Commits to the data and opens it at `p`, again until [`open`] gives an opening. `None` for a point that does not
/// hide the data.
///
/// # Panics
///
/// As [`open`], and if the length of the data is not an admitted power of two.
pub fn prove(data: &[F64], p: &[E], rng: &mut impl CryptoRng) -> Option<(PcsClaim, Vec<u8>)> {
    if !hides(p) {
        return None;
    }
    loop {
        if let Some(opening) = open(commit(data, rng), p) {
            return Some(opening);
        }
    }
}

#[cfg(test)]
mod tests;
