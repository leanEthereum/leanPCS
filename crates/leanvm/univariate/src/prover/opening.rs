// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! What the block's openings prove, for the univariate PIOP's commitments: each stack is the EIP draft's committed
//! polynomial (`crates/pcs_claim`, `docs/PCS_CLAIM.md`): the multilinear in the stack's `vars` variables of its
//! `2^vars` words (the zero tail past its blocks included), committed as `(root, ood)` and claimed at one point a
//! claim (SPEC.md §8), each claim opened by one opening of leanPCS (`pcs_claim::lean_pcs`: leanVM `10a632c8`'s WHIR at
//! rate `1/2` with SHAKE256-320 trees, every verifier message at `2^-160`, `64` lanes at its first fold).
//!
//! The stack's words are its leading whole lanes, the rest zero: the commitment encodes those lanes alone, and is the
//! whole stack's ([`pcs_claim::lean_pcs::commit_leading`]); it holds the words.

use pcs_claim::lean_pcs::{self, PcsClaim};
pub use pcs_claim::lean_pcs::{Committed, LOG_INV_RATE, Proof};
pub use pcs_claim::LANE_FOLD;
use primitives::field::{F64, F192};

/// Commit to a stack of whole lanes in `vars` variables (`words.len()` a multiple of `2^(vars - 6)`), the words moved
/// in. With `keep_codeword`, the codeword is kept too (`2^LOG_INV_RATE` words per word of the stack), from which the
/// openings read the rows their queries open instead of encoding them again. The root, the out-of-domain answer and
/// the proofs are the same either way.
pub fn commit(words: Vec<F64>, vars: usize, keep_codeword: bool) -> Committed {
    lean_pcs::commit_leading(words, vars, keep_codeword)
}

/// The claim `stack(point) = value` on `committed`.
pub fn claim(committed: &Committed, point: &[F192], value: F192) -> PcsClaim {
    committed.claim(point.to_vec(), value)
}

/// Prove `stack(point) = value` (one opening of the claim), the commitment kept for other openings.
pub fn open(committed: &Committed, point: &[F192], value: F192) -> Proof {
    lean_pcs::open(committed, &claim(committed, point, value))
}

/// [`open`], the commitment taken: its words, codeword and tree freed as the opening is done with them.
pub fn open_owned(committed: Committed, point: &[F192], value: F192) -> Proof {
    let claim = claim(&committed, point, value);
    lean_pcs::open_owned(committed, &claim)
}

/// Check an opening of `claim`: leanPCS's verifier (`pcs_claim::lean_pcs::verify_claim`).
pub fn verify(claim: &PcsClaim, proof: &[u8]) -> Result<(), leanvm_verifier::VerifierError> {
    lean_pcs::verify_claim(claim, proof)
}
