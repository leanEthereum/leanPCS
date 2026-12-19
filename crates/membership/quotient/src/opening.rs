// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The commitments the membership proof's claims are on, and their openings: leanPCS's claims (leanVM `10e6fd15`,
//! `crates/pcs_claim`'s `lean_pcs`, `docs/PCS_CLAIM.md`). A table is committed as the multilinear of its `2^n` words
//! (WHIR at rate `1/2` in a SHAKE256-320 tree), with its out-of-domain answer, which binds the root to one table; a
//! claim is a plain evaluation of that multilinear at a point, one point a claim, each opened by one leanPCS opening.
//!
//! The openings are not zero-knowledge: v5z's zero knowledge comes from what it commits (`docs/membership/V5Z.md`).

pub use pcs_claim::Codeword;
pub use pcs_claim::lean_pcs::{Committed, MAX_VARIABLES, MIN_VARIABLES, PcsClaim, Root};
use primitives::field::{F64, F192};

/// An opening proof: leanPCS's bytes.
pub type Proof = pcs_claim::lean_pcs::Proof;

/// A claim on a committed table: its multilinear takes `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub point: Vec<F192>,
    pub value: F192,
}

/// A commitment as the claims name it: the Merkle root and the out-of-domain answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    pub root: Root,
    pub ood: F192,
}

impl Commitment {
    pub fn of(committed: &Committed) -> Self {
        Self {
            root: committed.root,
            ood: committed.ood,
        }
    }

    /// The PCS claim `claim` on this commitment, of a table in `n` variables.
    pub fn pcs_claim(&self, claim: &Claim) -> PcsClaim {
        PcsClaim {
            n: claim.point.len() as u8,
            root: self.root,
            ood: self.ood,
            point: claim.point.clone(),
            value: claim.value,
        }
    }
}

/// Commit to a table of `2^n` words, keeping its codeword for the openings or not: its trailing zero lanes left out
/// of the words kept and every zero lane out of the encodes (`pcs_claim::commit`: the root, the out-of-domain answer
/// and every opening are the whole table's); [`Committed::words`] are the lanes kept.
pub fn commit(words: Vec<F64>, keep_codeword: bool) -> Committed {
    pcs_claim::lean_pcs::commit(words, keep_codeword)
}

/// [`commit`], the encoding buffer in `scratch`'s allocation when that holds it, left there for the caller's next
/// use (`pcs_claim::commit_in`).
pub fn commit_in(words: Vec<F64>, keep_codeword: bool, scratch: &mut Vec<F64>) -> Committed {
    pcs_claim::lean_pcs::commit_in(words, keep_codeword, scratch)
}

/// [`commit_in`] with each replica encoded in `parts` parts (`pcs_claim::lean_pcs::commit_in_parts`).
pub fn commit_in_parts(words: Vec<F64>, keep_codeword: bool, scratch: &mut Vec<F64>, parts: usize) -> Committed {
    pcs_claim::lean_pcs::commit_in_parts(words, keep_codeword, scratch, parts)
}

/// [`commit`] of fresh words ([`pcs_claim::FreshWords`]: zero but where written), every lane kept, the encoding
/// buffer as [`commit_in`]'s.
pub fn commit_fresh(words: pcs_claim::FreshWords, keep_codeword: bool, scratch: &mut Vec<F64>) -> Committed {
    pcs_claim::lean_pcs::commit_fresh(words, keep_codeword, scratch)
}

/// [`commit_fresh`] with each replica encoded in `parts` parts (`pcs_claim::lean_pcs::commit_fresh_in_parts`).
pub fn commit_fresh_in_parts(
    words: pcs_claim::FreshWords,
    keep_codeword: bool,
    scratch: &mut Vec<F64>,
    parts: usize,
) -> Committed {
    pcs_claim::lean_pcs::commit_fresh_in_parts(words, keep_codeword, scratch, parts)
}

/// The table's multilinear at `point`: of the `2^n` words (`n = point.len()`) whose leading whole lanes are `words`
/// and the rest zero, as [`Committed::words`] holds them.
pub fn evaluate(words: &[F64], point: &[F192]) -> F192 {
    if words.len() == 1 << point.len() {
        pcs_claim::evaluate(words, point)
    } else {
        pcs_claim::evaluate_lanes(words, point)
    }
}

/// Open `claim` on `committed`; a kept codeword serves it, and is freed or kept for another opening. Crate-private: a
/// masked table is opened once, by [`crate::v5z::verifier::open`].
pub(crate) fn open(committed: &Committed, claim: &Claim, codeword: Codeword) -> Proof {
    let claim = Commitment::of(committed).pcs_claim(claim);
    pcs_claim::lean_pcs::open(committed.words(), committed, &claim, codeword)
}

/// [`open`] of the commitment's one claim, the commitment taken: its words and tree are freed as soon as the opening
/// is done with them (`pcs_claim::open_owned`). Crate-private, as [`open`] is.
pub(crate) fn open_once(committed: Committed, claim: &Claim) -> Proof {
    let claim = Commitment::of(&committed).pcs_claim(claim);
    committed.open_once(&claim)
}

/// [`open_once`] of a commitment whose words are given apart (made again for the opening: `W`'s).
pub(crate) fn open_owned(words: Vec<F64>, committed: pcs_claim::lean_pcs::Commitment, claim: &Claim) -> Proof {
    let claim = Commitment {
        root: committed.root,
        ood: committed.ood,
    }
    .pcs_claim(claim);
    pcs_claim::lean_pcs::open_owned(words, committed, &claim)
}

/// Check an opening of `claim` against `commitment`.
pub fn verify(commitment: &Commitment, claim: &Claim, proof: &Proof) -> Result<(), VerifierError> {
    pcs_claim::lean_pcs::verify_claim(&commitment.pcs_claim(claim), proof)
}

/// Why an opening was rejected: `lean_pcs_verifier`'s errors.
pub type VerifierError = leanvm_verifier::VerifierError;
