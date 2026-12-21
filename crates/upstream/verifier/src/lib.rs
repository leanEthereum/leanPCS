//! leanVM's portable verifier: what leanPCS reads of it, its field, transcript and WHIR opening. Single threaded, std
//! only, plain integer arithmetic. (Upstream it verifies leanVM's execution proofs; that part is removed here.)
//!
//! Kept close enough to the Lean transcription (`formal/Spec/Verifier/`, a file per file of this crate, its constants
//! in `formal/Spec/Verifier/Parameters.lean`) to read side by side: the same functions, in the same order, with the
//! same constants.

#![forbid(unsafe_code)]

mod field;
mod hash;
mod multilinear;
mod transcript;
mod whir;

pub use field::{E, K, clmul};
pub use transcript::{RATE_SCALARS, Read, SECURITY_BITS};
pub use whir::{
    INITIAL_FOLDING_FACTOR, MAX_LOG_INV_RATE, MAX_STACKED_LOG, MIN_LOG_INV_RATE, MIN_STACKED_LOG, QUERY_GRINDING_BITS,
    RESIDUAL_MAX_LOG, RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR,
    SUBSEQUENT_FOLDING_FACTOR, whir_queries,
};

pub use hash::Digest;
pub use whir::{Ladder, WhirConfig, derive_config};

// What leanPCS reads of the protocol.
pub use hash::{RATE, STATE_LANES, keccak_f, keccak_hash};
pub use multilinear::eq_eval;
pub use transcript::Transcript;
pub use whir::{Tree, verify_whir};

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    MultilinearSize,
    ProofExhausted,
    GrindingNonce,
    MerkleRootMismatch,
    ProofNotConsumed,
    WhirShape,
    QueryCountLadder,
    WhirFinalQuery,
    WhirTerminal,
    WhirNoTerminalLevel,
}

impl std::fmt::Display for VerifierError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let message = match self {
            Self::MultilinearSize => "multilinear table has the wrong size",
            Self::ProofExhausted => "proof too short",
            Self::GrindingNonce => "invalid grinding nonce",
            Self::MerkleRootMismatch => "Merkle root mismatch",
            Self::ProofNotConsumed => "proof longer than the protocol reads",
            Self::WhirShape => "invalid WHIR shape",
            Self::QueryCountLadder => "tabulated query count does not match the ladder",
            Self::WhirFinalQuery => "WHIR final query does not match the final polynomial",
            Self::WhirTerminal => "WHIR terminal check failed",
            Self::WhirNoTerminalLevel => "WHIR verification ended without a terminal level",
        };
        f.write_str(message)
    }
}

impl std::error::Error for VerifierError {}

/// `Ok` if `condition` holds, or else `error`.
pub fn require(condition: bool, error: VerifierError) -> Result<(), VerifierError> {
    if condition { Ok(()) } else { Err(error) }
}

/// The stacked opening's batching is accounted for up to this many claims (the WHIR table's search, `pcs`'s stacked
/// openings).
pub const MAX_STACKED_CLAIMS: usize = 512;
