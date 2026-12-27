// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A sumcheck π2 (`docs/pi2z.md`; `docs/pareto.md` §2, p4): π2's circuit (`crate::circuit`, D8t's or S32's rows)
//! proved by a multilinear PIOP, no quotient: `W` and a helper `H` (the linear copy argument's fractions) committed,
//! every row's formulas and the copy argument checked by one sumcheck, three claims (`W`, the setup's `σ`, `H`). Its
//! verifier runs after `pi2::verifier::reduce`'s `α, γ`, so `pi2::contract` compiles it.
//!
//! - [`verifier`]: the verifier after `α, γ`, generic over the scalar;
//! - [`prover`]: the setup (`σ`'s table committed), the prover, the claims and their openings.

pub mod prover;
pub mod verifier;

/// Whether the pipeline proves π2 with the sumcheck π2: `PI2_PIOP=sumcheck` (else the quotient π2, `crate::pi2`).
pub fn from_env() -> bool {
    std::env::var("PI2_PIOP").is_ok_and(|v| v == "sumcheck")
}
