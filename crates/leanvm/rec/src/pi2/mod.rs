// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π2's PIOP (docs/recursion.md R3; `docs/recursion.md`): the virtual-push copy argument on the Cantor subspace, one
//! quotient identity at `t`, three point claims on three stacks (`W`, the setup, `Q`), for rows of `2^r` positions (D8t:
//! `r = 3`; the tests' synthetic circuits: `r = 4`); the linear copy argument (`docs/recursion.md`).
//!
//! - [`circuit`]: the circuit as the PIOP sees it (pairs, formulas, `σ`, `κ`, the public side);
//! - [`adapt`]: the circuit compiler's interface (`crate::circuit::spec`) as that circuit;
//! - [`synth`]: synthetic circuits and their witnesses, for the tests;
//! - [`prover`]: the prover, its tables committed and opened with leanPCS (`pcs_claim::lean_pcs`);
//! - [`verifier`]: the verifier, generic over the scalar;
//! - [`contract`]: the verifier compiled to EVM, the claims it checks declared (π1's three, then π2's three), its gas;

pub mod adapt;
pub mod circuit;
pub mod contract;
pub mod one_setup;
pub mod prover;
pub mod synth;
pub mod verifier;
