// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Membership **v5z** (`docs/membership/V5Z.md`): the membership statement on the half domain
//! (`docs/membership/V5.md`), statistically zero knowledge with **plain** WHIR openings, by what is committed: the
//! witness table `W` in the masked layout (`docs/ZK_PLAIN_WHIR.md` §2, [`pcs_claim::mask`]) and the quotient table
//! `T` in the kernel layout with partner lanes (§9 there), and random padding rows. The crate's one membership
//! protocol.
//!
//! - [`circuit`]: the circuit relabelled on the half domain, its padding rows, the pins, `Z_{R'}`, and the pole
//!   condition ([`circuit::pole_condition_holds`], [`crate::half::peel`]).
//! - [`index`]: what is precomputed once a circuit (the wiring `σ_u, σ_v`, its commitment, `σ` on the quotient's
//!   coset, the coefficients the `b` correction adds, `Z'/Z_{P'}` on the coset).
//! - [`layout`]: `W`'s masked layout and `T`'s kernel layout, their masks drawn from a CSPRNG.
//! - [`prover`]: the prover; [`verifier`]: the reduction to three claims ([`verifier::reduce`], generic in its
//!   scalar), the claims and their openings.
//!
//! **Notation.** `m = log_rows + 2`, `n = 2^m` cells, `n' = n/2`, `T' = span(β_0 .. β_{m-2})` (`n'` points),
//! `R' = span(β_1 .. β_{m-2})` (the rows), `γ = β_{m-1}`, `Z' = w_{m-1}` vanishing on `T'`. Row `r` (point
//! `y = point(2r)`) has cells `X, Y, C, V = ũ(y), ṽ(y), ũ(y + 1), ṽ(y + 1)`; the gate is `V = Y + C + X C`.
//!
//! **The identity** (`V5Z.md` §2), `D_u = (α + y)(α + σ_u)`, `D_v = (α + y + γ)(α + σ_v)`:
//!
//!   `Z' q = h D_u D_v + ũ (y + σ_u) D_v + ṽ (y + γ + σ_v) D_u + Y^3 [(Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G]`,
//!
//! `Σ_{T'} h = 0`, `G(y) = ṽ(y) + ṽ(y + 1) + ũ(y + 1) + ũ(y) ũ(y + 1)`, `Z_{R'+1}(y) = Z_{R'}(y + 1)`.

pub mod circuit;
pub mod index;
pub mod layout;
pub mod prover;
#[cfg(test)]
mod tests;
pub mod verifier;

/// The transcript's name, the label's first bytes ([`verifier::label`]).
pub const NAME: &[u8] = b"membership-v5z";

/// The fewest rows: the wiring table (`m` variables) must have the `2^16` words leanPCS commits.
pub const MIN_LOG_ROWS: usize = 14;

/// The most rows: `T` (`m + 4` variables) at `2^28` words, the largest the prover is measured at (leanPCS goes to
/// `2^32`).
pub const MAX_LOG_ROWS: usize = 22;

/// Whether v5z's tables support a circuit of `2^log_rows` rows.
pub fn supported(log_rows: usize) -> bool {
    (MIN_LOG_ROWS..=MAX_LOG_ROWS).contains(&log_rows)
}

/// The variables of the three tables for `2^log_rows` rows: `W` (masked, `m + 2`), the index (`m`), `T` (`m + 4`).
pub fn table_vars(log_rows: usize) -> [usize; 3] {
    let m = log_rows + 2;
    [m + 2, m, m + 4]
}
