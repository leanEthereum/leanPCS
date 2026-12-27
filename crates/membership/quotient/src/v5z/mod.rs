// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Membership **v5z** (`docs/membership.md`): the membership statement on the half domain, statistically zero
//! knowledge with **plain** WHIR openings, by what is committed: the witness table `W` in the masked layout
//! ([`pcs_claim::mask`]) and the quotient table `T` in the kernel layout with partner lanes, and random padding rows. The crate's one membership
//! protocol.
//!
//! - [`circuit`]: the circuit relabelled on the half domain, its padding rows, the pins, `Z_{R'}`, and the pole
//!   condition ([`circuit::pole_condition_holds`], [`crate::half::peel`]).
//! - [`index`]: what is precomputed once a circuit (the wiring `σ_u, σ_v`, its commitment, `σ` on the quotient's
//!   coset, the scalars the `b` correction needs, `Z'/Z_{P'}` on the coset).
//! - [`layout`]: `W`'s masked layout and `T`'s kernel layout, their masks drawn from a CSPRNG.
//! - [`prover`]: the prover; [`verifier`]: the reduction to three claims ([`verifier::reduce`], generic in its
//!   scalar), the claims and their openings.
//! - [`Variant`]: v5z, or its plain variant v5p (no zero knowledge), which the ML-DSA-87 benchmark uses.
//!
//! **v5c** (`docs/membership.md`, 2026-12-19): v5z with the copy argument's slot at `y` the cells `ũ(y)`, `ṽ(y + 1)`
//! and the row's cells placed so that the slot at a row's point holds the gate's product `X, C`: the proof reveals
//! `X, C` and `S = V + Y` (three row values instead of four, 24 bytes of calldata fewer), the witness claim at a point
//! of the conic of rank-one points that read `W` through them alone. **v5e** is v5c as the PIOP of a leanPCS proof frame
//! (`docs/frame.md`): its transcript [`NAME`] seeded by the frame's resolved claim ([`verifier::label`]), a
//! SHAKE256-320 chain with a 40-byte state ([`crate::transcript`]). **v5f** is v5e on the SHAKE256-320 statement
//! ([`crate::statement`]: the tree and `y` by `h40`, 40-byte nodes; transcript `membership-v5f`), whose one public
//! value is the frame's message `msg = h40("membership-msg", y ‖ root)`, pinned as five `K`-words. **v5g** is v5f on the
//! PIOPs' one chain (`evm_link::chain`: the stream's bytes as they are, the circuit's IV [`verifier::iv`] in the seed,
//! `t, r` from one step; transcript [`NAME`]) and with the leaf and `y` the two halves of one SHAKE256 of `x`
//! ([`crate::statement::xh`]).
//!
//! **Notation.** `m = log_rows + 2`, `n = 2^m` cells, `n' = n/2`, `T' = span(β_0 .. β_{m-2})` (`n'` points),
//! `R' = span(β_1 .. β_{m-2})` (the rows), `γ = β_{m-1}`, `Z' = w_{m-1}` vanishing on `T'`. Row `r` (point
//! `y = point(2r)`) has cells `X, Y, C, V = ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)`; the gate is `V = Y + C + X C`.
//!
//! **The identity** (`docs/membership.md`, the copy slot shifted), `ṽ⁺(y) = ṽ(y + 1)`, `D_u = (α + y)(α + σ_u)`,
//! `D_v = (α + y + 1 + γ)(α + σ_v)`, `σ_v(y)` the successor's label of the `ṽ`-cell at `y + 1`:
//!
//!   `Z' q = h D_u D_v + ũ (y + σ_u) D_v + ṽ⁺ (y + 1 + γ + σ_v) D_u + Y^3 [(Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G]`,
//!
//! `Σ_{T'} h = 0`, `G(y) = ṽ(y) + ũ(y + 1) + ṽ(y + 1) + ũ(y) ṽ(y + 1)`, `Z_{R'+1}(y) = Z_{R'}(y + 1)`; the pins are
//! the anchors' `V` cells, `ũ`-positions on `R' + 1`.

pub mod circuit;
pub mod index;
pub mod layout;
pub mod prover;
#[cfg(test)]
mod tests;
pub mod verifier;

/// The transcript's name, the label's first bytes ([`verifier::label`]).
pub const NAME: &[u8] = b"membership-v5g";

/// The tag of the circuit's IV ([`verifier::iv`]).
pub const IV_TAG: &[u8] = b"membership-iv-v5g";

/// The plain variant's transcript name ([`Variant::Plain`]).
pub const NAME_PLAIN: &[u8] = b"quotient-v5p-plain";

/// The fewest rows: the wiring table (`m` variables) must have the `2^16` words leanPCS commits.
pub const MIN_LOG_ROWS: usize = 14;

/// The most rows of v5z: `T` (`m + 4` variables) at `2^28` words, the largest the prover is measured at (leanPCS goes
/// to `2^32`). The plain variant's `T` has one variable fewer, so one row variable more ([`Variant::max_log_rows`]).
pub const MAX_LOG_ROWS: usize = 22;

/// Which protocol: membership's **v5z**, zero knowledge over plain WHIR by its masked layouts and random padding rows
/// ([`prover::prove`]), or its **plain variant v5p**, for a witness that need not be hidden ([`prover::prove_plain`]):
/// the same identity, stream and quotient, `W` the columns' coefficients alone (`2^m` words), `T` the kernel layout's
/// `a = 0` half (`2^(m+3)` words, [`layout::t_index`]), no masks, its own transcript name. Its claims read the same
/// data as v5z's ([`verifier::reduce_with`]), so v5z's soundness argument, which never reads a mask, holds as is. Used
/// by the ML-DSA-87 benchmark (`crates/mldsa/circuit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    Zk,
    Plain,
}

impl Variant {
    /// The transcript's name, the label's first bytes ([`verifier::label_with`]).
    pub fn name(self) -> &'static [u8] {
        match self {
            Self::Zk => NAME,
            Self::Plain => NAME_PLAIN,
        }
    }

    /// The variables of the three tables for `2^log_rows` rows: `W` (`m + 2` masked, or `m`), the index (`m`), `T`
    /// (`m + 4`, or `m + 3`).
    pub fn table_vars(self, log_rows: usize) -> [usize; 3] {
        let m = log_rows + 2;
        match self {
            Self::Zk => [m + 2, m, m + 4],
            Self::Plain => [m, m, m + 3],
        }
    }

    /// The most rows: `T` at `2^28` words in both.
    pub fn max_log_rows(self) -> usize {
        match self {
            Self::Zk => MAX_LOG_ROWS,
            Self::Plain => MAX_LOG_ROWS + 1,
        }
    }

    /// Whether the tables support a circuit of `2^log_rows` rows.
    pub fn supported(self, log_rows: usize) -> bool {
        (MIN_LOG_ROWS..=self.max_log_rows()).contains(&log_rows)
    }
}

/// The variables of v5z's three tables for `2^log_rows` rows ([`Variant::table_vars`]).
pub fn table_vars(log_rows: usize) -> [usize; 3] {
    Variant::Zk.table_vars(log_rows)
}
