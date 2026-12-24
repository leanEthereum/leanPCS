-- Ported from b928045d:formal/legacy/QuotientSecurity/Protocol.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/Protocol.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mathlib

@[expose] public section

/-!
# The reduction of `quotient::protocol`, as polynomials

The protocol of `doc/quotient/main.tex` with its tables read as the polynomials they hold: a claim
on a table is an evaluation of those polynomials, and the claim at the fixed point is a sum over
the cells. This file defines the parameters, what the prover's two messages hold, the relation
proved, and the verifier's decision as a predicate on the transcript.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F]

/-- The offset of a cell from the `X` cell of its row: `0, 1, θ, θ + 1`. -/
def shift (θ : F) : Fin 4 → F := ![0, 1, θ, θ + 1]

/-- The fixed data of the protocol. A cell is a row `x ∈ T` and a role, at the point
`x + shift θ role`. -/
structure Params (F : Type*) [Field F] [DecidableEq F] where
  θ : F
  hθ : θ * θ + θ + 1 = 0
  /-- The `X` cells. -/
  T : Finset F
  /-- Cells are distinct points. -/
  hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c d : Fin 4, x + shift θ c = y + shift θ d → x = y ∧ c = d
  /-- A polynomial vanishing on the cells, and one vanishing on the `X` cells. -/
  vCells : F[X]
  vRows : F[X]
  hCells : ∀ x ∈ T, ∀ c : Fin 4, vCells.eval (x + shift θ c) = 0
  hRows : ∀ x ∈ T, vRows.eval x = 0
  /-- The wiring, as a permutation of the cells and as the polynomial that carries it. -/
  σ : Equiv.Perm (T × Fin 4)
  sigmaPoly : F[X]
  hσ : ∀ i : T × Fin 4, sigmaPoly.eval (i.1.1 + shift θ i.2) = (σ i).1.1 + shift θ (σ i).2
  /-- The public words: each is a weighted sum of cells that must equal its value. -/
  words : ℕ
  wordSum : Fin words → (T × Fin 4 → F) →ₗ[F] F
  /-- The public weight, a polynomial for each `γ`, which on the cells is `γ ^ J` times the weight
  of word `J`. -/
  pub : F → F[X]
  hPub : ∀ (γ : F) (w : T × Fin 4 → F),
    ∑ i : T × Fin 4, (pub γ).eval (i.1.1 + shift θ i.2) * w i = ∑ J : Fin words, γ ^ (J : ℕ) * wordSum J w

variable [DecidableEq F] (P : Params F)

namespace Params

variable {P}

variable (P)

end Params

end QuotientSecurity

end
