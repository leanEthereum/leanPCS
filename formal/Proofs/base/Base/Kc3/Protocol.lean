-- Ported from b928045d:formal/legacy/Kc3/Protocol.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The reduction of `crates/membership/quotient/src/protocol.rs` (`docs/membership/PROTOCOL.md`) as polynomials, in
-- the style of `formal/QuotientSecurity/Protocol.lean` (adapted from leanVM, branch PCS-openings-aggregation,
-- commit 651453c6, `formal/quotient`), whose row geometry (`shift`, `digit`, `rowPoly`) it reuses.
module

public import Base.QuotientSecurity.Protocol
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# The membership reduction (`pcs-quotient-kc3`), as polynomials

The protocol of `docs/membership/PROTOCOL.md` with its tables read as the polynomials they hold (F1 with ideal
commitments): a claim on a table is an evaluation of those polynomials. This file defines the parameters (a
circuit's geometry, wiring, pins and random rows), the two messages, the relation, the identity and the
verifier's decision as predicates on the transcript; `Rounds.lean` bounds each challenge.

* **The circuit**: cells `(x, c)`, `x ∈ T` a row's first point, `c` a role, at the point `x + shift θ c`; the gate
  `V = Y + C + X·C` (`gate`); the wiring `σ` (`sigmaPoly` carries it); eleven **pins**, the `C` cells of the anchor
  rows `pins k`, whose values the statement gives; the **random rows**, whose cells the pole condition leaves out.
* **The first message**: the four row polynomials `g` (`QuotientSecurity.Params.Witness`); the cells'
  polynomial is `cellPoly g 0 = Σ_j digit_j · g_j ∘ rowPoly`, the cell of role `c` of row `x` its value at
  `x + shift θ c`.
* **The second message** (`TMsg`): the quotient table's four polynomials, `q = A₀ + ζ A₁` and `P = x h = B₀ + ζ B₁`,
  `ζ = Z · X`.
* **The identity** (`identity`): `X Z q + d d' P + X (d + d' + μ Z g)`, `Z g = (Z / Z_R) gate + (Z / Z_P)(w + v)`,
  `v` the pins' interpolant; the second message is consistent when it is the zero polynomial.
* **The verifier's decision** (`Accepts`): the witness claim on the row polynomials' conic, the wiring claim, the
  denominators nonzero, and the copy claim at `t`, the identity's combination of `q` and `P`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc3

open QuotientSecurity QuotientSecurity.Params

variable {F : Type*} [Field F]

/-- **The gate** `V + Y + C + X·C` of a row's cells `(X, Y, C, V)` (`protocol.rs`'s `gate`): on bits it says
`V = Y ⊕ (C ∧ ¬X)`, Keccak's χ. Of degree 2. -/
def gate {R : Type*} [CommRing R] (x y c v : R) : R := v + y + c + x * c

/-- The pins: the anchor rows `0 … 10`. -/
abbrev pinCount : ℕ := 11

/-- **The fixed data of the protocol**: a circuit's geometry (`QuotientSecurity.Params`'s: rows, roles, the
vanishing polynomials of the cells and of the rows' first cells, the wiring), its pins and random rows, and the
two properties of the cells the soundness argument uses: a polynomial of degree at most `n − 2` sums to zero over
the cells (they are an `F₂`-subspace), and the pole condition (`Circuit::errors_have_their_own_poles`). -/
structure Params (F : Type*) [Field F] [DecidableEq F] where
  θ : F
  hθ : θ * θ + θ + 1 = 0
  /-- The rows' first (`X`) cells. -/
  T : Finset F
  /-- Cells are distinct points. -/
  hT : ∀ x ∈ T, ∀ y ∈ T, ∀ c d : Fin 4, x + shift θ c = y + shift θ d → x = y ∧ c = d
  /-- The wiring, and the polynomial that carries it. -/
  σ : Equiv.Perm (T × Fin 4)
  sigmaPoly : F[X]
  hσ : ∀ i : T × Fin 4, sigmaPoly.eval (i.1.1 + shift θ i.2) = (σ i).1.1 + shift θ (σ i).2
  hσdeg : sigmaPoly.natDegree < 4 * T.card
  /-- The anchor rows, whose `C` cells are pinned. -/
  pins : Fin pinCount ↪ T
  /-- The random rows. -/
  random : Finset T
  /-- **The cells sum low-degree polynomials to zero**: `Σ_cells p = 0` when `deg p ≤ n − 2`. -/
  hSum : ∀ p : F[X], p.natDegree + 2 ≤ 4 * T.card → ∑ i : T × Fin 4, p.eval (i.1.1 + shift θ i.2) = 0

variable [DecidableEq F] (P : Params F)

namespace Params

/-- The statement: the eleven pinned values (the eight public words, then `0`, `1`, `3`). -/
abbrev Stmt (F : Type*) := Fin pinCount → F

/-! ### The verifier's decision -/

end Params

/-! ### The messages' bounds -/

/-! ### The states of the proof, and the rounds' errors -/

namespace Params

variable {P}

variable (P)

end Params

end Kc3

end
