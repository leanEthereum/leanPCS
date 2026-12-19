-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5c, `docs/night/mgas.md` §2): the conic witness claim's binding.
import Kc5.Protocol

/-!
# The conic witness claim binds `(X, C, V + Y)` (v5c)

`wRead c₀ c₂₃ s x` reads `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))` through the rank-one point `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)`.
On the conic `c₂₃ = t`, `c₀ = (t + s)/(1 + t + s)` it reads `x` through `(x₀, x₁ + x₂, x₃) = (X, V + Y, C)` alone:
`(1 + t + s) · wRead = (1 + t²) x₀ + t² x₃ + (t + t²)(x₁ + x₂)` (`wRead_conic`, characteristic 2), the three
coefficients being independent quadratics in `t`, so a wrong triple passes for at most two `t` (`card_conic_le`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc5

variable {E : Type*} [Field E] [CharP E 2]

/-- **The conic's reading**: `(1 + t + s) · wRead = (1 + t²) x₀ + t² x₃ + (t + t²)(x₁ + x₂)`. -/
theorem wRead_conic (t s : E) (h : 1 + t + s ≠ 0) (x : Fin 4 → E) :
    (1 + t + s) * wRead (conicC0 t s) t s x =
      (1 + t ^ 2) * x 0 + t ^ 2 * x 3 + (t + t ^ 2) * (x 1 + x 2) := by
  sorry

open Classical in
/-- **At most two `t` pass with a wrong triple**: if `(x₀, x₁ + x₂, x₃) ≠ (y₀, y₁ + y₂, y₃)`, at most two values
`t` (with `1 + t + s ≠ 0`) make the witness claim read `x` and `y` alike. -/
theorem card_conic_le [Fintype E] (s : E) (x y : Fin 4 → E)
    (hxy : x 0 ≠ y 0 ∨ x 1 + x 2 ≠ y 1 + y 2 ∨ x 3 ≠ y 3) :
    (univ.filter fun t : E => 1 + t + s ≠ 0 ∧
      wRead (conicC0 t s) t s x = wRead (conicC0 t s) t s y).card ≤ 2 := by
  sorry

end Kc5
