-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import PcsQuotient5.Reduction

/-!
# v5c's reduction's formulas, named

`PcsQuotient5.claimsAt5` (the Statement's transcription of `quotient::v5z::verifier::reduce` after its transcript
reads) at `2^22` rows, over the leaves (`Vals`: the statement, the challenges `α, s, t, r`, the values
`X, C, S`, `next_u`, `next_v`): its claims (`claims`, its `some` branch word for word) and its denominators
(`den`, `degenerate5`'s list). `claimsAt5_eq`: `claimsAt5` is `claims` off `degenerate5`, by unfolding (`rfl`);
`degenerate_iff`: `degenerate5` is the vanishing of `den`'s product times `s Z'(s)`, the value the contract requires
nonzero.
-/

set_option linter.unusedVariables false

namespace Evm5.Formula

open LeanVM.Parameters LeanVM.Protocol PcsQuotient PcsQuotient.Domain PcsQuotient5

/-- The leaves of the reduction. -/
structure Vals where
  stmt : Statement
  α : E
  s : E
  t : E
  r : E
  vals : Fin 3 → E
  nU : E
  nV : E

variable (I : Vals)

/-- `w_k(s)`, `k ≤ 23`. -/
def wAt (k : ℕ) : E := wAt5 I.s 23 k

/-- `Z'(s) = w₂₃(s)`. -/
def z : E := wAt I 23

def zeta : E := z I * I.s

/-- The shifted offset `γ + 1 = point(2^23) + 1` of the copy slot's `ṽ`-cell. -/
def gamma : E := gamma5 23

def dd : E := (I.α + I.s) * (I.α + I.nU) * ((I.α + I.s + gamma) * (I.α + I.nV))

/-- The first denominators (`1 + w_k(s)`, `k < 23`, `1 + ζ`, `ζ + D_u D_v`, `s + p_k`), those of v5z. -/
def den0 : List E :=
  (List.range 23).map (fun k ↦ 1 + wAt I k) ++ [1 + zeta I, zeta I + dd I] ++
    pinPoints5.map (fun p ↦ I.s + ofK p)

/-- **The inverted denominators** (`degenerate5`'s list at `h = 23`): `1 + w_k(s)`, `k < 23`, `1 + ζ`,
`ζ + D_u D_v`, `s + p_k`, `1 + t + s` (the conic's). -/
def den : List E := den0 I ++ [1 + I.t + I.s]

/-- **The claims**, the `some` branch of `claimsAt5 22`. -/
def claims : Claims :=
  let m := cellVars 22
  let h := m - 1
  let z := wAt5 I.s h h
  let zeta := z * I.s
  let gamma : E := gamma5 h
  let dd := (I.α + I.s) * (I.α + I.nU) * ((I.α + I.s + gamma) * (I.α + I.nV))
  let p := coords5 I.s h
  let rest := restAt5 y3 I.α I.s gamma I.nU I.nV (z * pinnedAt5 I.stmt I.s (I.vals 0)) (rowsNextAt5 I.s h) I.vals
  { witness := ⟨MaskHA.embedPoint ([conicC05 I.t I.s] ++ (p.drop 1).take (h - 1) ++ [I.t]),
      normRest5 I.s h * wRead5 (conicC05 I.t I.s) I.t I.s (expand5 I.vals)⟩
    wiring := ⟨p ++ [I.r], normAll5 I.s h * ((1 + I.r) * I.nU + I.r * I.nV)⟩
    copy := ⟨MaskKer.point m p limbCoordinates.1.1 limbCoordinates.1.2 (zeta * (1 + zeta)⁻¹) (dd * (zeta + dd)⁻¹),
      limbCoordinates.2 * normAll5 I.s h * (1 + zeta)⁻¹ * I.s * rest * (zeta + dd)⁻¹⟩ }

/-- **`claimsAt5` is `claims`**, off a degenerate challenge. -/
theorem claimsAt5_eq : claimsAt5 22 I.stmt I.α I.s I.t I.r I.vals I.nU I.nV =
    if degenerate5 23 I.α I.s I.t I.nU I.nV then none else some (claims I) := rfl

theorem degenerate5_eq : degenerate5 23 I.α I.s I.t I.nU I.nV =
    ((den I).any (· = 0) || decide (I.s = 0) || decide (z I = 0)) := rfl

theorem any_zero_iff (l : List E) : l.any (· = 0) = true ↔ l.prod = 0 := by
  rw [List.any_eq_true, List.prod_eq_zero_iff]
  simp

/-- **A challenge is degenerate exactly when `den`'s product times `s Z'(s)` vanishes.** -/
theorem degenerate_iff : degenerate5 23 I.α I.s I.t I.nU I.nV = true ↔ (den I).prod * I.s * z I = 0 := by
  rw [degenerate5_eq]
  simp only [Bool.or_eq_true, any_zero_iff, decide_eq_true_eq, mul_eq_zero]

end Evm5.Formula
