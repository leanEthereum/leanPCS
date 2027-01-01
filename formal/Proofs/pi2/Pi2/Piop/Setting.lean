module

public import Pi2.Piop.Pushes
public import Pi2.Piop.Layout
public import Pi2.Piop.Quotient
public import Pi2.Piop.Values
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# π2's PIOP on a circuit: the copy system and the facts it takes

A circuit `c` (`Spec.Pi2.Circuit`) with the setup's column `sigma` is a copy system (`Pi2.Piop.Copy`): the positions
`i < N = 2^logN` pull `w(ω_i)` and push `P_v(ω_i)` (`pushPoly`) to `sigma i`; the public side's terms (`portTerms`,
`PublicTerm`) give `F_J` at their tags (`pubOf`). The facts about `c` the soundness argument takes (`Shape`): the sizes,
`κ` empty, the pairs shaped and their formulas reading their row, each position in at most one pair — what
`Circuit::validate` checks, and `κ` is empty in both deployed circuits; the basis is Cantor (`cantorOK`). With them
`Z_V = S^m` is `Vanishing` on the points (`vanishing_omega`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Piop

open Spec.Field Spec.Pi2 Polynomial
open QuotientSecurity (digitPoly)

local notation "sq" => QuotientSecurity.sq

/-- Every formula of a pair reads only its row (`validate`'s cell check). -/
def FormulasInRow (c : Circuit) : Prop := ∀ i < c.pairs.size, ∀ x ∈ (formulaAt c i).cells, x < 2 ^ c.logRow

/-- **What the soundness argument takes of a circuit.** -/
structure Shape (c : Circuit) : Prop where
  logN_pos : 1 ≤ c.logN
  logN_le : c.logN + 3 ≤ tagBits
  noKappa : c.kappa = []
  shaped : PairsShaped c
  inRow : FormulasInRow c
  onePair : ∀ j < 2 ^ c.logN, ∀ i < c.pairs.size, ∀ i' < c.pairs.size, InPairAt c i j → InPairAt c i' j → i = i'

theorem Shape.logN_le_ext {c : Circuit} (S : Shape c) : c.logN ≤ extBasis := by
  have := S.logN_le; unfold tagBits at this; unfold extBasis; omega

/-- **`Z_V = S^m` on the deployed points.** -/
theorem vanishing_omega {c : Circuit} (S : Shape c) : Vanishing (2 ^ c.logN) omega (digitPoly c.logN) := by
  have h := vanishing_digitPoly (cantorBasis cantorOK) S.logN_le_ext S.logN_pos
  have e : (Base.Heap.omega (cantorBasis cantorOK) : Nat → E) = omega := funext fun i ↦ (omega_eq cantorOK i).symm
  rwa [e] at h

/-- The public side's term `J`: its tag and value at the public scalars. -/
def pubOf (spec : VerifierSpec) (scalars : Array E) (gammas : Nat → E) (j : Nat) : E :=
  (spec.portTerms.getD j default).value.eval (at! scalars) gammas

/-- The public side's tags. -/
def tauOf (spec : VerifierSpec) (j : Nat) : Nat := (spec.portTerms.getD j default).tag

/-- `κ`'s share is nothing when `κ` is empty. -/
theorem kappaShare_of_nil {c : Circuit} (h : c.kappa = []) (x : E) (acc : Option (E × E)) :
    kappaShare (VerifierSpec.of c) x acc = acc := by
  have : (VerifierSpec.of c).kappa = [] := by
    show kappaTerms c = []
    unfold kappaTerms; rw [h]; rfl
  unfold kappaShare; rw [this]; rfl

/-- `1 + y ≠ 0`. -/
theorem one_add_yE_ne_zero : (1 : E) + yE ≠ 0 := by decide

/-- The extension's scale is nonzero. -/
theorem extScale_ne_zero : extScale ≠ 0 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hy2 : (1 : E) + yE * yE = (1 + yE) ^ 2 := by linear_combination (-yE) * h2
  show ((1 + yE) * (1 + yE * yE))⁻¹ ≠ 0
  rw [hy2]
  exact inv_ne_zero (mul_ne_zero one_add_yE_ne_zero (pow_ne_zero 2 one_add_yE_ne_zero))

end Pi2.Piop

end
