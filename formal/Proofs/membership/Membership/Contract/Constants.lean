module

public import Membership.Contract.Tau
public import Spec.Membership.Verifier

/-!
# The program's constants are the statement's

The constants `Program.lean` writes out are the statement's (`Spec.Membership`), by evaluation in the kernel (`τ = rows_vanishing(23)` in `Tau.lean`):
the pins' points and weights, `γ + 1`, `Y³`, the limb coordinates and their scale.
-/

@[expose] public section

namespace Membership.Contract.Program

open Spec Spec.Membership LeanVM.Parameters

/-- `gamma1 (2^23)` is the program's constant `gammaK`. -/
theorem gamma_eq : gamma1 (2 ^ 23) = gammaK := by decide +kernel

/-- The pins' points are the program's `pinPointsK`. -/
theorem pinPoints_eq : pinPoints = pinPointsK := by decide +kernel

/-- The pins' weights are the program's `pinWeightsK`. -/
theorem pinWeights_eq : pinWeights = pinWeightsK := by decide +kernel

/-- For pins `9` and `10`, the weight times the anchor value is `pinConstK k`. -/
theorem pinConst_eq (k : Nat) (hk : k = 9 ∨ k = 10) : pinWeights.getD k 0 * anchorValues [] k = pinConstK k := by
  rcases hk with rfl | rfl <;> decide +kernel

/-- `y3` is the program's constant `y3E`. -/
theorem y3_eq : y3 = y3E := by decide +kernel

/-- The limb coordinates and their scale are the program's constants. -/
theorem limbCoordinates_eq : limbCoordinates = ((e0E, e1E), scaleE) := by decide +kernel

/-- info: 'Membership.Contract.Program.gamma_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.gamma_eq

/-- info: 'Membership.Contract.Program.pinPoints_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.pinPoints_eq

/-- info: 'Membership.Contract.Program.pinWeights_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.pinWeights_eq

/-- info: 'Membership.Contract.Program.pinConst_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.pinConst_eq

/-- info: 'Membership.Contract.Program.y3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.y3_eq

/-- info: 'Membership.Contract.Program.limbCoordinates_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.limbCoordinates_eq

end Membership.Contract.Program

end
