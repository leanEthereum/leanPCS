module

public import Membership.Contract.Program
public import Membership.Claims.Tau

/-!
# `rows_vanishing(23)` is the program's `τ`

`tau_eq : rowsVanishing 23 = tauK`: the words of `rowsVanishing 23`, which the kernel computes step by step in
`Membership.Claims.rowsVanishing_23_lanes`, are those `Program.lean` writes out.
-/

@[expose] public section

namespace Membership.Contract.Program

open Spec.Membership LeanVM.Parameters

/-- A list of `K` words is its lanes read back. -/
theorem ofLane_lane : ∀ l : List K, (l.map K.lane).map K.ofLane = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (ofLane_lane l)

/-- **`τ = rows_vanishing(23)`.** -/
theorem tau_eq : rowsVanishing 23 = tauK := by
  rw [← ofLane_lane (rowsVanishing 23), Membership.Claims.rowsVanishing_23_lanes]
  rfl

/-- info: 'Membership.Contract.Program.tau_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.tau_eq

end Membership.Contract.Program

end
