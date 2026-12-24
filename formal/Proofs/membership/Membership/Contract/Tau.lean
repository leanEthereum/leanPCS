module

public import Membership.Contract.Program
public import Membership.Claims.Tau

/-!
# `rows_vanishing(23)` is the program's `τ`

`Spec.Membership.rowsVanishing 23` (`τ`, the Gauss–Jordan solution of `22` equations over `K`) has the words the
kernel computed in `Membership.Claims.Tau` (`rowsVanishing_23_lanes`), which are those of the program's constant
`tauK`: **`tau_eq : rowsVanishing 23 = tauK`**.
-/

@[expose] public section

namespace Membership.Contract.Program

open Spec.Membership LeanVM.Parameters

/-- **`τ = rows_vanishing(23)`.** -/
theorem tau_eq : rowsVanishing 23 = tauK :=
  List.map_injective_iff.mpr (fun a b (h : a.lane = b.lane) ↦ by cases a; cases b; cases h; rfl)
    (Membership.Claims.rowsVanishing_23_lanes.trans rfl)

/-- info: 'Membership.Contract.Program.tau_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.Program.tau_eq

end Membership.Contract.Program
