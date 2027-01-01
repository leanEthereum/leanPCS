module

public import VerifierCircuit.Proof.FinishWhirUUnitsRounds
public import LeanPCS.Spec.VerifierCircuit.Universal.Whir

/-! # The query slots keep the unit selectors reaching

The query slots of a level keep `UnitsCalm`: each sample past the first is a switched sample, and the rest are
Build steps (`queriesU_units`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- The query slots keep `UnitsCalm`. -/
theorem queriesU_units (m : Nat) (first : Val) (level : Level) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (queries first level) := by
  unfold queries
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply lift_calm
    | with_reducible apply WalkPost.pureStep | with_reducible apply WalkPost.mapList
    | with_reducible apply WalkPost.forList | exact sampleSwitch_units m _
    | exact limbs_ports _ | exact bits_ports _ _ | exact pack_ports _ _ | exact KeepsPorts.add _ _
    | exact KeepsPorts.mul _ _ | exact OneHot.select_ports _ _ | exact mux_ports _ _ _ | split

end VerifierCircuit.Proof
