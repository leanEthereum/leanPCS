module

public import VerifierCircuit.Proof.FinishWhirUUnitsBus
import VerifierCircuit.Proof.FinishUPortsKeccak
import Batteries.Control.Lemmas

/-! # The Keccak reduction keeps the unit selectors reaching

Each layer of the Keccak reduction (`verifyLayerU_units`) and the reduction (`keccakReductionU_units`) have switched
sumchecks as their switched steps. Their other steps are reads, samples, plain sumchecks and Build steps.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- A walk lifted into the walk keeps `UnitsCalm` where it does. -/
theorem walkLift_calm {α : Type} {m : Nat} {f : Walk α} (h : WalkPost (UnitsCalm W m) (UnitsCalm W m) f) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (liftM f : Walk α) := h

/-- A layer of the Keccak reduction keeps `UnitsCalm`. -/
theorem verifyLayerU_units (m : Nat) (height : OneHot) (h step : Nat) (c : KeccakGkr.Claim) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.KeccakGkr.verifyLayer height h step c) := by
  dsimp only [Universal.KeccakGkr.verifyLayer]
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.forList | with_reducible apply WalkPost.mapList
    | with_reducible apply lift_ports | with_reducible apply walkLift_calm
    | with_reducible exact switchedSumcheckU_units m _ _ _ | with_reducible exact sumcheck_calm m _ _ _
    | with_reducible exact scalars_units m _ | with_reducible exact sample_calm m
    | bind_port
    | with_reducible apply activeRounds_ports | with_reducible apply sum_ports
    | with_reducible apply eqKernel_ports | with_reducible apply polyEval_ports
    | with_reducible apply row_ports | with_reducible apply atPoint_ports
    | with_reducible apply layerPoint_ports | with_reducible apply instanceWeights_ports

/-- The Keccak reduction keeps `UnitsCalm`. -/
theorem keccakReductionU_units (m : Nat) (height : OneHot) (h : Nat) (inst out : List Val) (ov : Val)
    (ins : List Val) (iv : Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.KeccakGkr.verifyKeccak height h inst out ov ins iv) := by
  dsimp only [Universal.KeccakGkr.verifyKeccak]
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.mapList | with_reducible apply lift_ports
    | with_reducible apply WalkPost.foldList | exact post_guard _ _
    | with_reducible exact verifyLayerU_units m _ _ _ _
    | with_reducible exact switchedSumcheckU_units m _ _ _ | with_reducible exact samples_calm m _
    | with_reducible exact scalars_units m _ | with_reducible exact sample_calm m | with_reducible exact scalar_calm m
    | bind_port
    | with_reducible apply activeRounds_ports | with_reducible apply eqKernel_ports
    | with_reducible apply mle_ports | with_reducible apply eqEval_ports | with_reducible apply slotRow_ports
    | with_reducible apply windowsP | with_reducible apply row_ports | with_reducible apply dot_ports

end VerifierCircuit.Proof
