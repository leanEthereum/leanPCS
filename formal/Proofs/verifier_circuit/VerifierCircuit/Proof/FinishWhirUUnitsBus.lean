module

public import VerifierCircuit.Proof.FinishWhirUUnitsGkr
import VerifierCircuit.Proof.FinishUPortsBus
import Batteries.Control.Lemmas

/-! # The bus balance and the table sumcheck keep the unit selectors reaching

The bus balance (`busBalanceU_units`) has the batched GKR as its switched steps, and the table sumcheck
(`tableSumcheckU_units`) a switched sumcheck. Their other steps are reads, samples, a plain sumcheck
(`sumcheck_calm`) and Build steps.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- `lift_calm` for a Build step that keeps the ports of `unitsInvariant` in the form of `PortsKept`. -/
theorem lift_ports {α : Type} (m : Nat) {f : Build α} (h : PortsKept f) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (liftM f : Walk α) :=
  lift_calm h

/-- A sumcheck that is not switched keeps `UnitsCalm`. -/
theorem sumcheck_calm (m : Nat) (claim : Val) (count : Nat) (equalities : List (Option Val)) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (sumcheck claim count equalities) := by
  unfold sumcheck
  exact WalkPost.seq (WalkPost.forList (fun _ _ => WalkPost.seq (roundPoly_calm m _ _ _) fun _ =>
    WalkPost.seq (sample_calm m) fun _ => WalkPost.seq (lift_calm (polyEval_ports _ _)) fun _ =>
      WalkPost.pureStep _) _ _) fun _ => WalkPost.pureStep _

/-- The bus balance keeps `UnitsCalm`. -/
theorem busBalanceU_units (m : Nat) (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Universal.verifyBusBalance l counts placements rows input) := by
  dsimp only [Universal.verifyBusBalance]
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.forList | with_reducible apply lift_ports
    | with_reducible exact verifyGkrGrandProductsU_units m _ | with_reducible exact sumcheck_calm m _ _ _
    | with_reducible exact samples_calm m _ | with_reducible exact scalars_units m _
    | with_reducible exact sample_calm m | with_reducible exact scalar_calm m
    | bind_port
    | with_reducible apply GkrSlots.new_ports | with_reducible apply Placements.busSelectors_ports
    | with_reducible apply nonzero_ports | with_reducible apply Bus.masked_ports
    | with_reducible apply OneHot.mask_ports | with_reducible apply index_ports
    | with_reducible apply padding_ports | with_reducible apply addTerms_ports
    | with_reducible apply evaluate_ports | with_reducible apply eqKernel_ports
    | with_reducible apply dot_ports | with_reducible apply sum_ports

/-- The table sumcheck keeps `UnitsCalm`. -/
theorem tableSumcheckU_units (m : Nat) (tables : List LeanVM.Protocol.Verifier.Table) (counts : Counts)
    (busForms : Array (Array SymForm)) (formPowers equalityPoint : List Val) (target : Val) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m)
      (Universal.tableSumcheck tables counts busForms formPowers equalityPoint target) := by
  dsimp only [Universal.tableSumcheck]
  repeat first
    | with_reducible apply WalkPost.seq | intro _ | with_reducible apply WalkPost.pureStep
    | with_reducible apply WalkPost.forList | with_reducible apply WalkPost.mapList
    | with_reducible apply lift_ports
    | with_reducible exact switchedSumcheckU_units m _ _ _ | with_reducible exact scalars_units m _
    | bind_port
    | with_reducible apply OneHot.mask_ports | with_reducible apply product_ports
    | with_reducible apply mux_ports | with_reducible apply Bus.masked_ports
    | with_reducible apply evaluate_ports
    | with_reducible apply dot_ports

end VerifierCircuit.Proof
