module

public import VerifierCircuit.Proof.FinishWhirUTopologyLevel
public import VerifierCircuit.Proof.WalkSwitchSumcheck
import Batteries.Control.Lemmas

/-! # Topology of the switched sumcheck

A round of the sumcheck keeps the units and records one topology. Each round of the switched sumcheck is a switched
step of a round, so the switched sumcheck records one topology for any hints and gives the same point and claim.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A round of the sumcheck keeps the units and records one topology. -/
theorem sumcheckRoundU_topology (count : Nat) (claim : Val) (eq : Option Val) :
    WalkPairU (sumcheckRound count claim eq) (sumcheckRound count claim eq) Eq :=
  (roundPolyU_topology ..).bindEq fun _ => sampleU_topology.bindEq fun _ =>
    (WalkPairU.liftEq (polyEval_topology ..)).bindEq fun _ => StatePair.pure rfl

/-- The switched sumcheck records one topology for any hints and gives the same point and claim. -/
theorem switchedSumcheckU_topology (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    WalkPairU (Universal.switchedSumcheck claim count rounds) (Universal.switchedSumcheck claim count rounds) Eq := by
  induction rounds generalizing claim with
  | nil => exact StatePair.pure rfl
  | cons round rounds ih =>
    obtain ⟨sel, eq⟩ := round
    rw [switchedSumcheck_cons]
    exact (switched_pairU sel _ (sumcheckRoundU_topology count claim eq) fun _ =>
      Mux.prod_topology (fun _ _ => Mux.val_topology ..) (fun _ _ => Mux.val_topology ..) _ _).bindEq
        fun ⟨_, c⟩ => (ih c).bindEq fun _ => StatePair.pure rfl

end VerifierCircuit.Proof
