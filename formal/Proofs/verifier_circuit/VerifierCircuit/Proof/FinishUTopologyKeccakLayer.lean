module

public import VerifierCircuit.Proof.FinishUTopologyBusSumcheck
public import VerifierCircuit.Proof.FinishUTopologySizes
public import VerifierCircuit.Proof.FinishKeccak
public import Spec.VerifierCircuit.Universal.Keccak
import Batteries.Control.Lemmas

/-! # Topology of a layer of the Keccak reduction of a range

The selectors of the rounds over the step coordinates read the one-hot of the KECCAK height only through its least value
and its entries, so two one-hots that agree up to their values give one layer (`verifyLayer_erase`). The layer is the
present layer with a switched sumcheck over the step coordinates, and records one topology for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The selectors of the rounds over the step coordinates record a topology that the hints do not change. -/
theorem activeRoundsU_topology (height : OneHot) (start tail : Nat) :
    FixedBuild (Universal.KeccakGkr.activeRounds height start tail) :=
  (mask_topology height).bindEq fun _ => .pure rfl

/-- A layer does not read the value of the height one-hot. -/
theorem verifyLayer_erase (height : OneHot) (h step : Nat) (c : Claim) :
    Universal.KeccakGkr.verifyLayer (Erase.oneHot height) h step c = Universal.KeccakGkr.verifyLayer height h step c :=
  rfl

private theorem instance_fixed (v : Val) : FixedBuild (instanceWeights v) :=
  (powers_topology ..).bindEq fun _ => Mirrors.mapListEq _ fun _ => sum_topology _

private theorem point_fixed (v : Val) : FixedBuild (layerPoint v) :=
  (mul_topology ..).bindEq fun _ => (add_topology ..).bindEq fun _ => (add_topology ..).bindEq fun _ =>
    mul_topology ..

/-- Two layers at height one-hots that agree up to their values record one topology for any hints and give the same
claim. -/
theorem keccakLayerU_topology {a b : OneHot} (height : Erase.oneHot a = Erase.oneHot b) (h step : Nat) (c : Claim) :
    WalkPairU (Universal.KeccakGkr.verifyLayer a h step c) (Universal.KeccakGkr.verifyLayer b h step c) Eq := by
  rw [← verifyLayer_erase a, height, verifyLayer_erase]
  have scalars (n : Nat) := (scalars_topology n).toU (KeepsUnits.nextScalars n)
  have lift {α : Type} {f : Build α} (h : FixedBuild f) := WalkPairU.liftEq h
  unfold Universal.KeccakGkr.verifyLayer
  refine (scalars _).bindEq fun _ => ?_
  refine (WalkPairU.forInEq _ _ fun _ _ => (lift (sum_topology _)).bindEq fun _ => (lift (mul_topology ..)).bindEq
    fun _ => (lift (add_topology ..)).bindEq fun _ => StatePair.pure rfl).bindEq fun _ => ?_
  refine (lift (kernel_topology _)).bindEq fun _ => (lift (keccakRow_topology ..)).bindEq fun _ => ?_
  refine (WalkPairU.forInEq _ _ fun _ _ => (lift (sum_topology _)).bindEq fun _ => (lift (mul_topology ..)).bindEq
    fun _ => (lift (add_topology ..)).bindEq fun _ => StatePair.pure rfl).bindEq fun _ => ?_
  refine (lift (sum_topology _)).bindEq fun _ => (lift (mul_topology ..)).bindEq fun _ =>
    (lift (add_topology ..)).bindEq fun _ => (lift (assertEq_topology ..)).bindEq fun _ => ?_
  refine sampleU_topology.bindEq fun _ => (lift (point_fixed _)).bindEq fun _ => (lift (instance_fixed _)).bindEq
    fun _ => (lift (sum_topology _)).bindEq fun _ => (lift (polyEval_topology ..)).bindEq fun _ =>
      (lift (activeRoundsU_topology ..)).bindEq fun _ => (switchedSumcheckU_topology ..).bindEq fun _ => ?_
  refine ((sumcheck_topology ..).toU (KeepsUnits.sumcheck ..)).bindEq fun _ => (scalars 3).bindEq fun _ => ?_
  refine (lift (kernel_topology _)).bindEq fun _ => (lift (kernel_topology _)).bindEq fun _ =>
    (lift (keccakWeight_topology ..)).bindEq fun _ => ?_
  refine (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
    (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
      (lift (mul_topology ..)).bindEq fun _ => (lift (assertEq_topology ..)).bindEq fun _ => ?_
  refine sampleU_topology.bindEq fun _ => (WalkPairU.mapListEq _ fun _ => ?_).bindEq fun _ => StatePair.bindEq ?_
    fun _ => StatePair.pure rfl
  all_goals exact (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
    (lift (mul_topology ..)).bindEq fun _ => lift (add_topology ..)

end VerifierCircuit.Proof
