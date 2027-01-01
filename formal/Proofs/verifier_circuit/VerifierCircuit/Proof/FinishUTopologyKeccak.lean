module

public import VerifierCircuit.Proof.FinishUTopologyKeccakLayer
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUTopologyLast

/-! # Topology of the Keccak reduction of a range

The reduction reads the one-hot of the KECCAK height only through its least value and its entries, so two one-hots
that agree up to their values give one reduction (`verifyKeccak_erase`). It runs the layers and a switched sumcheck
over the step and slot coordinates, and records one topology for any hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The reduction does not read the value of the height one-hot. -/
theorem verifyKeccak_erase (height : OneHot) (h : Nat) (inst out : List Val) (ov : Val) (inputs : List Val) (iv : Val) :
    Universal.KeccakGkr.verifyKeccak (Erase.oneHot height) h inst out ov inputs iv =
      Universal.KeccakGkr.verifyKeccak height h inst out ov inputs iv := rfl

private theorem slots_fixed (h : Nat) (c : Claim) (first count : Nat) (slots : List Val) :
    FixedBuild (slotRow h c first count slots) :=
  (kernel_topology _).bindEq fun _ => (Mirrors.mapListEq _ fun _ => Mirrors.foldEq _ _ fun _ _ =>
    (mul_topology ..).bindEq fun _ => add_topology ..).bindEq fun _ => keccakRow_topology ..

/-- Two reductions at height one-hots that agree up to their values record one topology for any hints and give the
same point and slices. -/
theorem keccakReductionU_topology {a b : OneHot} (height : Erase.oneHot a = Erase.oneHot b) (h : Nat)
    (inst out : List Val) (ov : Val) (inputs : List Val) (iv : Val) :
    WalkPairU (Universal.KeccakGkr.verifyKeccak a h inst out ov inputs iv)
      (Universal.KeccakGkr.verifyKeccak b h inst out ov inputs iv) Eq := by
  rw [← verifyKeccak_erase a, height, verifyKeccak_erase]
  have scalars (n : Nat) := (scalars_topology n).toU (KeepsUnits.nextScalars n)
  have lift {α : Type} {f : Build α} (h : FixedBuild f) := WalkPairU.liftEq h
  unfold Universal.KeccakGkr.verifyKeccak
  refine (guard_pair _).bindEq fun _ => ((samples_topology _).toU (KeepsUnits.samples _)).bindEq fun _ =>
    (scalar_topology.toU KeepsUnits.nextScalar).bindEq fun _ => (lift (kernel_topology _)).bindEq fun _ => ?_
  refine (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
    (lift (kernel_topology _)).bindEq fun _ => ?_
  refine (StatePair.fold (X := Eq) (P := Eq) (List.forall₂_same.mpr fun _ _ => rfl) rfl
    fun c _ same step _ e => same ▸ e ▸ keccakLayerU_topology rfl h step c).bindEq fun _ => ?_
  refine sampleU_topology.bindEq fun _ => (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq
    fun _ => (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ => ?_
  refine (lift (activeRoundsU_topology ..)).bindEq fun _ => (switchedSumcheckU_topology ..).bindEq fun _ =>
    (scalars 64).bindEq fun _ => ?_
  refine (lift (kernel_topology _)).bindEq fun _ => (lift (mle_topology ..)).bindEq fun _ =>
    (lift (eqEval_topology ..)).bindEq fun _ => (lift (mul_topology ..)).bindEq fun _ =>
      (lift (eqEval_topology ..)).bindEq fun _ => ?_
  refine (lift (slots_fixed ..)).bindEq fun _ => (lift (slots_fixed ..)).bindEq fun _ =>
    (lift (keccakWindows_topology ..)).bindEq fun _ => (lift (keccakRow_topology ..)).bindEq fun _ => ?_
  refine (WalkPairU.mapListEq _ fun _ => (lift (mul_topology ..)).bindEq fun _ => (lift (mul_topology ..)).bindEq
    fun _ => (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
      (lift (mul_topology ..)).bindEq fun _ => lift (add_topology ..)).bindEq fun _ => ?_
  exact (lift (dot_topology ..)).bindEq fun _ => (lift (assertEq_topology ..)).bindEq fun _ => StatePair.pure rfl

end VerifierCircuit.Proof
