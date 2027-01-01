module

public import VerifierCircuit.Proof.FinishUTopologyBusSumcheck
public import VerifierCircuit.Proof.FinishUTopologySizes
public import Spec.VerifierCircuit.Universal.Bus
import Batteries.Control.Lemmas

/-! # Topology of the batched GKR of a range

The layer slots read the one-hot of the bus depth only through its least value and its entries, so two one-hots that
agree up to their values give the same slots (`gkrSlotsU_topology`). The children of an inactive step are read with a
padding from the hint of a tree's value, which can differ between two runs, but each read records the same three free
words. The batched GKR then records one topology for any hints and gives the same root, point and leaf values.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The layer slots do not read the value of the depth one-hot. -/
theorem gkrSlots_erase (depth : OneHot) : GkrSlots.new (Erase.oneHot depth) = GkrSlots.new depth := rfl

/-- Two one-hots of the bus depth that agree up to their values give the same layer slots and record one topology. -/
theorem gkrSlotsU_topology {a b : OneHot} (depth : Erase.oneHot a = Erase.oneHot b) :
    SameRuns (GkrSlots.new a) (GkrSlots.new b) Eq := by
  rw [← gkrSlots_erase a, depth, gkrSlots_erase]
  exact ((mask_topology b).bindEq fun _ => (select_topology b _).bindEq fun _ => .pure rfl).sameRuns

/-- The masked coordinates of a point record a topology that the hints do not change. -/
theorem busMasked_topology (point mask : List Val) : FixedBuild (Bus.masked point mask) :=
  Mirrors.mapListEq _ fun _ => mul_topology _ _

private theorem value_any (a : Val) : Mirrors a.value a.value fun _ _ => True :=
  ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, trivial⟩⟩

/-- The children of a step record one topology for any hints. The paddings of the two runs can differ. -/
theorem childrenU_topology (values : List Val) (claim combiner : Val) (step : Nat) :
    WalkPairU (Universal.children values claim combiner step) (Universal.children values claim combiner step) Eq := by
  unfold Universal.children
  refine (WalkPairU.mapListEq _ fun value => (StatePair.lift (value_any value).sameRuns).bind fun _ _ _ =>
    StatePair.mapEq (X := fun _ _ => True) (fun _ _ _ => nextScalarOr_pairU _ _)
      (List.forall₂_same.mpr fun _ _ => trivial)).bindEq fun children => ?_
  exact (WalkPairU.liftEq (Mirrors.mapListEq _ fun _ => product_topology _)).bindEq fun _ =>
    (WalkPairU.liftEq (polyEval_topology ..)).bindEq fun _ => (WalkPairU.liftEq (assertEq_topology ..)).bindEq fun _ =>
      ((samples_topology step).toU (KeepsUnits.samples step)).bindEq fun _ =>
        (WalkPairU.liftEq (Mirrors.mapListEq _ fun _ => mle_topology ..)).bindEq fun _ => StatePair.pure rfl

/-- A layer after the root records one topology for any hints. -/
theorem layerU_topology (even : Val) (values point : List Val) :
    WalkPairU (Universal.layer even values point) (Universal.layer even values point) Eq := by
  unfold Universal.layer
  refine sampleU_topology.bindEq fun _ => (WalkPairU.liftEq (polyEval_topology ..)).bindEq fun _ => ?_
  split
  · exact (switchedSumcheckU_topology ..).bindEq fun _ => (childrenU_topology ..).bindEq fun _ => StatePair.pure rfl
  · exact StatePair.failure

/-- The batched GKR records one topology for any hints and gives the same root, point and leaf values. -/
theorem grandProductsU_topology (slots : GkrSlots) :
    WalkPairU (Universal.verifyGkrGrandProducts slots) (Universal.verifyGkrGrandProducts slots) Eq := by
  have pair (sel : Val) (a b : List Val × List Val) : FixedBuild (Mux.mux a sel b) :=
    Mux.prod_topology (fun _ _ => Mux.list_topology (fun _ _ => Mux.val_topology ..) _ _)
      (fun _ _ => Mux.list_topology (fun _ _ => Mux.val_topology ..) _ _) _ _
  have scalar := scalar_topology.toU KeepsUnits.nextScalar
  unfold Universal.verifyGkrGrandProducts
  refine scalar.bindEq fun _ => scalar.bindEq fun _ => sampleU_topology.bindEq fun _ =>
    (WalkPairU.liftEq (polyEval_topology ..)).bindEq fun _ => (WalkPairU.liftEq (add_topology ..)).bindEq fun _ =>
      (switched_pairU _ _ (childrenU_topology ..) fun _ => pair _ _ _).bindEq fun _ =>
        (switched_pairU _ _ (childrenU_topology ..) fun _ => pair _ _ _).bindEq fun ⟨_, _⟩ => ?_
  exact (WalkPairU.forInEq _ _ fun _ _ => (switched_pairU _ _ (layerU_topology ..) fun _ => pair _ _ _).bindEq
    fun ⟨_, _⟩ => StatePair.pure rfl).bindEq fun _ => StatePair.pure rfl

end VerifierCircuit.Proof
