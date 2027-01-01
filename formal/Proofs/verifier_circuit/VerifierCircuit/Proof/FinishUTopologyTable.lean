module

public import VerifierCircuit.Proof.FinishUTopologyBus
import Batteries.Control.Lemmas

/-! # Topology of the table sumcheck of a range

The table sumcheck reads the sizes of the class only through the masks and the largest values of the height one-hots,
and both read a one-hot only through its least value and its entries. Two runs from sizes that agree up to their hint
values run one program, which records one topology for any hints and gives the same rows.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanPCS.Spec.Verifier (Table)

private theorem constraints_fixed (t : Table) (cs : List Val) : FixedBuild (constraints t cs) := by
  unfold constraints
  repeat first | exact Mirrors.pure rfl | apply add_topology | apply mul_topology | apply Mirrors.bindEq | intro x
               | split

theorem evaluate_fixed (f : SymForm) (vs : List Val) : FixedBuild (f.evaluate vs) :=
  Mirrors.foldEq _ _ fun ⟨m, c⟩ a =>
    (Mirrors.foldEq m c fun j v => mul_topology v vs[j]!).bindEq fun v => add_topology a v

/-- Two runs of the table sumcheck from sizes that agree up to their hint values record one topology for any hints
and give the same rows. -/
theorem tableSumcheckU_topology (tables : List Table) {a b : Counts} (counts : Erase.counts a = Erase.counts b)
    (busForms : Array (Array SymForm)) (constraintPowers formPowers equalityPoint : List Val) (target : Val) :
    WalkPairU (Universal.tableSumcheck tables a busForms constraintPowers formPowers equalityPoint target)
      (Universal.tableSumcheck tables b busForms constraintPowers formPowers equalityPoint target) Eq := by
  have heights : a.heights.map Erase.oneHot = b.heights.map Erase.oneHot := congrArg Counts.heights counts
  have masks (hs : List OneHot) : hs.mapM OneHot.mask = (hs.map Erase.oneHot).mapM OneHot.mask := by
    rw [List.mapM_map]; rfl
  have highs (hs : List OneHot) : hs.map OneHot.high = (hs.map Erase.oneHot).map OneHot.high := by
    rw [List.map_map]; rfl
  have scalars (n : Nat) := (scalars_topology n).toU (KeepsUnits.nextScalars n)
  have lift {α : Type} {f : Build α} (h : FixedBuild f) := WalkPairU.liftEq h
  unfold Universal.tableSumcheck
  rw [masks a.heights, highs a.heights, heights, ← masks, ← highs]
  dsimp only
  refine (lift (Mirrors.mapListEq _ fun _ => mask_topology _)).bindEq fun _ => ?_
  refine (lift (Mirrors.mapListEq _ fun _ => ?_)).bindEq fun _ => ?_
  · split
    · exact .pure rfl
    · exact (Mirrors.mapListEq _ fun _ => add_topology ..).bindEq fun _ => (product_topology _).bindEq fun _ =>
        add_topology ..
  refine (switchedSumcheckU_topology ..).bindEq fun _ => ?_
  refine (WalkPairU.forInEq _ _ fun _ _ => (lift (add_topology ..)).bindEq fun _ =>
    (lift (add_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
      (lift (add_topology ..)).bindEq fun _ => (WalkPairU.forInEq _ _ fun _ _ =>
        (lift (mux_topology ..)).bindEq fun _ => (lift (mul_topology ..)).bindEq fun _ =>
          StatePair.pure rfl).bindEq fun _ => StatePair.pure rfl).bindEq fun _ => ?_
  refine (WalkPairU.mapListEq _ fun _ => (lift (busMasked_topology ..)).bindEq fun _ =>
    (scalars _).bindEq fun _ => StatePair.pure rfl).bindEq fun _ => ?_
  refine (WalkPairU.forInEq _ _ fun _ _ => (lift (constraints_fixed ..)).bindEq fun _ =>
    (lift (dot_topology ..)).bindEq fun _ =>
      (lift (Mirrors.mapListEq _ fun _ => evaluate_fixed ..)).bindEq fun _ =>
        (lift (dot_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
          (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
            StatePair.pure rfl).bindEq fun _ => ?_
  exact (lift (assertEq_topology ..)).bindEq fun _ => StatePair.pure rfl

end VerifierCircuit.Proof
