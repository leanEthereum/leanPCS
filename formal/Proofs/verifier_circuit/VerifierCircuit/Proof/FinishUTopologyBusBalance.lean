module

public import VerifierCircuit.Proof.FinishUTopologyBus
public import VerifierCircuit.Proof.FinishUTopologyPlacements
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishUTopologyTable

/-! # Topology of the bus balance of a range

The bus balance reads the sizes of the class only through the one-hots of the memory, the heights and the bus depth,
and reads each of them only through its least value and its entries. It reads the placements through the selectors of
the bus sides, which give the same selectors for two placements with like kappas. Two runs from sizes that agree up to
their hint values and from like placements record one topology for any hints and give the same result.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)

/-- The padding weights of the tables do not read the values of the height one-hots. -/
private theorem pads_erase (rows : List (List Val)) (point : List Val) (heights : List OneHot) :
    (rows.zip (heights.map Erase.oneHot)).mapM (m := Build)
      (fun (bs, h) => do paddingWeight (← Bus.masked point (← h.mask)) bs) =
      (rows.zip heights).mapM (fun (bs, h) => do paddingWeight (← Bus.masked point (← h.mask)) bs) := by
  rw [List.zip_map_right, List.mapM_map]
  rfl

private theorem addTerms_fixed (f : SymForm) (ts : List (List Nat × Val)) (w : Val) : FixedBuild (f.addTerms ts w) :=
  Mirrors.foldEq _ _ fun _ _ => (mul_topology _ _).bindEq fun _ => (add_topology _ _).bindEq fun _ => .pure rfl

/-- Two runs of the bus balance from sizes that agree up to their hint values and from like placements record one
topology for any hints and give the same result. -/
theorem verifyBusBalanceU_topology (l : Layout) {a b : Counts} (counts : Erase.counts a = Erase.counts b)
    {p q : Placements} (placements : PlacementsLike p q) (rows : List (List Val)) (input : Digest) :
    WalkPairU (Universal.verifyBusBalance l a p rows input) (Universal.verifyBusBalance l b q rows input) Eq := by
  have depth : Erase.oneHot a.stacking.depth = Erase.oneHot b.stacking.depth := congrArg (·.stacking.depth) counts
  have memory : a.memory.mask = b.memory.mask := OneHot.mask_like (congrArg Counts.memory counts)
  have heights : a.heights.map Erase.oneHot = b.heights.map Erase.oneHot := congrArg Counts.heights counts
  have scalar := scalar_topology.toU KeepsUnits.nextScalar
  have lift {α : Type} {f : Build α} (h : FixedBuild f) := WalkPairU.liftEq h
  unfold Universal.verifyBusBalance
  rw [memory]
  refine ((samples_topology _).toU (KeepsUnits.samples _)).bindEq fun _ =>
    (lift (kernel_topology _)).bindEq fun _ => sampleU_topology.bindEq fun _ =>
    (StatePair.lift (gkrSlotsU_topology depth)).bind fun _ _ e => e ▸ (grandProductsU_topology _).bindEq
      fun ⟨_, point, _⟩ => ?_
  dsimp only
  rw [← pads_erase rows point, heights, pads_erase]
  refine (lift (assertNonzero_topology _)).bindEq fun _ => (lift (mask_topology _)).bindEq
    fun _ => (lift (busMasked_topology ..)).bindEq fun _ =>
      ((scalars_topology 3).toU (KeepsUnits.nextScalars 3)).bindEq fun _ => scalar.bindEq fun _ =>
        scalar.bindEq fun _ => (lift (index_topology _)).bindEq fun _ =>
          (lift (index_topology _)).bindEq fun _ => scalar.bindEq fun _ => ?_
  refine (lift (Mirrors.mapListEq _ fun ⟨_, _⟩ => (add_topology ..).bindEq fun _ =>
    (mul_topology ..).bindEq fun _ => (mul_topology ..).bindEq fun _ => add_topology ..)).bindEq fun _ =>
      (lift (index_topology _)).bindEq fun _ => ?_
  refine (lift (Mirrors.mapListEq _ fun ⟨_, _⟩ => (mask_topology _).bindEq fun _ =>
    (busMasked_topology ..).bindEq fun _ => padding_topology ..)).bindEq fun _ => ?_
  refine StatePair.bindEq ?_ fun _ => StatePair.bindEq ?_ fun _ => ?_
  iterate 2
    exact (lift (dot_topology ..)).bindEq fun _ => (lift (dot_topology ..)).bindEq fun _ =>
      (lift (dot_topology ..)).bindEq fun _ => (lift (dot_topology ..)).bindEq fun _ =>
        (lift (add_topology ..)).bindEq fun _ => StatePair.pure rfl
  refine (StatePair.loop (X := Eq) (P := fun c d => c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ PlacementsLike c.2.2 d.2.2)
    (List.forall₂_same.mpr fun _ _ => rfl) ⟨rfl, rfl, placements⟩ ?_).bind ?_
  · rintro x _ rfl ⟨t, f, pl⟩ ⟨_, _, pl'⟩ ⟨rfl, rfl, like⟩
    refine (StatePair.lift ((busSelectors_topology x.2 point).run like)).bind
      fun ⟨sel, next⟩ ⟨_, next'⟩ ⟨e, like'⟩ => ?_
    obtain rfl : sel = _ := e
    refine (lift (Mirrors.mapListEq _ fun _ => add_topology _ _)).bindEq fun _ =>
      (lift (dot_topology ..)).bindEq fun _ => (WalkPairU.forInEq _ _ fun _ _ => ?_).bindEq fun _ => ?_
    · refine (WalkPairU.forInEq _ _ fun _ _ => (lift (addTerms_fixed ..)).bindEq fun _ =>
        StatePair.pure rfl).bindEq fun _ => ?_
      exact (lift (addTerms_fixed ..)).bindEq fun _ => (lift (mul_topology ..)).bindEq fun _ =>
        (lift (evaluate_fixed ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
          (lift (mul_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
            StatePair.pure rfl
    · exact (lift (sum_topology _)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
        (lift (add_topology ..)).bindEq fun _ => (lift (add_topology ..)).bindEq fun _ =>
          (lift (add_topology ..)).bindEq fun _ => StatePair.pure (.yield ⟨rfl, rfl, like'⟩)
  · rintro ⟨t, f, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, -⟩
    exact StatePair.pure rfl

end VerifierCircuit.Proof
