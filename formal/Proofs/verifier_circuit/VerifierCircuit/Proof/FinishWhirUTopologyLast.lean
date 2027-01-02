module

public import VerifierCircuit.Proof.FinishUTopologyBusSumcheck
import Batteries.Control.Lemmas

/-! # Topology of the WHIR verification of a range

The checks after the levels read the ladder only through its rounds and its selections, which do not read the values
of its one-hots (`lastU_topology`). Two openings that agree up to those values and whose weight programs record one
topology give two runs of `verifyWhir` with one topology, the same fold challenges and related pools
(`verifyWhirU_geometry`, the twin of `whir_geometry`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Two openings with the same root and target, ladders that agree up to the values of their one-hots, and weight
programs that record one topology. -/
structure OpeningGeometryU (a b : Universal.Opening) : Prop where
  root : a.root = b.root
  ladder : Erase.ladder a.ladder = Erase.ladder b.ladder
  target : a.target = b.target
  basis : ∀ xs, SameRuns (a.basis xs) (b.basis xs) Eq

/-- The vector of the class does not read the values of the one-hots of the ladder. -/
theorem Ladder.select_erase (ladder : Ladder) (candidate : Config → List Val) :
    (Erase.ladder ladder).select candidate = ladder.select candidate := rfl

private theorem pick_fixed (ladder : Ladder) (value : Config → Val) : FixedBuild (ladder.pick value) := by
  unfold Ladder.pick
  repeat first | apply OneHot.select_topology | exact .pure rfl | apply Mirrors.forInEq | apply Mirrors.bindEq |
    dsimp only | split | intro _

private theorem select_fixed (ladder : Ladder) (candidate : Config → List Val) :
    FixedBuild (ladder.select candidate) :=
  Mirrors.mapListEq _ fun _ => pick_fixed _ _

/-- The checks after the levels record one topology for two openings whose ladders agree up to the values of their
one-hots and whose weight programs record one topology. -/
theorem lastU_topology (state : FoldState) {a b : Universal.Opening}
    (ladder : Erase.ladder a.ladder = Erase.ladder b.ladder) (basis : ∀ xs, SameRuns (a.basis xs) (b.basis xs) Eq) :
    WalkPairU (state.last a) (state.last b) Eq := by
  have rounds : b.ladder.rounds = a.ladder.rounds := (congrArg Ladder.rounds ladder).symm
  have select : b.ladder.select = a.ladder.select := funext fun f => by
    rw [← Ladder.select_erase b.ladder, ← ladder, Ladder.select_erase]
  unfold FoldState.last
  dsimp only
  rw [rounds, select]
  refine (WalkPairU.forInEq _ _ fun _ _ => (WalkPairU.liftEq (novelEval_topology _ _)).bindEq fun _ =>
    (WalkPairU.liftEq (assertEq_topology _ _)).bindEq fun _ => StatePair.pure rfl).bindEq fun _ => ?_
  refine (switchedSumcheckU_topology _ _ _).bindEq fun _ => (WalkPairU.liftEq (select_fixed _ _)).bindEq fun point =>
    (WalkPairU.liftEq (select_fixed _ _)).bindEq fun _ => (StatePair.lift (basis _)).bindEq fun _ => ?_
  exact (WalkPairU.liftEq (Mirrors.foldEq _ _ fun g acc => (glued_topology g point).bindEq fun v =>
    add_topology acc v)).bindEq fun _ => (WalkPairU.liftEq (add_topology _ _)).bindEq fun _ =>
      (WalkPairU.liftEq (mle_topology _ _)).bindEq fun _ => (WalkPairU.liftEq (mul_topology _ _)).bindEq fun _ =>
        WalkPairU.liftEq (assertEq_topology _ _)

/-- The sizes of the pool do not read the values of the one-hots of the ladder. -/
theorem Ladder.pool_erase (ladder : Ladder) : (Erase.ladder ladder).pool = ladder.pool := by
  simp only [Ladder.pool, Erase.ladder, List.map_map, List.length_map]
  rfl

private theorem new_erase (o : Universal.Opening) :
    FoldState.new { o with ladder := Erase.ladder o.ladder } = FoldState.new o := by
  simp only [FoldState.new, Erase.ladder, List.filter_map, List.map_map]
  rfl

private theorem new_eq {a b : Universal.Opening} (opening : OpeningGeometryU a b) :
    FoldState.new a = FoldState.new b := by
  rw [← new_erase a, ← new_erase b, opening.ladder]
  simp only [FoldState.new, opening.root, opening.target]

theorem guard_pair (p : Prop) [Decidable p] : WalkPairU (guard p : Walk Unit) (guard p) Eq := by
  by_cases h : p
  · simpa [h] using StatePair.pure (S := SameTranscriptU) (rfl : () = ())
  · simpa [h] using (StatePair.failure : WalkPairU (failure : Walk Unit) failure Eq)

/-- Two openings that agree up to the values of the one-hots of their ladders and whose weight programs record one
topology give two runs of `verifyWhir` with one topology, the same fold challenges and related pools, for any hints.
-/
theorem verifyWhirU_geometry {merkle : Openings} {Same : merkle.Pool → merkle.Pool → Prop}
    (geometry : OpeningsTopology merkle Same) {a b : Universal.Opening} (opening : OpeningGeometryU a b) :
    WalkPairU (verifyWhir merkle a) (verifyWhir merkle b) fun x y => x.1 = y.1 ∧ Same x.2 y.2 := by
  have length : b.ladder.levels.length = a.ladder.levels.length := by
    simpa [Erase.ladder] using (congrArg (List.length ∘ Ladder.levels) opening.ladder).symm
  have pool : b.ladder.pool = a.ladder.pool := by
    rw [← Ladder.pool_erase b.ladder, ← opening.ladder, Ladder.pool_erase]
  unfold verifyWhir
  have empty : b.ladder.levels.isEmpty = a.ladder.levels.isEmpty :=
    Bool.eq_iff_iff.mpr (by rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, length])
  rw [empty, length, pool, ← new_eq opening]
  refine (guard_pair _).bindEq fun _ => ?_
  refine StatePair.bind (StatePair.fold (X := Eq) (List.forall₂_same.mpr fun _ _ => rfl)
    (P := fun x y => x.1 = y.1 ∧ Same x.2 y.2) ⟨rfl, geometry.default⟩ ?_) ?_
  · rintro ⟨state, p⟩ ⟨_, q⟩ ⟨rfl, same⟩ level _ rfl
    exact levelU_topology geometry state same opening.ladder level
  · rintro ⟨state, p⟩ ⟨_, q⟩ ⟨rfl, same⟩
    exact (lastU_topology state opening.ladder opening.basis).bindEq fun _ => (WalkPairU.optionEq _).bindEq
      fun sizes => (StatePair.lift (geometry.close same sizes)).bind fun _ _ same => StatePair.pure ⟨rfl, same⟩

end VerifierCircuit.Proof
