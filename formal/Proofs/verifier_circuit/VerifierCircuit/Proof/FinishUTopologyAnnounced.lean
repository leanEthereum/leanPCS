module

public import VerifierCircuit.Proof.FinishUTopologyStacking
import Batteries.Control.Lemmas

/-! # Topology of the announced sizes

The WHIR ladder of like one-hots agrees up to the values of its one-hots (`ladderNew_topology`). The sizes of a class
from like one-hots are like (`countsNew_topology`). The read of the announced sizes records the same cells for each
class that the hints announce, and its sizes are like and its row bits the same (`readAnnouncedU_topology`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

theorem pick_erase (ladder : Whir.Ladder) (value : Whir.Config → Val) :
    (Erase.ladder ladder).pick value = ladder.pick value := rfl

theorem masks_erase (ladder : Whir.Ladder) (count : Whir.Config → Option Nat) :
    (Erase.ladder ladder).masks count = ladder.masks count := rfl

/-- A selection of the ladder records a topology that the hints do not change. -/
theorem pick_topology (ladder : Whir.Ladder) (value : Whir.Config → Val) : FixedBuild (ladder.pick value) := by
  unfold Whir.Ladder.pick
  repeat first | apply select_topology | exact .pure rfl | apply Mirrors.forInEq | apply Mirrors.bindEq | intro x |
    dsimp only | split

theorem masks_topology (ladder : Whir.Ladder) (count : Whir.Config → Option Nat) :
    FixedBuild (ladder.masks count) :=
  Mirrors.mapListEq _ fun _ => pick_topology _ _

private theorem ladder_parts {a b : Whir.Ladder} (h : Erase.ladder a = Erase.ladder b) :
    a.configs = b.configs ∧ Erase.oneHot a.stack = Erase.oneHot b.stack ∧ Erase.oneHot a.rate = Erase.oneHot b.rate ∧
      a.pick = b.pick ∧ a.masks = b.masks := by
  refine ⟨by have e := congrArg Whir.Ladder.configs h; exact e, by have e := congrArg Whir.Ladder.stack h; exact e,
    by have e := congrArg Whir.Ladder.rate h; exact e, ?_, ?_⟩
  · funext v; rw [← pick_erase a, h, pick_erase]
  · funext v; rw [← masks_erase a, h, masks_erase]

/-- A level of like ladders records the same cells and agrees up to the value of its height. -/
theorem level_topology {a b : Whir.Ladder} (h : Erase.ladder a = Erase.ladder b) (level : Nat) (heights : List Val) :
    SameRuns (a.level level heights) (b.level level heights) (fun x y => Erase.level x = Erase.level y) := by
  obtain ⟨configs, stack, rate, pick, masks⟩ := ladder_parts h
  unfold Whir.Ladder.level Whir.Ladder.top
  simp only [configs, OneHot.low_like stack, OneHot.low_like rate, pick, masks]
  apply SameRuns.bind (fixed_option _).sameRuns; rintro top _ rfl
  apply SameRuns.bind (Mirrors.forInEq _ _ fun _ _ => (Mirrors.guard _).bindEq fun _ => (Mirrors.guard _).bindEq
    fun _ => .pure rfl).sameRuns
  rintro counts _ rfl
  apply SameRuns.bind (pick_topology _ _).sameRuns; rintro active _ rfl
  apply SameRuns.bind (pick_topology _ _).sameRuns; rintro last _ rfl
  apply SameRuns.bind (pick_topology _ _).sameRuns; rintro next _ rfl
  apply SameRuns.bind (masks_topology _ _).sameRuns; rintro samples _ rfl
  apply SameRuns.bind (masks_topology _ _).sameRuns; rintro queries _ rfl
  apply SameRuns.bind (masks_topology _ _).sameRuns; rintro ood _ rfl
  apply SameRuns.bind (masks_topology _ _).sameRuns; rintro blocks _ rfl
  apply SameRuns.pure; rfl

/-- The ladder of like one-hots records the same cells and agrees up to the values of its one-hots. -/
theorem ladderNew_topology {stack stack' rate rate' lanes lanes' : OneHot}
    (hs : Erase.oneHot stack = Erase.oneHot stack') (hr : Erase.oneHot rate = Erase.oneHot rate')
    (hl : Erase.oneHot lanes = Erase.oneHot lanes') (configs : List (List Whir.Config)) :
    SameRuns (Whir.Ladder.new stack rate lanes configs) (Whir.Ladder.new stack' rate' lanes' configs)
      (fun a b => Erase.ladder a = Erase.ladder b) := by
  unfold Whir.Ladder.new
  simp only [← OneHot.entries_like hs, ← OneHot.low_like hs, ← OneHot.entries_like hr, ← OneHot.low_like hr]
  apply SameRuns.bind (Mirrors.guard _).sameRuns; rintro _ _ rfl
  apply SameRuns.bind (fixed_option _).sameRuns; rintro top _ rfl
  apply SameRuns.bind (Mirrors.forInEq _ _ fun _ _ => ?_).sameRuns
  · rintro _ _ rfl
    apply SameRuns.bind (Mirrors.forInEq _ _ fun _ _ => ?_).sameRuns
    · rintro heights _ rfl
      have like : Erase.ladder ⟨stack, rate, lanes, configs, [], []⟩ =
          Erase.ladder ⟨stack', rate', lanes', configs, [], []⟩ := by
        simp only [Erase.ladder, hs, hr, hl]
      apply SameRuns.bind (fixed_option _).sameRuns; rintro top' _ rfl
      apply SameRuns.bind (SameRuns.mapM (X := Eq) (fun i _ e => by subst e; exact level_topology like i heights)
        (List.forall₂_same.mpr fun _ _ => rfl))
      intro levels levels' hlevels
      rw [(ladder_parts like).2.2.2.2]
      apply SameRuns.bind (masks_topology _ _).sameRuns; rintro rounds _ rfl
      apply SameRuns.pure
      simp only [Erase.ladder, hs, hr, hl, Erase.map_of_forall₂ hlevels]
    · repeat first | exact .pure rfl | apply fixed_option | apply mul_topology | apply add_topology |
        apply Mirrors.forInEq | apply Mirrors.bindEq | intro x
  · repeat first | exact .pure rfl | apply fixed_option | apply Mirrors.guard | apply Mirrors.forInEq |
      apply Mirrors.bindEq | intro x

/-- The sizes of a class from like one-hots are like, where the stack log is below 64. -/
theorem countsNew_topology {memory memory' rate rate' : OneHot} {heights heights' : List OneHot}
    (hm : Erase.oneHot memory = Erase.oneHot memory') (hh : heights.map Erase.oneHot = heights'.map Erase.oneHot)
    (hr : Erase.oneHot rate = Erase.oneHot rate') (l : LeanVM.Protocol.Verifier.Layout) (small : l.stackLog < 64) :
    SameRuns (Counts.new memory heights rate l) (Counts.new memory' heights' rate' l) CountsLike := by
  unfold Counts.new
  apply SameRuns.bind (stackingNew_topology hm hh l small); intro st st' hst
  have hstack : Erase.oneHot st.stack = Erase.oneHot st'.stack := by have e := congrArg Stacking.stack hst.2; exact e
  have hlanes : Erase.oneHot st.lanes = Erase.oneHot st'.lanes := by have e := congrArg Stacking.lanes hst.2; exact e
  simp only [← OneHot.low_like hstack, ← OneHot.high_like hstack, ← OneHot.low_like hr, ← OneHot.high_like hr]
  apply SameRuns.bind (Mirrors.mapListEq _ fun _ => Mirrors.mapListEq _ fun _ =>
    (fixed_option _).bindEq fun _ => .pure rfl).sameRuns
  rintro configs _ rfl
  apply SameRuns.bind (ladderNew_topology hstack hr hlanes configs); intro ld ld' hld
  apply SameRuns.pure
  exact ⟨hst.1, by simp only [Erase.counts, hm, hh, hr, hst.2, hld]⟩

private theorem zip_like {α : Type} (xs : List α) {hs hs' : List OneHot}
    (h : hs.map Erase.oneHot = hs'.map Erase.oneHot) (fs : List Nat) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ Erase.oneHot a.2.1 = Erase.oneHot b.2.1 ∧ a.2.2 = b.2.2)
      (xs.zip (hs.zip fs)) (xs.zip (hs'.zip fs)) := by
  induction xs generalizing hs hs' fs with
  | nil => exact .nil
  | cons x xs ih =>
    cases hs <;> cases hs' <;> cases fs <;> simp only [List.map_nil, List.map_cons, reduceCtorEq,
      List.cons.injEq] at h
    all_goals first | exact .nil | exact .cons ⟨rfl, h.1, rfl⟩ (ih h.2 _)

/-- The read of the announced sizes records the same cells for any announced class. Its sizes are like and its row
bits the same, where the stack log of the layout is below 64. -/
theorem readAnnouncedU_topology (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (small : l.stackLog < 64) :
    WalkPairU (Universal.readAnnounced l r) (Universal.readAnnounced l r)
      (fun a b => CountsLike a.1 b.1 ∧ a.2 = b.2) := by
  unfold Universal.readAnnounced
  apply (FixedWalk.toU (FixedWalk.mapList _ fun _ => scalar_topology) (KeepsUnits.nextScalars _)).bindEq
  intro announced
  apply (StatePair.lift (find_topology r announced l.bytecode)).bind; intro o o' _
  dsimp only
  cases o <;> cases o' <;> (try apply reject_left) <;> (try apply reject_right) <;> simp only [pure_bind]
  all_goals
    apply StatePair.bind (R := fun a b => Erase.oneHot a = Erase.oneHot b)
      ((StatePair.lift (oneHotNew_topology _ _ _ _)).bind fun a b hab => by
        rw [OneHot.select_like hab]
        exact (StatePair.lift (select_topology _ _).sameRuns).bindEq fun _ =>
          (StatePair.lift (assertEq_topology _ _).sameRuns).bindEq fun _ => StatePair.pure hab)
    intro memory memory' hm
    apply StatePair.bind (R := fun a b => Erase.oneHot a = Erase.oneHot b)
      ((StatePair.lift (oneHotNew_topology _ _ _ _)).bind fun a b hab => by
        rw [OneHot.select_like hab]
        exact (StatePair.lift (select_topology _ _).sameRuns).bindEq fun _ =>
          (StatePair.lift (assertEq_topology _ _).sameRuns).bindEq fun _ => StatePair.pure hab)
    intro rate rate' hr
    apply StatePair.bind (StatePair.mapM (X := Eq) (Q := fun a b => Erase.oneHot a = Erase.oneHot b)
      (fun t _ e => by subst e; exact StatePair.lift (oneHotNew_topology _ _ _ _))
      (List.forall₂_same.mpr fun _ _ => rfl))
    intro heights heights' hh
    have hmap := Erase.map_of_forall₂ hh
    apply StatePair.bind (StatePair.mapEq (fun x y rel => ?_) (zip_like _ hmap _))
    · intro rows _ rfl
      apply (StatePair.lift (countsNew_topology hm hmap hr l small)).bind; intro counts counts' hc
      exact StatePair.pure ⟨hc, rfl⟩
    · obtain ⟨count, height, floor⟩ := x
      obtain ⟨count', height', floor'⟩ := y
      obtain ⟨rfl, he, rfl⟩ := rel
      dsimp only
      rw [← rowCount_erase count height', ← he, rowCount_erase]
      exact StatePair.lift (rowCountU_topology _ _ _).sameRuns
end VerifierCircuit.Proof
