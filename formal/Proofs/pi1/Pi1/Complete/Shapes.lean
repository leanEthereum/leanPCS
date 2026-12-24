-- New here: π1-rec4's commitments' shapes and their calls at the reference shapes.
module

public import Spec.Pi1.Prover
public import Spec.Pi1.Data.Shapes
public import Security.Pi1
public import PcsUse.Cost
public import Pi1.Sound.Link.Shapes

/-!
# The commitments' shapes at the reference shapes

`C1`'s and the setup's shapes at the reference (128 signatures) and benchmark (8) shapes, evaluated: `C1` has `2^23`
words at 8 signatures and `2^27` at 128, the setup `2^23` at both; each valid. Their commitments' and openings' calls
(`LeanPcs.Zk.Masked.Calls.commitCost`, `openCost`), bounded.
-/

@[expose] public section

namespace Pi1.Complete

open Spec Spec.Pi1 Spec.Pi1.Prover LeanPcs.Zk.Masked.Calls

/-- `C1`'s shape at `bench8` is `⟨23, 1⟩`. -/
theorem c1Shape_bench8 : c1Shape Data.bench8 = ⟨23, 1⟩ := by
  unfold c1Shape; rw [Pi1.Sound.Link.c1Vars_bench8]; rfl

/-- `C1`'s shape at `reference` is `⟨27, 1⟩`. -/
theorem c1Shape_reference : c1Shape Data.reference = ⟨27, 1⟩ := by
  unfold c1Shape; rw [Pi1.Sound.Link.c1Vars_reference]; rfl

/-- The setup's shape at `bench8` is `⟨23, 1⟩`. -/
theorem setupShape_bench8 : setupShape Data.bench8 = ⟨23, 1⟩ := by
  unfold setupShape; rw [Pi1.Sound.Link.setupVars_bench8]; rfl

/-- The setup's shape at `reference` is `⟨23, 1⟩`. -/
theorem setupShape_reference : setupShape Data.reference = ⟨23, 1⟩ := by
  unfold setupShape; rw [Pi1.Sound.Link.setupVars_reference]; rfl

/-- The shape `⟨23, 1⟩` is valid. -/
theorem valid_23 : (⟨23, 1⟩ : LeanPcs.Shape).Valid := by decide

/-- The shape `⟨27, 1⟩` is valid. -/
theorem valid_27 : (⟨27, 1⟩ : LeanPcs.Shape).Valid := by decide

/-- Committing at `⟨23, 1⟩` costs at most `2^21`. -/
theorem commitCost_23 : commitCost ⟨23, 1⟩ ≤ 2 ^ 21 := by decide +kernel

theorem commitCost_27 : commitCost ⟨27, 1⟩ ≤ 2 ^ 25 := by decide +kernel

/-- Opening at `⟨23, 1⟩` costs at most `2^31`. -/
theorem openCost_23 : openCost LeanVM.Prover.grindTries ⟨23, 1⟩ ≤ 2 ^ 31 := by decide +kernel

theorem openCost_27 : openCost LeanVM.Prover.grindTries ⟨27, 1⟩ ≤ 2 ^ 31 := by decide +kernel

/-- **At each reference shape**: `C1`'s and the setup's shapes valid, their commitments within `2^25` calls,
`C1`'s opening within `2^31`. -/
theorem shapes_facts (s : Shape) (hs : s ∈ Security.Pi1.shapes) :
    (c1Shape s).Valid ∧ (setupShape s).Valid ∧ commitCost (setupShape s) ≤ 2 ^ 25 ∧
      commitCost (c1Shape s) ≤ 2 ^ 25 ∧ openCost LeanVM.Prover.grindTries (c1Shape s) ≤ 2 ^ 31 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [c1Shape_reference, setupShape_reference]
    exact ⟨valid_27, valid_23, commitCost_23.trans (by norm_num), commitCost_27, openCost_27⟩
  · rw [c1Shape_bench8, setupShape_bench8]
    exact ⟨valid_23, valid_23, commitCost_23.trans (by norm_num), commitCost_23.trans (by norm_num), openCost_23⟩

end Pi1.Complete

end

/-- info: 'Pi1.Complete.shapes_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.shapes_facts
