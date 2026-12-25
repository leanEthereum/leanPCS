-- New here: the honest relations' column terms are placed (completeness, the batch's reading).
module

public import Pi1.Complete.Glue.Placed.Walk
public import Pi1.Complete.Glue.Terms
import Pi1.Complete.Core.Batch.Good.Sizes
import Pi1.Ids.EvalShapes
import Pi1.Basic

/-!
# The honest relations' column terms are placed

**`termsPlaced`**: `TermsPlaced` (`Terms.lean`). At a reference shape's sizes, the trace's shape has the reference
shape's main and heap facts (`MainShape`, `HeapOK`, transported by the sizes: `mainShape_congr`, `heapOK_congr`), so
every honest relation's column term is listed in its commitment's column list with its variables
(`relationsWith_placed`), hence has aligned blocks in the commitment's layout, which is the reference shape's
(`colBlocks_of_colIn`, `layoutsOf_congr`), and a point of at least the layout's variables for it (`lv_le_colV`). So
**`coreFacts_of_rel`**: the deterministic core from the relations at `t` alone.
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Glue.Placed

theorem constraintVars_congr {X S : Shape} (h1 : X.logMemory = S.logMemory) (h3 : X.heights = S.heights) :
    X.constraintVars = S.constraintVars := by
  unfold Shape.constraintVars; rw [h1, h3]

theorem digitCount_congr {X S : Shape} (h1 : X.logMemory = S.logMemory) (h2 : X.logBytecode = S.logBytecode)
    (h3 : X.heights = S.heights) : digitCount X = digitCount S := by
  unfold digitCount; rw [Pi1.heap_congr h1 h2 h3, constraintVars_congr h1 h3]

/-- The main facts depend on the sizes only. -/
theorem mainShape_congr {X S : Shape} (h1 : X.logMemory = S.logMemory) (h2 : X.logBytecode = S.logBytecode)
    (h3 : X.heights = S.heights) (h : MainShape S) : MainShape X := by
  have hn := digitCount_congr h1 h2 h3
  have hp := Pi1.heap_congr h1 h2 h3
  exact ⟨by rw [h3]; exact h.h6, by rw [hn, h1]; exact h.lm, by rw [hn, h2]; exact h.lb,
    fun o ho ↦ by rw [hn, h3]; exact h.heights o ho, fun b hb ↦ h.blocks b (by rw [← hp]; exact hb)⟩

/-- The heap's facts depend on the sizes only. -/
theorem heapOK_congr {X S : Shape} (h1 : X.logMemory = S.logMemory) (h2 : X.logBytecode = S.logBytecode)
    (h3 : X.heights = S.heights) (h : HeapOK S) : HeapOK X := by
  have hn := digitCount_congr h1 h2 h3
  have hp := Pi1.heap_congr h1 h2 h3
  have hc := Pi1.constraintCount_congr h1 h3
  exact ⟨fun b hb ↦ by rw [hp] at hb ⊢; exact h.blocks_r b hb,
    fun b hb e he ↦ by rw [hn]; rw [hp] at hb; exact h.sizes b hb e he,
    fun e he ↦ by rw [hn]; rw [hc] at he; exact h.cq e he⟩

/-- **`TermsPlaced`.** -/
theorem termsPlaced : TermsPlaced := by
  intro S hS trace h1 h2 h3 program c2 c beta gamma t r hr tm htm hcol
  set X := trace.shape
  have hE := evalShape_of ⟨S, program⟩ hS
  have hM : MainShape X := mainShape_congr h1 h2 h3 hE.main
  have hH : HeapOK X := heapOK_congr h1 h2 h3 hE.heap
  have hα : (busSquares c 4).length = 4 := by simp [busSquares]
  obtain ⟨⟨cc, hcc⟩, hT⟩ := relationsWith_placed hM hH trace.publicInput (busSquares c 4) hα beta gamma t _ r hr
  have hcomm : tm.column.commitment = r.commitment := commitment_of hcc tm htm
  obtain ⟨hin, hlen⟩ := hT tm htm hcol
  have hlay : Sound.Code.layoutOf (layoutsOf S) r.commitment = Pi1.Ids.layoutOf X r.commitment := by
    rw [← Pi1.Complete.Good.layoutsOf_congr h1 h2 h3]; rfl
  refine ⟨hcomm, ?_, ?_⟩
  · rw [hlay, ← hcomm]
    exact colBlocks_of_colIn hin
  · rw [hlay]
    exact (lv_le_colV X _ _).trans hlen

/-- **The deterministic core from the relations at `t`.** -/
theorem coreFacts_of_rel (hrel : RelationsAtT) : CoreFacts Bad := coreFacts_of_placed hrel termsPlaced

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.termsPlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.termsPlaced

/-- info: 'Pi1.Complete.Glue.coreFacts_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_rel
