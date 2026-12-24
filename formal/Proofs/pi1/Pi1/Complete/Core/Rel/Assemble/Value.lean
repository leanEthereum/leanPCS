-- New here: the constraint quotient's value at `t` as the verifier reads it (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.All
public import Pi1.Complete.Core.Rel.Assemble.Chunks

/-!
# The constraint quotient's value at `t`

The value the prover sends for `Q_W` (`valuesAt`'s seventh after the tables', R2's `chunkSum` of `C2`'s constraint
chunks) is the constraint quotient `Q_W = nov 0 36 q` at `t`, `q` `c2Of`'s coefficients (**`constraintValue_eq`**):
the chunks read back (`read_constraint`) on `chunks`' `Desc` sizes (`quotientTerms_eval'`), `Q_W` zero from its count
on (it holds and fits). With R3's coefficient identity this is R8's `hvalue`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof Pi1.Complete.Core.QuotHonest
open Membership.Completeness.Novel (nov)

/-- **A quotient that holds and fits has no coefficient from its count on.** -/
theorem zero_of_fits {q : Quot} (hh : q.holds = true) (hf : q.fits = true) :
    ∀ a, q.count ≤ a → q.novel.getD a 0 = 0 := by
  intro a ha
  unfold Quot.fits at hf
  rw [hh] at hf
  simp only [↓reduceIte, List.all_eq_true, List.mem_range', beq_iff_eq] at hf
  by_cases hs : a < q.novel.size
  · exact hf a ⟨a - q.count, by omega, by omega⟩
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

/-- The constraint count at a deployed shape's sizes. -/
theorem constraintCount_deployed {s shape : Shape} (hs : shape ∈ Security.Pi1.shapes)
    (hh : s.heights = shape.heights) (hlm : s.logMemory = shape.logMemory) :
    Nat.log2 (constraintCount s) ≤ s.logMemory ∧ Nat.log2 (constraintCount s) + 1 ≤ 36 := by
  have hc : constraintCount s = constraintCount shape := by
    unfold constraintCount
    rw [hh, hlm]
  rw [hc, hlm]
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [Pi1.Sound.Link.constraintCount_reference]; decide
  · rw [Pi1.Sound.Link.constraintCount_bench8]; decide

section Value

variable (trace : Trace) (program : Spec.KeccakVm.Program) (c beta gamma t : E) (heap : Array E)

set_option linter.constructorNameAsVariable false in
/-- **The prover's `Q_W` value at `t` is `Q_W(t)`.** -/
theorem constraintValue_eq {publicInput : Bytes} (hF : TraceFacts trace program publicInput)
    (hD : DeployedSizes trace) :
    (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 6 0 =
      (nov 0 36 fun a ↦ (c2Constraint trace (qflockOf trace) gamma).novel.getD a 0).eval t := by
  obtain ⟨shape, hs, hsh, hslm, -⟩ := hD
  obtain ⟨hlog, hlog36⟩ := constraintCount_deployed hs hsh hslm
  have hholds : (c2Constraint trace (qflockOf trace) gamma).holds = true := by
    rw [c2Constraint_eq]; exact (constraint_exact_deployed hF hs hsh hslm gamma).2.2.1
  have hfits : (c2Constraint trace (qflockOf trace) gamma).fits = true := by
    rw [c2Constraint_eq]; exact (constraint_exact_deployed hF hs hsh hslm gamma).2.2.2.1
  have hcount : (c2Constraint trace (qflockOf trace) gamma).count = constraintCount trace.shape := by
    rw [c2Constraint_eq]; rfl
  have hcc : (c2At trace program c beta gamma heap).constraintChunks =
      chunks (c2Constraint trace (qflockOf trace) gamma).count := by
    simp only [c2At, c2Data, c2ConstraintChunks]
  obtain ⟨hdesc, hcover, hle⟩ := chunks_spec (c2Constraint trace (qflockOf trace) gamma).count
  have hsum := sum_chunks_le (c2Constraint trace (qflockOf trace) gamma).count
  have hzero := zero_of_fits hholds hfits
  have hcv : trace.shape.logMemory ≤ trace.shape.constraintVars :=
    le_foldl_max' trace.shape.heights trace.shape.logMemory
  have hn : ∀ e ∈ chunks (c2Constraint trace (qflockOf trace) gamma).count,
      e < max trace.shape.heap.h (trace.shape.constraintVars + 4) + 2 := fun e he ↦ by
    have := hle e he
    rw [hcount] at this
    omega
  have hN : ∀ e ∈ chunks (c2Constraint trace (qflockOf trace) gamma).count, e ≤ 36 := fun e he ↦ by
    have := hle e he; rw [hcount] at this; omega
  have hs36 : ((chunks (c2Constraint trace (qflockOf trace) gamma).count).map (2 ^ ·)).sum ≤ 2 ^ 36 :=
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (by rw [hcount]; omega))
  have hread : ∀ i < (chunks (c2Constraint trace (qflockOf trace) gamma).count).length,
      termValue (hst trace program (c2At trace program c beta gamma heap))
        (term (Column.constraintQuotient i) ((digitsE t (max trace.shape.heap.h
          (trace.shape.constraintVars + 4) + 2)).take
          ((chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0)) 1) =
      (nov 0 ((chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0)
        (fun a ↦ (fun a ↦ (c2Constraint trace (qflockOf trace) gamma).novel.getD a 0)
          (pre (chunks (c2Constraint trace (qflockOf trace) gamma).count) i + a))).eval t := by
    intro i hi
    rw [termValue_term _ _ (fun _ h ↦ by cases h), one_mul]
    show columnAt (stOf trace program (qflockOf trace) (busSquares c 4) beta gamma heap .c2) _ _ = _
    have hgi : (chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0 =
        (chunks (c2Constraint trace (qflockOf trace) gamma).count)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hci : (c2ConstraintChunks trace (qflockOf trace) gamma)[i]? =
        some ((chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0) := by
      rw [hgi]; exact List.getElem?_eq_getElem hi
    rw [c2_column, read_constraint trace program _ _ beta gamma heap hci]
    have hlt := hn _ (List.getElem_mem hi)
    have hdig : ∀ l < (chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0,
        ((digitsE t (max trace.shape.heap.h (trace.shape.constraintVars + 4) + 2)).take
          ((chunks (c2Constraint trace (qflockOf trace) gamma).count).getD i 0)).getD l 0 =
        QuotientSecurity.sq^[l] t := fun l hl ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hl, ← List.getD_eq_getElem?_getD,
        getD_digitsE t (by rw [hgi] at hl; omega)]
    rw [novelE_eval _ _ hdig]
    rfl
  -- R2: the value is the chunk terms' sum
  have h2 := constraintChunks_holds trace program (c2At trace program c beta gamma heap) (digitsAt trace.shape t)
  unfold RelationHolds at h2
  dsimp only at h2
  rw [seven, sevenOf_getD6, ← h2, hcc]
  unfold digitsAt
  generalize chunks (c2Constraint trace (qflockOf trace) gamma).count = cs at hdesc hn hN hs36 hcover hread ⊢
  rw [quotientTerms_eval' (hst trace program (c2At trace program c beta gamma heap)) .constraintQuotient
    cs t 1 (fun a ↦ (c2Constraint trace (qflockOf trace) gamma).novel.getD a 0) hdesc hn hN hs36
    (fun a ha ↦ hzero a (hcover.trans ha)) hread, one_mul]

end Value

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.constraintValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.constraintValue_eq
