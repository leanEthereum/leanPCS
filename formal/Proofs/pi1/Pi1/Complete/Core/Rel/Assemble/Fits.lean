-- New here: every quotient `c2Of` makes fits, at a deployed shape (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Heap
public import Pi1.Complete.Core.Rel.Quot
public import Pi1.Complete.Core.Rel.QuotHonest

/-!
# Every quotient fits

**`fits_of`**: on a trace with its facts at a deployed shape's sizes (`DeployedSizes`) and the honest heap, `c2Of`'s
last check passes (`c2Fits`): the tree quotient (R5's `treeQuotient_honest`), each used block's leaf quotient
(R5's `leafQuotOf_honest`, the table rows between `2^(r−1)` and `2^r`), the constraint quotient (R3's
`constraint_exact_deployed`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open Pi1.Complete.Core.HeapProof Pi1.Complete.Core.Quot Pi1.Complete.Core.QuotHonest

/-- The heap's layout reads only the sizes and the heights. -/
theorem heap_congr {s s' : Shape} (hh : s.heights = s'.heights) (hlm : s.logMemory = s'.logMemory)
    (hlb : s.logBytecode = s'.logBytecode) : s.heap = s'.heap := by
  unfold Shape.heap
  rw [hh, hlm, hlb]

/-- `2^(r − 1) < v` for `r = ⌈log₂ v⌉ ≥ 1`. -/
theorem two_pow_pred_lt {v : Nat} (h : 1 ≤ log2Ceil v) : 2 ^ (log2Ceil v - 1) < v := by
  unfold log2Ceil at h ⊢
  split_ifs at h ⊢ with hv
  · omega
  · have := Nat.log2_self_le (n := v - 1) (by omega)
    simp only [Nat.add_sub_cancel]
    omega

set_option maxRecDepth 100000 in
/-- **The deployed shapes' heaps** (WP-π1s3's evaluated `heap_reference`, `heap_bench8`): heights `2 … 30`, every
block aligned, of at most the heap's height, a used one of `2 … 25`. -/
theorem deployed_heap {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    2 ≤ shape.heap.h ∧ shape.heap.h ≤ 30 ∧ ∀ b ∈ shape.heap.blocks, 2 ^ b.r ∣ b.position ∧ b.r ≤ shape.heap.h ∧
      (b.leaves ≠ .unused → 2 ≤ b.r ∧ b.r ≤ 25) := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [Pi1.Sound.Link.heap_reference]; decide +kernel
  · rw [Pi1.Sound.Link.heap_bench8]; decide +kernel

/-- `c2Of`'s leaf quotient is R5's `leafQuotOf`. -/
theorem c2Leaf_eq (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) (beta : E) (heap : Array E)
    (b : Block) : c2Leaf trace program alphas beta heap b = leafQuotOf trace program heap (eqTableE alphas) beta b := rfl

/-- `c2Of`'s constraint quotient is R3's `sumParts` of the honest parts. -/
theorem c2Constraint_eq (trace : Trace) (gamma : E) :
    c2Constraint trace (qflockOf trace) gamma =
      let lm := trace.shape.logMemory
      let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
      let words := (List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)
      let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
        (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
      let publicPart := publicQuotient lm (memory.take 3) (constraintParts trace.shape gamma).2 lines
      let tableParts := (constraintParts trace.shape gamma).1.map fun part ↦
        constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)
      sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape) := by
  have hmem : ∀ part ∈ (constraintParts trace.shape gamma).1, part.t < Spec.KeccakVm.nTables :=
    fun _ h ↦ constraintParts_t_lt h
  delta c2Constraint
  rcases hcp : constraintParts trace.shape gamma with ⟨parts, publics⟩
  rw [hcp] at hmem
  dsimp only
  have hA : (parts.map fun part ↦ constraintPartQuotient part ((c2TableNovel trace).getD part.t #[])
      ((c2Inverses trace).getD part.t #[]) (qflockOf trace)) =
      parts.map fun part ↦ constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace) :=
    List.map_congr_left fun part hp ↦ by
      have h1 : (c2TableNovel trace).getD part.t #[] = colsOfT trace part.t := QuotHonest.tableNovel_getD trace (hmem part hp)
      have h2 : (c2Inverses trace).getD part.t #[] = invOfT trace part.t := QuotHonest.inverses_getD trace (hmem part hp)
      rw [h1, h2]
  rw [hA]
  unfold c2Memory
  rfl

/-- **Every quotient `c2Of` makes fits** at a deployed shape's sizes. -/
theorem fits_of {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes}
    (hF : TraceFacts trace program publicInput) (hD : DeployedSizes trace) {alphas : List E} {beta gamma : E}
    {heap : Array E} (hH : HeapFacts trace program (eqTableE alphas) beta heap) :
    c2Fits trace program (qflockOf trace) alphas beta gamma heap = true := by
  obtain ⟨shape, hs, hsh, hslm, hslb⟩ := hD
  have heq := heap_congr hsh hslm hslb
  obtain ⟨hh2, hh30, hblk⟩ := deployed_heap hs
  rw [← heq] at hh2 hh30 hblk
  unfold c2Fits
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨_, _, _, _, _, hfit⟩ := treeQuotient_honest hH hh2 hh30
    exact hfit
  · refine List.all_eq_true.mpr fun x hx ↦ ?_
    obtain ⟨⟨b, i⟩, hbi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hbz, hl⟩ := List.mem_filter.mp hbi
    have hl' : b.leaves ≠ .unused := by simpa using hl
    have hb : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbz)
    obtain ⟨-, -, hr⟩ := hblk b hb
    obtain ⟨hr2, hr25⟩ := hr hl'
    have hrows : ∀ t, b.leaves = .table t →
        2 ^ (b.r - 1) < trace.shape.tableRows.getD t 0 ∧ trace.shape.tableRows.getD t 0 ≤ 2 ^ b.r := by
      intro t ht
      obtain ⟨hbr, htlt⟩ := block_r hF.valid hb hl'
      have hrt : b.r = trace.shape.heights.getD t 0 := by rw [hbr, ht]; rfl
      refine ⟨?_, by rw [hrt]; exact hF.rows_le t (htlt t ht)⟩
      rw [hrt]
      rw [hrt] at hr2
      unfold Shape.heights at hr2 ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hr2 ⊢
      rcases hv : trace.shape.tableRows[t]? with _ | v
      · rw [hv] at hr2; simp at hr2
      · rw [hv] at hr2
        simp only [Option.map_some, Option.getD_some] at hr2 ⊢
        rw [List.getD_eq_getElem?_getD, hv, Option.getD_some]
        exact two_pow_pred_lt (by omega)
    show (c2Leaf trace program alphas beta heap b).fits = true
    rw [c2Leaf_eq]
    exact (leafQuotOf_honest hF.valid hH hb hl' hr2 hr25 hrows).2.2
  · rw [c2Constraint_eq]
    exact (constraint_exact_deployed hF hs hsh hslm gamma).2.2.2.1

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.fits_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.fits_of
