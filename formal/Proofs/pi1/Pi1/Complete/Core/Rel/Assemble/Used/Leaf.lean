-- New here: a used heap block's relation at `t` from its leaf identity (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Value

/-!
# A used block's relation at `t`

`heapBlockStepE` gives a used block the relation `pull · R_b(t) + scale · Q_b(t) = push` (**`blockRel_used`**,
`leafData` its `pull, push, count, scale`). On `c2Data`, the block read at its mixed point is `R_b(t)`
(`novelE_mixed`) and the leaf quotient's chunks, on `chunks`' `Desc` sizes, read as `Q_b(t)` (`read_leaf`,
`quotientTerms_eval'`): **`leaf_rel`**, the relation from the identity at `t`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof
open Membership.Completeness.Novel (nov)

/-- **A used block's `pull, push, count, scale`** (`heapBlockStepE`'s). -/
def leafData (active w : List E) (m : MainRels) (b : Block) : E × E × Nat × E :=
  let n := 2 ^ b.r
  let wr := w[b.r]!
  match b.leaves with
  | .memory => (m.memoryPull, m.memoryPush, degree (2 * (n - 1)) n + 1, wr)
  | .bytecode => (m.bytecodePull, m.bytecodePush, degree (2 * (n - 1)) n + 1, wr)
  | .table tIdx =>
    let part := m.parts.toArray[tIdx]!
    let z := active[tIdx]!
    (part.pull * wr + z * z, part.push * wr + z * z, tableLeafCount (tables.getD tIdx default) b.r, wr * z)
  | .unused => (1, 1, 0, 1)

/-- **A used block's relation.** -/
theorem blockRel_used (h : Nat) (active w : List E) (m : MainRels) (b : Block) (i : Nat)
    (hu : b.leaves ≠ .unused) :
    blockRel h active w m (b, i) =
      ⟨term .heap (mixedAt h b.r b.position w) (leafData active w m b).1 ::
        quotientTermsE (fun chunk ↦ .leafQuotient i chunk) (chunks (leafData active w m b).2.2.1) w
          (leafData active w m b).2.2.2, (leafData active w m b).2.1⟩ := by
  unfold blockRel heapBlockStepE leafData mixedAt
  cases hk : b.leaves with
  | unused => exact absurd hk hu
  | memory => simp [hk]
  | bytecode => simp [hk]
  | table o => simp [hk]

section Rel

variable (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
  (heap : Array E)

/-- A used block's leaf quotient is one of `c2Of`'s. -/
theorem c2Leaf_mem {b : Block} {i : Nat} (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx)
    (hu : b.leaves ≠ .unused) :
    (i, c2Leaf trace program alphas beta heap b) ∈ c2Leaves trace program alphas beta heap := by
  unfold c2Leaves
  exact List.mem_map.mpr ⟨(b, i), List.mem_filter.mpr ⟨hbi, by simpa using hu⟩, rfl⟩

/-- The block's polynomial `R_b`: the novel coefficients of its `2^r` leaves. -/
noncomputable def blockR (b : Block) : Polynomial E :=
  nov 0 b.r fun a ↦ (coefficientsE b.r 0 (heap.extract b.position (b.position + 2 ^ b.r))).getD a 0

/-- The leaf quotient `Q_b` from its coefficients. -/
noncomputable def leafQ (b : Block) : Polynomial E :=
  nov 0 36 fun a ↦ (c2Leaf trace program alphas beta heap b).novel.getD a 0

set_option linter.constructorNameAsVariable false in
/-- **A used block's relation holds** on `c2Data` from the leaf identity at `t`, `pull · R_b(t) + scale · Q_b(t) =
push`, the leaf quotient holding and fitting, its count's chunks of at most `36` and fewer than `n` variables. -/
theorem leaf_rel (hF : HeapFacts trace program (eqTableE alphas) beta heap) (hh : trace.shape.heap.h ≤ 32)
    {b : Block} {i : Nat} (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx) (hu : b.leaves ≠ .unused)
    (hal : 2 ^ b.r ∣ b.position) (hr : b.r ≤ trace.shape.heap.h) (t : E) {n : Nat} (hrn : b.r ≤ n)
    (hholds : (c2Leaf trace program alphas beta heap b).holds = true)
    (hfits : (c2Leaf trace program alphas beta heap b).fits = true)
    (hlog : Nat.log2 (c2Leaf trace program alphas beta heap b).count < n)
    (hlog36 : Nat.log2 (c2Leaf trace program alphas beta heap b).count + 1 ≤ 36)
    (pull push scale : E)
    (halg : pull * (blockR heap b).eval t + scale * (leafQ trace program alphas beta heap b).eval t = push) :
    RelationHolds (stOf trace program z alphas beta gamma heap)
      ⟨term .heap (mixedAt trace.shape.heap.h b.r b.position (digitsE t n)) pull ::
        quotientTermsE (fun c ↦ .leafQuotient i c) (chunks (c2Leaf trace program alphas beta heap b).count)
          (digitsE t n) scale, push⟩ := by
  have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
  have hin := (hF.leafLevel b hbm).2
  have hq := c2Leaf_mem trace program alphas beta heap hbi hu
  set q := c2Leaf trace program alphas beta heap b with hqdef
  obtain ⟨hdesc, hcover, hle⟩ := chunks_spec q.count
  have hsum := sum_chunks_le q.count
  have hzero := zero_of_fits hholds hfits
  have hn : ∀ e ∈ chunks q.count, e < n := fun e he ↦ by have := hle e he; omega
  have hN : ∀ e ∈ chunks q.count, e ≤ 36 := fun e he ↦ by have := hle e he; omega
  have hs36 : ((chunks q.count).map (2 ^ ·)).sum ≤ 2 ^ 36 :=
    hsum.trans (Nat.pow_le_pow_right (by norm_num) hlog36)
  have hread : ∀ c < (chunks q.count).length,
      termValue (stOf trace program z alphas beta gamma heap)
        (term (Column.leafQuotient i c) ((digitsE t n).take ((chunks q.count).getD c 0)) 1) =
      (nov 0 ((chunks q.count).getD c 0) (fun a ↦ (fun a ↦ q.novel.getD a 0) (pre (chunks q.count) c + a))).eval t := by
    intro c hc
    rw [termValue_term _ _ (fun _ h ↦ by cases h), one_mul]
    show columnAt (stOf trace program z alphas beta gamma heap .c2) _ _ = _
    have hgi : (chunks q.count).getD c 0 = (chunks q.count)[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    have hci : (chunks q.count)[c]? = some ((chunks q.count).getD c 0) := by
      rw [hgi]; exact List.getElem?_eq_getElem hc
    rw [c2_column, read_leaf trace program z alphas beta gamma heap hq hci]
    have hlt := hn _ (List.getElem_mem hc)
    have hdig : ∀ l < (chunks q.count).getD c 0,
        ((digitsE t n).take ((chunks q.count).getD c 0)).getD l 0 = QuotientSecurity.sq^[l] t := fun l hl ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hl, ← List.getD_eq_getElem?_getD,
        getD_digitsE t (by rw [hgi] at hl; omega)]
    rw [novelE_eval _ _ hdig]
  have hheap : columnAt (stOf trace program z alphas beta gamma heap .c2) .heap
      (mixedAt trace.shape.heap.h b.r b.position (digitsE t n)) = (blockR heap b).eval t := by
    rw [c2_column, read_heap]
    unfold c2HeapNovel blockR
    exact novelE_mixed hh hr hal hin heap hF.size t fun l hl ↦ by
      rw [list_getElem!_eq]; exact getD_digitsE t (by omega)
  unfold RelationHolds
  rw [List.map_cons, List.sum_cons, termValue_term _ _ (fun _ h ↦ by cases h)]
  show pull * columnAt (stOf trace program z alphas beta gamma heap .c2) .heap _ + _ = _
  rw [hheap]
  generalize chunks q.count = cs at hdesc hn hN hs36 hcover hread ⊢
  rw [quotientTerms_eval' (stOf trace program z alphas beta gamma heap) (fun c ↦ .leafQuotient i c) cs t scale
    (fun a ↦ q.novel.getD a 0) hdesc hn hN hs36 (fun a ha ↦ hzero a (hcover.trans ha)) hread]
  exact halg

end Rel

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.blockRel_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.blockRel_used

/-- info: 'Pi1.Complete.Core.Assemble.leaf_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.leaf_rel
