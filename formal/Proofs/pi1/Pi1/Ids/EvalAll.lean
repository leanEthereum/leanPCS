-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Eval.lean (`wPK_eval`, `diffsEvalK4_of`,
-- `diffsEvalK4_of_heapGood`) on the code link's relations.
module

public import Pi1.Ids.EvalY

@[expose] public section

/-!
# The relations at `t`, all zero, give every identity at `t`

Where the relations' differences vanish (`diffs`), their values suffice (each table's sent values read), and the
shape's facts hold (`EvalShape`), every identity polynomial (`polys`) vanishes at `t`: the tree, the root
(`treeP_eval`, `rootP_eval`), the constraint quotient's (`wP_eval`, trivially at `Z_bad`'s roots), each heap block's
leaf (`blockP_eval`). **`diffsEval_of_len`**.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-- **The shape's facts** the identities at `t` read. -/
structure EvalShape (D : Dep) : Prop where
  batch : batchV D.shape ≤ 64
  main : MainShape D.shape
  heap : HeapOK D.shape
  kappa : 1 ≤ D.κ

section Ev

variable {D : Dep} {s : St4} {c1 : Stk} {ch : List E} {fd : Done} {c2 : Stk} {t : E} {vals : List E}
  (H : Hold D s c1 ch fd c2 t vals)
include H

omit H in
/-- A table's digits are a point of `C1`'s relations, where the values suffice. -/
theorem isPt_table (hlen : (tables.map tableReadsE).sum ≤ vals.length) (o : ℕ) (ho : o < 6) :
    IsPt D s ch fd t vals .c1 ((wOf D.shape t).take (D.shape.heights.getD o 0)) := by
  obtain ⟨-, -, -, h4⟩ := mfold_spec D.shape.heights (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t)
    tables (#[], #[]) vals hlen
  obtain ⟨v, hv1, -, hv3⟩ := h4 o (by rw [tables_lengthE]; exact ho)
  have htab : tables[o]'(by rw [tables_lengthE]; exact ho) = tables.getD o default :=
    (List.getD_eq_getElem _ _ _).symm
  rw [htab] at hv1 hv3
  have hmem : tables.getD o default ∈ tables := by
    rw [List.getD_eq_getElem _ _ (by rw [tables_lengthE]; exact ho)]; exact List.getElem_mem _
  have hlin : LinTable (tables.getD o default) = true := List.all_eq_true.mp linTable_tables _ hmem
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ (sentColumns_ne o ho)
  obtain ⟨v0, hv0⟩ := tablePartE_sentRel _ hlin (D.shape.heights.getD (tables.getD o default).opcode 0)
    (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) v hv1 c0 hc0
  have hr : _ ∈ relsAt D s ch fd t vals := mem_main (by
    rw [mOf_relations]
    have h' : _ ∈ (tfOf D ch t vals).2 := hv3 _ hv0
    exact Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl
      (Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl h'))))))))))))
  have := isPt_of (c := .c1) hr (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  rw [tables_opcodeE o ho] at this
  exact this

omit H in
/-- The memory's digits are a point of `C1`'s relations. -/
theorem isPt_memory : IsPt D s ch fd t vals .c1 ((wOf D.shape t).take D.shape.logMemory) := by
  have hr : (⟨[term (.memory 3) ((wOf D.shape t).take D.shape.logMemory) 1], (restOf vals).getD 0 0⟩ : Relation E) ∈
      relsAt D s ch fd t vals := mem_main (by rw [mOf_relations]; simp)
  exact isPt_of hr (by simp [term, Column.commitment]) (List.mem_singleton_self _)

/-- **A slot at `y(t)`**, off `Z_bad`'s roots, where `y(t)` is a point of `C1`'s relations: `q_flock`'s claim at
`(bits(j), y(t))`. -/
theorem ev_slot (hκ : 1 ≤ D.κ) (hz : (zb D fd).eval t ≠ 0) (hy : IsPt D s ch fd t vals .c1 (yOf D.shape t)) (j : ℕ) :
    evAt D s c1 ch fd c2 t vals (.qflockSlot j) (yOf D.shape t) = (slotP D.shape c1 j).eval t := by
  have hq := qfBlock D
  unfold evAt
  show ∑ u ∈ Finset.range (2 ^ batchV D.shape), termW (layoutOf D.shape .c1) (ringMapAt D.κ fd) (batchV D.shape)
    (.qflockSlot j) (mergedPoint (mine (relsAt D s ch fd t vals) .c1) (yOf D.shape t)) 0 u *
      stE c1 (layoutOf D.shape .c1).vars u = _
  rw [merged_y D s ch fd t vals hκ hz hy]
  simp only [termW_eq _ (limbsSmall_of D.shape H.hV .c1) _ _ H.hV]
  have hyl : (yOf D.shape t).length = D.κ := yOf_length _ _
  have hsb : slotBitsOf D.shape = _root_.KeccakVm.kWords := by
    unfold slotBitsOf
    rw [hq.limbs]
    show _root_.KeccakVm.kWords + D.κ - D.κ = _
    omega
  refine inner_slot _ H.hV _ (layoutVars D.shape _) _ j c1 _ _ _ hq.limbs (Nat.dvd_of_mod_eq_zero hq.aligned)
    hq.inside (by rw [hyl]; omega) _ t fun l hl ↦ ?_
  rw [hsb, hyl, show _root_.KeccakVm.kWords + D.κ - D.κ = _root_.KeccakVm.kWords by omega]
  by_cases h1 : l < _root_.KeccakVm.kWords
  · rw [ite_eq_left h1, ite_eq_left h1, eval_C]
  · rw [ite_eq_right h1, ite_eq_right h1, yOf_getD _ _ (show l - _root_.KeccakVm.kWords <
      D.shape.heights.getD opSha3 0 by show _ < D.κ; omega)]

/-- **The constraint quotient's identity at `t`.** -/
theorem wP_eval (hE : EvalShape D)
    (hlen : (tables.map tableReadsE).sum ≤ vals.length) :
    (wP D.shape c1 c2 (publicWords s.1) (ch.getD 2 0) (zb D fd)).eval t = 0 := by
  unfold wP
  rw [Polynomial.eval_mul]
  by_cases hz : (zb D fd).eval t = 0
  · rw [hz, zero_mul]
  · rw [mul_eq_zero]
    right
    set CR := constraintRelationE D.shape (tfOf D ch t vals).1.toList (publicWords s.1) (ch.getD 2 0) t
      (wOf D.shape t) ((restOf vals).getD 6 0) with hCR
    have hcr : CR ∈ relsAt D s ch fd t vals := mem_main (by rw [mOf_relations]; simp [hCR])
    have hct := constraintRelationE_cterms D.shape (tfOf D ch t vals).1.toList (publicWords s.1) (ch.getD 2 0) t
      (wOf D.shape t) ((restOf vals).getD 6 0)
    have hold := H.of hcr .c1 fun tm htm ↦ ⟨(hct tm htm).1, (hct tm htm).2.1⟩
    have hsize := (mfold_spec D.shape.heights (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t)
      tables (#[], #[]) vals hlen).1
    have hparts : (tfOf D ch t vals).1.toList.length = 6 := by
      rw [Array.length_toList]; exact hsize.trans (by simp [tables_lengthE])
    have hev : EvOK D.shape c1 t (wOf D.shape t) (evAt D s c1 ch fd c2 t vals) (yOf D.shape t)
        (fun tm ↦ tm ∈ CR.terms) := by
      refine ⟨fun o ho c ↦ ?_, fun o ho ↦ ?_, fun k ↦ ?_, fun j g hg ↦ ?_⟩
      · exact ev_c1w H (.table o c) rfl (fun _ h ↦ by cases h) _ (hE.main.heights o ho).le le_rfl
          (isPt_table hlen o ho)
      · exact ev_c1w H (.inverse o) rfl (fun _ h ↦ by cases h) _ (hE.main.heights o ho).le le_rfl
          (isPt_table hlen o ho)
      · exact ev_c1w H (.memory k) rfl (fun _ h ↦ by cases h) _ hE.main.lm le_rfl isPt_memory
      · exact ev_slot H hE.kappa hz (isPt_of hcr (fun tm htm ↦ (hct tm htm).2.1) hg) j
    have hsent : ∀ o < 6, ∀ c ∈ sentColumns (tables.getD o default),
        sentVal ((tfOf D ch t vals).1.toList.getD o default) c =
          (c1P D.shape c1 (.table (tables.getD o default).opcode c)).eval t := by
      intro o ho c hc
      have := (part_eval H hE.main hlen o ho).2.2 c hc
      rw [mOf_parts, Array.toArray_toList] at this
      unfold sentVal
      rw [← this, List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem!_def]
      rcases (tfOf D ch t vals).1[o]? with _ | x <;> rfl
    have hread := constraintRelationE_read D.shape c1 (ch.getD 2 0) t (wOf D.shape t) (evAt D s c1 ch fd c2 t vals)
      (publicWords s.1) ((restOf vals).getD 6 0) (tfOf D ch t vals).1.toList hparts hsent rfl (yOf D.shape t)
      (fun tm ↦ tm ∈ CR.terms) hev (fun tm h ↦ h) rfl
    rw [← hCR] at hread
    unfold RelHolds at hold
    rw [hold] at hread
    have hcv := cq_eval H hE.heap
    rw [mOf_constraintValue] at hcv
    rw [hcv, wOf_bang _ _ (show D.shape.constraintVars < nD D.shape by unfold nD; omega)] at hread
    have hsum : (((constraintsP D.shape c1 (publicWords s.1)).zipIdx.map fun mw ↦
        C (ch.getD 2 0 ^ mw.2) * mw.1.1 * mw.1.2).sum).eval t =
        cSum (ch.getD 2 0) t 0 (constraintsP D.shape c1 (publicWords s.1)) := by
      unfold cSum
      rw [eval_listSum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun mw _ ↦ by simp [mul_assoc])
    rw [Polynomial.eval_add, Polynomial.eval_mul, hsum]
    grind

/-- **Every identity at `t`**, where the relations hold and the values suffice. -/
theorem polys_eval (hE : EvalShape D) (hfit : CountsFit D.shape s.2)
    (hlen : (tables.map tableReadsE).sum ≤ vals.length) : ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0 := by
  intro Q hQ
  unfold polys at hQ
  rw [ite_eq_left hfit] at hQ
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hQ
  rcases hQ with rfl | rfl | rfl | ⟨bi, hbi, rfl⟩
  · exact treeP_eval H
  · exact rootP_eval H
  · exact wP_eval H hE hlen
  · exact blockP_eval H hE.main hE.heap hfit hlen bi hbi

end Ev

/-- **`diffsEval`, where the values suffice**: the relations at `t` all zero give every identity at `t`. -/
theorem diffsEval_of_len (D : Dep) (hE : EvalShape D) :
    ∀ s c1 ch fd c2 t vals, (tables.map tableReadsE).sum ≤ vals.length →
      (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) → ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0 := by
  intro s c1 ch fd c2 t vals hlen hd
  by_cases hg : CountsFit D.shape s.2 ∧ FlockGood D.κ fd ∧ ValsFit vals
  · exact polys_eval ⟨hE.batch, holds_of_diffs D s c1 ch fd c2 t vals hg hd⟩ hE hg.1 hlen
  · exfalso
    have h1 := hd [1] (by unfold diffs; rw [ite_eq_right hg]; simp) 1 (by simp)
    exact one_ne_zero h1

/-- **`diffsEval`**: the relations at `t` all zero give every identity at `t` (with fewer values than the verifier
reads, the differences are degenerate, `ValsFit`). -/
theorem diffsEval_of (D : Dep) (hE : EvalShape D) :
    ∀ s c1 ch fd c2 t vals, (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) →
      ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0 := by
  intro s c1 ch fd c2 t vals hd
  by_cases hv : ValsFit vals
  · exact diffsEval_of_len D hE s c1 ch fd c2 t vals hv hd
  · exfalso
    have h1 := hd [1] (by unfold diffs; rw [ite_eq_right (fun h ↦ hv h.2.2)]; simp) 1 (by simp)
    exact one_ne_zero h1

end Pi1.Ids

end

/-- info: 'Pi1.Ids.diffsEval_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.diffsEval_of

/-- info: 'Pi1.Ids.diffsEval_of_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.diffsEval_of_len

/-- info: 'Pi1.Ids.wP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.wP_eval
