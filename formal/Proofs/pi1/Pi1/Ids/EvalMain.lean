-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Eval.lean (`mem_factsK`, `bc_factsK`, `active_evalK`,
-- `blockPK_eval`) and b928045d:formal/legacy/UniSound/UniSound/Ids/Eval.lean, on the code link's `mainRelsE`.
module

public import Pi1.Ids.EvalTables

@[expose] public section

/-!
# `C1`'s and the setup's relations at `t`: the tables, the memory, the bytecode; the heap blocks' identities

* **`mainRelsE`'s relations** (`mfold_spec`, `mem_mOf_*`): each table's part on its values, then the memory's and the
  bytecode's relations, then the constraint quotient's.
* Where the relations hold: the memory's and the bytecode's pull and push values (`memPull_eval`, `bcPull_eval`), each
  table's part (`part_eval`), `Z_act` (`active_eval`); so **each heap block's leaf identity at `t`**
  (`blockP_eval`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-! ## The tables' fold -/

section Fold

variable (heights : List ℕ) (weights : List E) (beta : E) (w : List E)

/-- `mainRelsE`'s fold over the tables. -/
def mfold (l : List Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E) :
    Array (TablePart E) × Array (Relation E) :=
  foldReads (mainTableStepE heights weights beta w) tableReadsE l acc vs

theorem sentColumns_le_reads (t : Table) : (sentColumns t).length ≤ tableReadsE t := by
  unfold tableReadsE; omega

theorem bang_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : ℕ} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]

theorem bang_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

/-- **The tables' fold**: each table's part on a chunk of the values (as long as its sent values, where the values
suffice), its relations kept. -/
theorem mfold_spec : ∀ (l : List Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E),
    (l.map tableReadsE).sum ≤ vs.length →
      (mfold heights weights beta w l acc vs).1.size = acc.1.size + l.length ∧
      (∀ i < acc.1.size, (mfold heights weights beta w l acc vs).1[i]! = acc.1[i]!) ∧
      (∀ r ∈ acc.2, r ∈ (mfold heights weights beta w l acc vs).2) ∧
      ∀ i (hi : i < l.length), ∃ v, (sentColumns l[i]).length ≤ v.length ∧
        (mfold heights weights beta w l acc vs).1[acc.1.size + i]! =
          (tablePartE l[i] (heights.getD l[i].opcode 0) weights beta w v).1.1 ∧
        ∀ r ∈ (tablePartE l[i] (heights.getD l[i].opcode 0) weights beta w v).1.2,
          r ∈ (mfold heights weights beta w l acc vs).2
  | [], acc, _, _ => ⟨by simp [mfold, foldReads], fun _ _ ↦ rfl, fun _ h ↦ h, fun i hi ↦ absurd hi (by simp)⟩
  | a :: l, acc, vs, hlen => by
    have hk : tableReadsE a ≤ vs.length := by simp at hlen; omega
    have e : mfold heights weights beta w (a :: l) acc vs = mfold heights weights beta w l
        (acc.1.push (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.1,
          acc.2 ++ (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.2.toArray)
        (vs.drop (tableReadsE a)) := rfl
    obtain ⟨h1, h2, h3, h4⟩ := mfold_spec l _ (vs.drop (tableReadsE a)) (by simp at hlen ⊢; omega)
    rw [e]
    refine ⟨by rw [h1]; simp; omega, fun i hi ↦ by rw [h2 i (by simp; omega), bang_push_lt _ _ hi],
      fun r hr ↦ h3 r (by simp [hr]), fun i hi ↦ ?_⟩
    rcases i with _ | i
    · refine ⟨vs.take (tableReadsE a), by simp; have := sentColumns_le_reads a; omega, ?_, fun r hr ↦ h3 r ?_⟩
      · rw [h2 _ (by simp), add_zero, bang_push_eq, List.getElem_cons_zero]
      · simp only [Array.mem_append, List.mem_toArray]; exact Or.inr hr
    · obtain ⟨v, hv1, hv2, hv3⟩ := h4 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      exact ⟨v, hv1, by rw [← hv2]; congr 1; simp; omega, hv3⟩

end Fold

/-! ## `mainRelsE`'s relations -/

section Main

variable (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E)

/-- The values after the tables'. -/
def restOf (vals : List E) : List E := vals.drop (tables.map tableReadsE).sum

/-- The tables' fold at round `0`'s challenges and `t`. -/
def tfOf : Array (TablePart E) × Array (Relation E) :=
  mfold D.shape.heights (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) tables (#[], #[]) vals

theorem mOf_parts : (mOf D s ch t vals).parts = (tfOf D ch t vals).1.toList := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_memoryPull : (mOf D s ch t vals).memoryPull = (restOf vals).getD 2 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_memoryPush : (mOf D s ch t vals).memoryPush =
    (restOf vals).getD 2 0 + (weightsOf (ch.getD 0 0))[2]! * (1 + (restOf vals).getD 0 0) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_bytecodePull : (mOf D s ch t vals).bytecodePull = (restOf vals).getD 4 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_bytecodePush : (mOf D s ch t vals).bytecodePush =
    (restOf vals).getD 4 0 + (weightsOf (ch.getD 0 0))[2]! * (1 + (restOf vals).getD 3 0) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_constraintValue : (mOf D s ch t vals).constraintValue = (restOf vals).getD 6 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

/-- `mainRelsE`'s relations after the tables'. -/
theorem mOf_relations : (mOf D s ch t vals).relations =
    (((((((tfOf D ch t vals).2.push ⟨[term (.memory 3) ((wOf D.shape t).take D.shape.logMemory) 1],
      (restOf vals).getD 0 0⟩).push ⟨[term .address ((wOf D.shape t).take D.shape.logMemory) 1],
      (restOf vals).getD 1 0⟩).push
      ⟨(List.range 3).map fun k ↦ term (.memory k) ((wOf D.shape t).take D.shape.logMemory)
        (weightsOf (ch.getD 0 0))[3 + k]!,
        (restOf vals).getD 2 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[0]! * sepMem +
          (weightsOf (ch.getD 0 0))[1]! * (restOf vals).getD 1 0 +
          (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 0 0⟩).push
      ⟨[term .bytecodeFinal ((wOf D.shape t).take D.shape.logBytecode) 1], (restOf vals).getD 3 0⟩).push
      ⟨[term .bytecodeTuple (squaresE (ch.getD 0 0) 4 ++ (wOf D.shape t).take D.shape.logBytecode) 1],
        (restOf vals).getD 4 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 3 0⟩).push
      (constraintRelationE D.shape (tfOf D ch t vals).1.toList (publicWords s.1) (ch.getD 2 0) t (wOf D.shape t)
        ((restOf vals).getD 6 0))) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

end Main

/-! ## The relations holding: `C1`'s and the setup's columns -/

/-- A table block's index is one of the six tables'. -/
def tableIdxOK : Leaves → Bool
  | .table o => o < 6
  | _ => true

/-- **The main relations' shape facts**: six tables, the memory's, the bytecode's and the tables' heights inside
the digits, the heap's table blocks on the six tables. -/
structure MainShape (S : Shape) : Prop where
  h6 : S.heights.length = 6
  lm : S.logMemory ≤ nD S
  lb : S.logBytecode ≤ nD S
  heights : ∀ o < 6, S.heights.getD o 0 < nD S
  blocks : ∀ b ∈ S.heap.blocks, tableIdxOK b.leaves = true

theorem foldl_mul_init {R : Type} [CommMonoid R] (f : ℕ → R) :
    ∀ (l : List ℕ) (c : R), l.foldl (fun a k ↦ a * f k) c = c * l.foldl (fun a k ↦ a * f k) 1
  | [], c => by simp
  | k :: l, c => by
    simp only [List.foldl_cons]
    rw [foldl_mul_init f l (c * f k), foldl_mul_init f l (1 * f k)]
    simp only [one_mul, mul_assoc]

theorem foldl_range_prod {R : Type} [CommMonoid R] (f : ℕ → R) (n : ℕ) (c : R) :
    (List.range n).foldl (fun a k ↦ a * f k) c = c * ∏ k ∈ Finset.range n, f k := by
  rw [foldl_mul_init]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.prod_range_succ]; rfl

section Ids

variable {D : Dep} {s : St4} {c1 : Stk} {ch : List E} {fd : Done} {c2 : Stk} {t : E} {vals : List E}
  (H : Hold D s c1 ch fd c2 t vals)
include H

theorem ev_c1 (col : Column) (hc : col.commitment = .c1) (hcol : ∀ j, col ≠ .qflockSlot j) (p : List E)
    (hp : IsPt D s ch fd t vals .c1 p) (P : ℕ → Polynomial E) (hlen : colV D.shape col ≤ p.length)
    (hP : ∀ l < colV D.shape col, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals col p = (colPoly (layoutOf D.shape .c1) c1 col P).eval t := by
  have := evAt_col D s c1 ch fd c2 t vals H.hV col hcol p (hc ▸ hp) hlen P hP
  rw [hc] at this
  exact this

theorem ev_setup (col : Column) (hc : col.commitment = .setup) (hcol : ∀ j, col ≠ .qflockSlot j) (p : List E)
    (hp : IsPt D s ch fd t vals .setup p) (P : ℕ → Polynomial E) (hlen : colV D.shape col ≤ p.length)
    (hP : ∀ l < colV D.shape col, (P l).eval t = p.getD l 0) :
    evAt D s c1 ch fd c2 t vals col p = (suP D.shape (setupStk D) col P).eval t := by
  have := evAt_col D s c1 ch fd c2 t vals H.hV col hcol p (hc ▸ hp) hlen P hP
  rw [hc] at this
  exact this

/-- A `C1` column at the digits `w_{<k}`, `k` at least its variables. -/
theorem ev_c1w (col : Column) (hc : col.commitment = .c1) (hcol : ∀ j, col ≠ .qflockSlot j) (k : ℕ)
    (hk : k ≤ nD D.shape) (hv : colV D.shape col ≤ k) (hp : IsPt D s ch fd t vals .c1 ((wOf D.shape t).take k)) :
    evAt D s c1 ch fd c2 t vals col ((wOf D.shape t).take k) = (c1P D.shape c1 col).eval t :=
  ev_c1 H col hc hcol _ hp digitP (by rw [wtake_length _ _ hk]; exact hv) fun l hl ↦ by
    rw [wtake_getD _ _ hk (by omega)]

omit H in
theorem mem_main {r : Relation E} (h : r ∈ (mOf D s ch t vals).relations) : r ∈ relsAt D s ch fd t vals :=
  mem_relsAt_of_main D s ch fd t vals h

theorem holds1 {col : Column} {p : List E} {v : E} (hm : (⟨[term col p 1], v⟩ : Relation E) ∈ relsAt D s ch fd t vals) :
    evAt D s c1 ch fd c2 t vals col p = v := by
  have := H.of hm col.commitment (by simp [term])
  simpa [RelHolds, term] using this

/-- **The memory's relations at `t`**: its final counts, and its pull's value `P_mem(t)`. -/
theorem mem_eval (hS : MainShape D.shape) :
    (restOf vals).getD 0 0 = (c1P D.shape c1 (.memory 3)).eval t ∧
      (mOf D s ch t vals).memoryPull =
        (memPullP D.shape c1 (setupStk D) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).eval t := by
  have hm : ∀ r, r ∈ (mOf D s ch t vals).relations → r ∈ relsAt D s ch fd t vals := fun r h ↦ mem_main h
  rw [mOf_relations] at hm
  have r1 := hm _ (by simp : (⟨[term (.memory 3) ((wOf D.shape t).take D.shape.logMemory) 1],
    (restOf vals).getD 0 0⟩ : Relation E) ∈ _)
  have r2 := hm _ (by simp : (⟨[term .address ((wOf D.shape t).take D.shape.logMemory) 1],
    (restOf vals).getD 1 0⟩ : Relation E) ∈ _)
  have r3 := hm _ (by simp : (⟨(List.range 3).map fun k ↦ term (.memory k) ((wOf D.shape t).take D.shape.logMemory)
        (weightsOf (ch.getD 0 0))[3 + k]!,
        (restOf vals).getD 2 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[0]! * sepMem +
          (weightsOf (ch.getD 0 0))[1]! * (restOf vals).getD 1 0 +
          (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 0 0⟩ : Relation E) ∈ _)
  have hp1 : IsPt D s ch fd t vals .c1 ((wOf D.shape t).take D.shape.logMemory) :=
    isPt_of r1 (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  have hp2 : IsPt D s ch fd t vals .setup ((wOf D.shape t).take D.shape.logMemory) :=
    isPt_of r2 (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  have em : ∀ k, evAt D s c1 ch fd c2 t vals (.memory k) ((wOf D.shape t).take D.shape.logMemory) =
      (c1P D.shape c1 (.memory k)).eval t := fun k ↦
    ev_c1w H (.memory k) rfl (fun _ h ↦ by cases h) _ hS.lm le_rfl hp1
  have ea : evAt D s c1 ch fd c2 t vals .address ((wOf D.shape t).take D.shape.logMemory) =
      (suP D.shape (setupStk D) .address digitP).eval t :=
    ev_setup H .address rfl (fun _ h ↦ by cases h) _ hp2 digitP (by rw [wtake_length _ _ hS.lm]; rfl)
      fun l hl ↦ by rw [wtake_getD _ _ hS.lm hl]
  have h1 := holds1 H r1
  have h2 := holds1 H r2
  have h3 := H.of r3 .c1 (by simp [term, Column.commitment])
  simp only [RelHolds, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, term] at h3
  rw [em] at h1
  rw [ea] at h2
  rw [em 0, em 1, em 2] at h3
  refine ⟨h1.symm, ?_⟩
  rw [mOf_memoryPull]
  simp only [memPullP, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Polynomial.eval_add, Polynomial.eval_mul, eval_C]
  simp only [bangE] at h3
  grind

/-- **The bytecode's relations at `t`**: its final counts, and its pull's value `P_bc(t)`. -/
theorem bc_eval (hS : MainShape D.shape) :
    (restOf vals).getD 3 0 = (c1P D.shape c1 .bytecodeFinal).eval t ∧
      (mOf D s ch t vals).bytecodePull =
        (bcPullP D.shape c1 (setupStk D) (squaresE (ch.getD 0 0) 4) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).eval t := by
  have hm : ∀ r, r ∈ (mOf D s ch t vals).relations → r ∈ relsAt D s ch fd t vals := fun r h ↦ mem_main h
  rw [mOf_relations] at hm
  have r4 := hm _ (by simp : (⟨[term .bytecodeFinal ((wOf D.shape t).take D.shape.logBytecode) 1],
    (restOf vals).getD 3 0⟩ : Relation E) ∈ _)
  have r5 := hm _ (by simp : (⟨[term .bytecodeTuple (squaresE (ch.getD 0 0) 4 ++
      (wOf D.shape t).take D.shape.logBytecode) 1],
      (restOf vals).getD 4 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 3 0⟩ :
        Relation E) ∈ _)
  have hp4 : IsPt D s ch fd t vals .c1 ((wOf D.shape t).take D.shape.logBytecode) :=
    isPt_of r4 (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  have hp5 : IsPt D s ch fd t vals .setup (squaresE (ch.getD 0 0) 4 ++ (wOf D.shape t).take D.shape.logBytecode) :=
    isPt_of r5 (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  have hsq := length_squaresE (ch.getD 0 0) 4
  have eb := ev_c1w H .bytecodeFinal rfl (fun _ h ↦ by cases h) _ hS.lb le_rfl hp4
  have et := ev_setup H .bytecodeTuple rfl (fun _ h ↦ by cases h) _ hp5
    (fun l ↦ if l < 4 then C ((squaresE (ch.getD 0 0) 4).getD l 0) else digitP (l - 4))
    (by simp only [colV, List.length_append, wtake_length _ _ hS.lb, hsq]; omega) fun l hl ↦ by
      simp only [colV] at hl
      by_cases h4 : l < 4
      · rw [ite_eq_left h4, eval_C, List.getD_append _ _ _ _ (by rw [hsq]; exact h4)]
      · rw [ite_eq_right h4, List.getD_append_right _ _ _ _ (by rw [hsq]; omega), hsq,
          wtake_getD _ _ hS.lb (by omega)]
  have h4 := holds1 H r4
  have h5 := holds1 H r5
  rw [eb] at h4
  rw [et] at h5
  refine ⟨h4.symm, ?_⟩
  rw [mOf_bytecodePull]
  simp only [bcPullP, Polynomial.eval_add, Polynomial.eval_mul, eval_C]
  simp only [bangE] at h5
  grind

omit H in
/-- **`Z_act` at `t`**. -/
theorem active_eval (hS : MainShape D.shape) (hfit : CountsFit D.shape s.2) (o : ℕ) (ho : o < 6) :
    (activeOf D s t)[o]! =
      (zActP ((countBitsE D.shape.heights s.2).getD o []) (D.shape.heights.getD o 0)).eval t := by
  have hl : (countBitsE D.shape.heights s.2).length = 6 := by
    simp [countBitsE, hS.h6, hfit.1]
  have hr := hS.heights o ho
  have ho' : o < ((countBitsE D.shape.heights s.2).zip D.shape.heights).length := by
    simp [hl, hS.h6]; omega
  unfold activeOf
  rw [bangE, List.getD_eq_getElem _ _ (by simpa using ho'), List.getElem_map, List.getElem_zip,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hS.h6]; omega)]
  unfold activeVanishingFromBitsE zActP
  dsimp only
  rw [foldl_range_prod, foldl_range_prod, Polynomial.eval_mul, Polynomial.eval_prod]
  have hr' : D.shape.heights[o]'(by rw [hS.h6]; omega) < nD D.shape := by
    rwa [List.getD_eq_getElem _ _ (by rw [hS.h6]; omega)] at hr
  congr 1
  · rw [bangE, bangE (wOf D.shape t), wOf_getD _ _ hr']
    simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_C, Polynomial.eval_one]
  · refine Finset.prod_congr rfl fun b hb ↦ ?_
    have := Finset.mem_range.mp hb
    rw [bangE, bangE (wOf D.shape t), wOf_getD _ _ (show b < nD D.shape by omega)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_C, Polynomial.eval_one, Nat.cast_one]

/-- **A table's part at `t`**: its pull and push products are the polynomials' at `t`. -/
theorem part_eval (hS : MainShape D.shape) (hlen : (tables.map tableReadsE).sum ≤ vals.length) (o : ℕ)
    (ho : o < 6) :
    ((mOf D s ch t vals).parts.toArray[o]!).pull = (pullP (tables.getD o default) (weightsOf (ch.getD 0 0))
      (ch.getD 1 0) fun c ↦ c1P D.shape c1 (.table (tables.getD o default).opcode c)).eval t ∧
    ((mOf D s ch t vals).parts.toArray[o]!).push = (pushP (tables.getD o default) (weightsOf (ch.getD 0 0))
      (ch.getD 1 0) fun c ↦ c1P D.shape c1 (.table (tables.getD o default).opcode c)).eval t ∧
    ∀ c ∈ sentColumns (tables.getD o default), (((mOf D s ch t vals).parts.toArray[o]!).sent.getD c none).getD default =
      (c1P D.shape c1 (.table (tables.getD o default).opcode c)).eval t := by
  have hm : ∀ r, r ∈ (mOf D s ch t vals).relations → r ∈ relsAt D s ch fd t vals := fun r h ↦ mem_main h
  rw [mOf_relations] at hm
  obtain ⟨-, -, -, h4⟩ := mfold_spec D.shape.heights (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t)
    tables (#[], #[]) vals hlen
  obtain ⟨v, hv1, hv2, hv3⟩ := h4 o (by rw [tables_lengthE]; exact ho)
  have htab : tables[o]'(by rw [tables_lengthE]; exact ho) = tables.getD o default :=
    (List.getD_eq_getElem _ _ _).symm
  rw [htab] at hv1 hv2 hv3
  have hparts : (mOf D s ch t vals).parts.toArray[o]! = (tablePartE (tables.getD o default)
      (D.shape.heights.getD (tables.getD o default).opcode 0) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)
      (wOf D.shape t) v).1.1 := by
    rw [mOf_parts, Array.toArray_toList, tfOf]
    rw [show (#[] : Array (TablePart E)).size + o = o by simp] at hv2
    exact hv2
  have hmem : tables.getD o default ∈ tables := by
    rw [List.getD_eq_getElem _ _ (by rw [tables_lengthE]; exact ho)]; exact List.getElem_mem _
  have hlin : LinTable (tables.getD o default) = true := List.all_eq_true.mp linTable_tables _ hmem
  have hop : (tables.getD o default).opcode = o := tables_opcodeE o ho
  have hrel : ∀ rel ∈ (tablePartE (tables.getD o default) (D.shape.heights.getD (tables.getD o default).opcode 0)
      (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) v).1.2, rel ∈ relsAt D s ch fd t vals :=
    fun rel h ↦ hm rel (by have h' : rel ∈ (tfOf D ch t vals).2 := hv3 rel h; simp [h'])
  have hold : ∀ rel ∈ (tablePartE (tables.getD o default) (D.shape.heights.getD (tables.getD o default).opcode 0)
      (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) v).1.2, RelHolds (evAt D s c1 ch fd c2 t vals) rel :=
    fun rel h ↦ H.of (hrel rel h) .c1 fun tm htm ↦ by
      obtain ⟨c, k, rfl⟩ := tablePartE_terms _ _ _ _ _ _ rel h tm htm
      exact ⟨rfl, rfl⟩
  obtain ⟨e1, e2, e3⟩ := tablePartE_spec _ hlin _ _ _ _ _ _ hv1 hold
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ (sentColumns_ne o ho)
  obtain ⟨v0, hv0⟩ := tablePartE_sentRel _ hlin (D.shape.heights.getD (tables.getD o default).opcode 0)
    (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) v hv1 c0 hc0
  have hp : IsPt D s ch fd t vals .c1
      ((wOf D.shape t).take (D.shape.heights.getD (tables.getD o default).opcode 0)) :=
    isPt_of (hrel _ hv0) (by simp [term, Column.commitment]) (List.mem_singleton_self _)
  have hr : D.shape.heights.getD (tables.getD o default).opcode 0 ≤ nD D.shape := by
    rw [hop]; exact (hS.heights o ho).le
  have hX : xOf (tables.getD o default) ((wOf D.shape t).take (D.shape.heights.getD (tables.getD o default).opcode 0))
      (evAt D s c1 ch fd c2 t vals) = fun c ↦ (c1P D.shape c1 (.table (tables.getD o default).opcode c)).eval t :=
    funext fun c ↦ ev_c1w H (.table _ c) rfl (fun _ h ↦ by cases h) _ hr le_rfl hp
  rw [hparts, e1, e2, hX]
  refine ⟨?_, ?_, fun c hc ↦ by rw [e3 c hc, hX]⟩ <;>
    simp only [pullP, pushP, Polynomial.eval_list_prod, List.map_map] <;>
    exact congrArg List.prod (List.map_congr_left fun fl _ ↦ by simp [tupleP_evalE])

/-- **Each heap block's leaf identity at `t`.** -/
theorem blockP_eval (hS : MainShape D.shape) (hH : HeapOK D.shape) (hfit : CountsFit D.shape s.2)
    (hlen : (tables.map tableReadsE).sum ≤ vals.length) (bi : Block × ℕ) (hbi : bi ∈ D.shape.heap.blocks.zipIdx) :
    (blockP D.shape c1 c2 (setupStk D) (countBitsE D.shape.heights s.2) (squaresE (ch.getD 0 0) 4) (ch.getD 1 0)
      bi.1 bi.2).eval t = 0 := by
  have hb := block_eval H hH bi hbi
  have hbm : bi.1 ∈ D.shape.heap.blocks := List.fst_mem_of_mem_zipIdx hbi
  have hr : bi.1.r < nD D.shape := lt_of_le_of_lt (hH.blocks_r _ hbm) (h_lt_nD _)
  have hwr : (wOf D.shape t)[bi.1.r]! = (digitP bi.1.r).eval t := wOf_bang _ _ hr
  have hW : (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList = weightsOf (ch.getD 0 0) := rfl
  obtain ⟨⟨lv, r, pos⟩, i⟩ := bi
  cases lv with
  | unused =>
    simp only [blockPPCS, chunks_zero, quotP, List.length_nil, List.range_zero, List.map_nil, List.sum_nil,
      Polynomial.eval_zero, mul_zero, add_zero, one_mul] at hb
    simp only [blockP, Polynomial.eval_add, Polynomial.eval_one, hb]
    exact CharTwo.add_self_eq_zero 1
  | memory =>
    obtain ⟨m3, mp⟩ := mem_eval H hS
    simp only [blockPPCS, hwr] at hb
    rw [mOf_memoryPush, ← mOf_memoryPull D s ch t vals, mp, m3] at hb
    simp only [blockP, hW, Polynomial.eval_add, Polynomial.eval_mul, eval_C, Polynomial.eval_one]
    simp only [bangE] at hb
    grind
  | bytecode =>
    obtain ⟨b3, bp⟩ := bc_eval H hS
    simp only [blockPPCS, hwr] at hb
    rw [mOf_bytecodePush, ← mOf_bytecodePull D s ch t vals, bp, b3] at hb
    simp only [blockP, hW, Polynomial.eval_add, Polynomial.eval_mul, eval_C, Polynomial.eval_one]
    simp only [bangE] at hb
    grind
  | table o =>
    have ho : o < 6 := by simpa [tableIdxOK] using hS.blocks _ hbm
    obtain ⟨pl, ps, -⟩ := part_eval H hS hlen o ho
    have hz := active_eval (t := t) hS hfit o ho
    simp only [blockPPCS, hwr, pl, ps, hz] at hb
    simp only [blockP, hW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    grind

end Ids

end Pi1.Ids

end

/-- info: 'Pi1.Ids.blockP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.blockP_eval

/-- info: 'Pi1.Ids.part_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.part_eval
