-- New here: the sent values of the verifier's honest table parts (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.C1.Block

/-!
# The honest parts' sent values

`honestMain`'s parts are the tables' parts on their chunks of the honest values (`honestMain_parts`); a part's sent
value at a column it sends is the column's value at `t` (`sent_getD`), so at every column the constraint relation
reads (`readCols`, a subset of `sentColumns`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble.C1

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT

/-! ## The parts -/

theorem foldl_main_parts (heights : List ℕ) (weights : List E) (beta : E) (w : List E) (g : Table → List E) :
    ∀ (l : List Table) (acc : Array (TablePart E) × Array (Relation E)),
      (l.foldl (fun s a ↦ mainTableStepE heights weights beta w s a (g a)) acc).1.toList =
        acc.1.toList ++ l.map fun a ↦ (tablePartE a (heights.getD a.opcode 0) weights beta w (g a)).1.1
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_main_parts heights weights beta w g l]
    simp [mainTableStepE]

/-- **The honest parts**: each table's part on its chunk of the honest values. -/
theorem honestMain_parts (hFA : Values.flushesAgree = true) (trace : Trace) (program : Program) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E) :
    (honestMain trace program c2 alphas beta gamma t).parts =
      tables.map fun a ↦ (tablePartE a (trace.shape.heights.getD a.opcode 0) (UniStatement.eqKernel alphas).toList
        beta (digitsAt trace.shape t) (Values.honestChunk trace alphas beta (digitsAt trace.shape t) a)).1.1 := by
  set w := digitsAt trace.shape t
  have hvals : valuesAt trace (c1Of trace) (setupOf trace program) c2 alphas beta t =
      tables.flatMap (Values.honestChunk trace alphas beta w) ++ Values.seven trace program c2 alphas beta t := by
    rw [Values.valuesAt_split, ← Values.digitsAt_eq, Values.tableValuesOf_eq]
  have hlen : ∀ table ∈ tables, (Values.honestChunk trace alphas beta w table).length = tableReadsE table :=
    fun table ht ↦ Values.length_tableChunk (Values.tableAgrees_of hFA ht) _ _
  have hfold := Values.foldReads_flatMap (mainTableStepE trace.shape.heights (UniStatement.eqKernel alphas).toList
    beta w) tableReadsE (Values.honestChunk trace alphas beta w) tables
    ((#[] : Array (TablePart E)), (#[] : Array (Relation E))) (Values.seven trace program c2 alphas beta t) hlen
  simp only [honestMain, mainRelsE]
  rw [hvals, hfold, foldl_main_parts]
  simp

/-- A pair of `l.zip (l.map f)` is `(a, f a)`. -/
theorem mem_zip_map {α β : Type} (f : α → β) : ∀ {l : List α} {a : α} {b : β}, (a, b) ∈ l.zip (l.map f) → b = f a
  | [], _, _, h => by simp at h
  | x :: l, a, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact mem_zip_map f h

/-! ## A part's sent values -/

theorem tablePartE_sent (a : Table) (lh : ℕ) (weights : List E) (beta : E) (point vals : List E) :
    (tablePartE a lh weights beta point vals).1.1.sent =
      (tableSentE a (point.take lh) (vals.take (sentColumns a).length)).1 := rfl

/-- The sent array's fold: a column the list holds gets its value; the others are kept. -/
theorem sent_fold {β : Type} (f : Array (Option E) × β → ℕ × E → Array (Option E) × β)
    (hf : ∀ acc cv, (f acc cv).1 = acc.1.set! cv.1 (some cv.2)) (colAt : ℕ → E) :
    ∀ (L : List ℕ) (acc : Array (Option E) × β),
      ((L.map fun c ↦ (c, colAt c)).foldl f acc).1.size = acc.1.size ∧
        ∀ c < acc.1.size, ((L.map fun c ↦ (c, colAt c)).foldl f acc).1[c]? =
          if c ∈ L then some (some (colAt c)) else acc.1[c]?
  | [], acc => by simp
  | a :: L, acc => by
    obtain ⟨h1, h2⟩ := sent_fold f hf colAt L (f acc (a, colAt a))
    have hs : (f acc (a, colAt a)).1.size = acc.1.size := by rw [hf]; simp
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨by rw [h1, hs], fun c hc ↦ ?_⟩
    rw [h2 c (by rw [hs]; exact hc), hf]
    by_cases hcL : c ∈ L
    · simp [hcL]
    · simp only [hcL, ite_false, List.mem_cons, or_false]
      by_cases hca : c = a
      · subst hca
        simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, hc]
      · simp only [hca, ite_false, Array.set!_eq_setIfInBounds]
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hca)]

/-- **A sent column's value**: at a column the table sends, within its width, the part's sent value is the column's. -/
theorem sent_getD (a : Table) (pt : List E) (colAt : ℕ → E) {c : ℕ} (hc : c ∈ sentColumns a) (hw : c < a.width) :
    (((tableSentE a pt ((sentColumns a).map colAt)).1.getD c none).getD default) = colAt c := by
  unfold tableSentE
  rw [Values.zip_map_self]
  obtain ⟨h1, h2⟩ := sent_fold (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
      (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table a.opcode cv.1) pt 1], cv.2⟩)) (fun _ _ ↦ rfl) colAt
    (sentColumns a) (Array.replicate a.width (none : Option E), (#[] : Array (Relation E)))
  have := h2 c (by simpa using hw)
  rw [Array.getD_eq_getD_getElem?, this]
  simp [hc]

/-- The constraint relation's read columns are sent. -/
theorem readCols_sent (a : Table) {c : ℕ} (hc : c ∈ readCols a) : c ∈ sentColumns a := by
  unfold readCols at hc
  unfold sentColumns
  rcases List.mem_append.mp hc with h | h
  · split_ifs at h with hj
    · have hf : factorColumns a.opcode = ["fp", "b", "v_cond"] := by
        simp [factorColumns, hj, opMul, opDeref, opJump]
      rw [hf]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        exact List.mem_append_right _ (List.mem_map_of_mem (f := colIndex a.columns) (by simp))
    · simp at h
  · exact List.mem_append_left _ h

/-- Every sent column is within the table's width (`flushesAgree`). -/
theorem sent_lt (hFA : Values.flushesAgree = true) {a : Table} (ha : a ∈ tables) {c : ℕ} (hc : c ∈ sentColumns a) :
    c < a.width := by
  have h := Values.tableAgrees_of hFA ha
  unfold Values.tableAgrees at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 c hc

/-- **The honest parts' sent values**: at every column the constraint relation reads, a table's honest part's sent
value is the column's value at `t` on the honest `C1`. -/
theorem honest_sent (hFA : Values.flushesAgree = true) (trace : Trace) (program : Program) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E) {table : Table} {vpart : TablePart E}
    (hx : (table, vpart) ∈ tables.zip (honestMain trace program c2 alphas beta gamma t).parts)
    {c : ℕ} (hc : c ∈ readCols table) :
    (vpart.sent.getD c none).getD default =
      columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) (.table table.opcode c)
        ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) := by
  have htable : table ∈ tables := (List.of_mem_zip hx).1
  rw [honestMain_parts hFA] at hx
  rw [mem_zip_map _ hx, tablePartE_sent]
  set w := digitsAt trace.shape t
  set colAt : ℕ → E := fun c ↦ (Values.atArr trace.shape (c1Of trace) w table).getD c 0
  have htake : (Values.honestChunk trace alphas beta w table).take (sentColumns table).length =
      (sentColumns table).map colAt := by
    unfold Values.honestChunk Values.tableChunk
    exact List.take_left' (List.length_map ..)
  rw [htake]
  have hs := readCols_sent table hc
  rw [sent_getD table _ colAt hs (sent_lt hFA htable hs)]
  exact (Values.table_value trace program c2 htable w c).symm

end Pi1.Complete.Core.Assemble.C1

end

/-- info: 'Pi1.Complete.Core.Assemble.C1.honestMain_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.honestMain_parts

/-- info: 'Pi1.Complete.Core.Assemble.C1.honest_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.honest_sent
