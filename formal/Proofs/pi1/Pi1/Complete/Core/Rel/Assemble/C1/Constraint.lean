-- New here: the honest constraint relation at `t`, from `C1`'s reads and the exact quotients (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.C1.Sent
public import Pi1.Complete.Core.Flock.Lin.Size
public import LeanVM.ToMathlib.List

/-!
# The honest constraint relation

R8's `AtT.constraint_holds_reads` takes `C1`'s reads at `t` and the exact quotients. Here the reads are proved on the
honest `C1` (`Block.c1_read`): every table column (`hcol_honest`), every counters' inverse column (`hinv_honest`), the
memory's limbs (`hmem_honest`), `q_flock`'s block (`hq_honest`), and the parts' sent values (`Sent.honest_sent`);
the quotients' exactness at the deployed shapes is R3's `QuotHonest.constraint_exact_deployed`.

**`constraint_holds_honest`**: on a trace with its facts at a deployed shape (`DeployedSizes`), the honest constraint
relation holds, given the value `C2`'s constraint chunks read: `Q_W(t)` (`qwAt`, `Q_W`'s coefficients the parts'
quotients' sums, `c2Of`'s own). **`constraint_piece`**: the same in `Assemble.Pieces.constraint`'s form (the value the
verifier reads, `(seven …).getD 6 0`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble.C1

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
open Pi1.Complete.Core.QuotHonest (colsOfT invOfT invValsOf quoOfT constraint_exact_deployed)
open Base.Novel (nov)

/-! ## `C1`'s column list -/

theorem tables_getD_opcode {t : Table} (ht : t ∈ tables) : tables.getD t.opcode default = t := by
  simp only [tables, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opcode_lt {t : Table} (ht : t ∈ tables) : t.opcode < nTables := by
  simp only [tables, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem c1_table_mem (s : Shape) {t : Table} (ht : t ∈ tables) {c : ℕ} (hc : c < t.width) :
    (Column.table t.opcode c, s.heights.getD t.opcode 0, false) ∈ c1Columns s := by
  unfold c1Columns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)⟩)))

theorem c1_inverse_mem (s : Shape) {t : Table} (ht : t ∈ tables) :
    (Column.inverse t.opcode, s.heights.getD t.opcode 0, false) ∈ c1Columns s := by
  unfold c1Columns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)))

theorem c1_memory_mem (s : Shape) {k : ℕ} (hk : k < 4) :
    (Column.memory k, s.logMemory, false) ∈ c1Columns s := by
  unfold c1Columns
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem c1_qflock_mem (s : Shape) :
    (Column.qflock, s.heights.getD opSha3 0 + qflockRowBits, false) ∈ c1Columns s := by
  unfold c1Columns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl)))

theorem c1_inverse {s : Shape} {op v : ℕ} {e : Bool} (h : (Column.inverse op, v, e) ∈ c1Columns s) :
    v = s.heights.getD op 0 ∧ e = false := by
  unfold c1Columns at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨k, -, h⟩) | h
  · simp at h
  · rcases h with ⟨c', -, h⟩ | h
    · simp at h
    · simp only [Prod.mk.injEq, Column.inverse.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  · simp at h
  · simp at h

theorem c1_qflock {s : Shape} {v : ℕ} {e : Bool} (h : (Column.qflock, v, e) ∈ c1Columns s) :
    v = s.heights.getD opSha3 0 + qflockRowBits ∧ e = false := by
  unfold c1Columns at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨k, -, h⟩) | h
  · simp only [Prod.mk.injEq, true_and] at h
    exact h
  · rcases h with ⟨c', -, h⟩ | h <;> simp at h
  · simp at h
  · simp at h

/-! ## The honest reads -/

/-- The honest stacks' `C1`. -/
theorem hst_c1 (trace : Trace) (program : Program) (c2 : C2Data) :
    Values.hst trace program c2 .c1 = (StackLayout.new (c1Columns trace.shape), c1Of trace) := rfl

theorem height_le_digits (shape : Shape) (op : ℕ) : shape.heights.getD op 0 ≤ tDigits shape :=
  (height_le_constraintVars shape op).trans (constraintVars_lt_tDigits shape).le

/-- The memory's variables are at most `tDigits shape`. -/
theorem logMemory_le_digits (shape : Shape) : shape.logMemory ≤ tDigits shape := by
  have : shape.logMemory ≤ shape.constraintVars := by
    unfold Shape.constraintVars
    exact (List.foldl_max_ge _ _).1
  exact this.trans (constraintVars_lt_tDigits shape).le

theorem memPoly_empty (r : ℕ) (t : E) : (Pi1.Complete.Core.Quot.memPoly r #[]).eval t = 0 := by
  simp [Pi1.Complete.Core.Quot.memPoly, nov, Pi1.Complete.Core.Quot.ofK_zero']

theorem getD_map_lt {α β : Type} (a : Array α) (f : α → β) (dα : α) (dβ : β) {c : ℕ} (h : c < a.size) :
    (a.map f).getD c dβ = f (a.getD c dα) := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem getD_map_ge {α β : Type} (a : Array α) (f : α → β) (dβ : β) {c : ℕ} (h : a.size ≤ c) :
    (a.map f).getD c dβ = dβ := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show (a.map f).size ≤ c by simpa using h)]

/-- `digitsAt` is `digitsE` with `tDigits shape` digits. -/
theorem digitsAt_eq_digitsE (shape : Shape) (t : E) : digitsAt shape t = digitsE t (tDigits shape) := rfl

/-- **Every table column of the honest `C1`** at the digits of `t` is its polynomial at `t`. -/
theorem hcol_honest {trace : Trace} {program : Program} {publicInput : Bytes}
    (hF : TraceFacts trace program publicInput) (t : E) {table : Table} (ht : table ∈ tables) (c : ℕ) :
    columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) (.table table.opcode c)
        ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) =
      (Pi1.Complete.Core.Quot.colP (trace.shape.heights.getD table.opcode 0) (colsOfT trace table.opcode) c).eval t := by
  have hop := opcode_lt ht
  have htab := tables_getD_opcode ht
  have hwidth : (trace.tables.getD table.opcode #[]).size = table.width := by
    rw [hF.table_width _ hop, htab]
  by_cases hc : c < table.width
  · have hvals : ((trace.tables.getD table.opcode #[]).getD c #[]).size = 2 ^ trace.shape.heights.getD table.opcode 0 :=
      hF.column_size _ hop c (by rw [htab]; exact hc)
    rw [digitsAt_eq_digitsE, c1_read trace (fun _ _ hm ↦ ⟨(Values.c1_table hm).1, (Values.c1_table hm).2.1⟩)
      (c1_table_mem _ ht hc) ((trace.tables.getD table.opcode #[]).getD c #[]) rfl hvals
      (height_le_digits trace.shape table.opcode) t]
    unfold Pi1.Complete.Core.Quot.colP colsOfT
    rw [getD_map_lt _ _ #[] #[] (by rw [hwidth]; exact hc)]
  · have h0 := Values.table_value trace program default ht (digitsAt trace.shape t) c
    have hz : (Values.atArr trace.shape (c1Of trace) (digitsAt trace.shape t) table).getD c 0 = 0 := by
      simp [Values.atArr, Array.getD_eq_getD_getElem?, hc]
    rw [hz] at h0
    refine h0.trans ?_
    unfold Pi1.Complete.Core.Quot.colP colsOfT
    rw [getD_map_ge _ _ #[] (by rw [hwidth]; omega), memPoly_empty]

/-- **Every counters' inverse column of the honest `C1`** at the digits of `t` is its polynomial at `t`. -/
theorem hinv_honest (trace : Trace) (t : E) {table : Table} (ht : table ∈ tables) :
    columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) (.inverse table.opcode)
        ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) =
      (Pi1.Complete.Core.Quot.memPoly (trace.shape.heights.getD table.opcode 0) (invOfT trace table.opcode)).eval t := by
  rw [digitsAt_eq_digitsE, c1_read trace (fun _ _ hm ↦ c1_inverse hm) (c1_inverse_mem _ ht)
    (inverseColumn trace table.opcode) rfl
    Array.size_ofFn (height_le_digits trace.shape table.opcode) t]
  rfl

/-- **The memory's limbs of the honest `C1`** at the digits of `t`. -/
theorem hmem_honest {trace : Trace} {program : Program} {publicInput : Bytes}
    (hF : TraceFacts trace program publicInput) (t : E) {k : ℕ} (hk : k < 4) :
    columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) (.memory k)
        ((digitsAt trace.shape t).take trace.shape.logMemory) =
      (Pi1.Complete.Core.Quot.memPoly trace.shape.logMemory (novelK trace.shape.logMemory (trace.memory.getD k #[]))).eval t := by
  rw [digitsAt_eq_digitsE]
  exact c1_read trace (fun _ _ hm ↦ Values.c1_memory hm) (c1_memory_mem _ hk) (trace.memory.getD k #[]) rfl
    (hF.memory_size.2 k hk) (logMemory_le_digits trace.shape) t

theorem qflock_size (trace : Trace) :
    (qflockOf trace).size = 2 ^ (trace.shape.heights.getD opSha3 0 + qflockRowBits) := by
  rw [Pi1.Complete.FlockCore.qflockOf_size]
  congr 1
  simp only [keccakR1csLogSize, packing, qflockRowBits]
  omega

/-- **`q_flock`'s block of the honest `C1`** is `q_flock`'s words. -/
theorem hq_honest (trace : Trace) :
    stackK (StackLayout.new (c1Columns trace.shape)) (c1Of trace) .qflock = qflockOf trace :=
  stackK_c1 trace (fun _ _ hm ↦ c1_qflock hm) (c1_qflock_mem _) (qflock_size trace)

/-! ## The constraint relation -/

/-- The public part's quotient's coefficients (`c2Of`'s). -/
noncomputable def qpOf (trace : Trace) (gamma : E) : ℕ → E := fun a ↦
  (publicQuotient trace.shape.logMemory
    (((List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])).take 3)
    (constraintParts trace.shape gamma).2
    [(K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 0 0),
        K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 2 0)),
      (K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 1 0),
        K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 3 0)),
      (0, 0)]).novel.getD a 0

/-- **`Q_W(t)`**: the constraint quotient `c2Of` makes (its coefficients the parts' quotients' sums) at `t`. -/
noncomputable def qwAt (trace : Trace) (gamma t : E) : E :=
  (nov 0 Spec.Membership.basisSize fun a ↦
    ((constraintParts trace.shape gamma).1.map fun part ↦ quoOfT trace part a).sum + qpOf trace gamma a).eval t

/-- **The honest constraint relation holds** on a trace with its facts at a deployed shape, given that the value the
verifier reads for the constraint quotient is `Q_W(t)`. -/
theorem constraint_holds_honest (hFA : Values.flushesAgree = true) {trace : Trace} {program : Program}
    {publicInput : Bytes} (hF : TraceFacts trace program publicInput) (hD : DeployedSizes trace) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E)
    (hvalue : (honestMain trace program c2 alphas beta gamma t).constraintValue = qwAt trace gamma t) :
    RelationHolds (Values.hst trace program c2) (honestConstraint trace program c2 alphas beta gamma t) := by
  obtain ⟨shape, hs, hh, hlm, -⟩ := hD
  obtain ⟨hexact, hpub, -, -, -⟩ := constraint_exact_deployed hF hs hh hlm gamma
  have hcol : ∀ table ∈ tables, ∀ c, columnAt (Values.hst trace program c2 .c1) (.table table.opcode c)
      ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) =
        (Pi1.Complete.Core.Quot.colP (trace.shape.heights.getD table.opcode 0) (colsOfT trace table.opcode) c).eval t :=
    fun table ht c ↦ hcol_honest hF t ht c
  have hmem : ∀ k < 3, columnAt (Values.hst trace program c2 .c1) (.memory k)
      ((digitsAt trace.shape t).take trace.shape.logMemory) =
        (Pi1.Complete.Core.Quot.memPoly trace.shape.logMemory
          ((((List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])).take 3).getD k
            #[])).eval t := fun k hk ↦ by
    have e : (((List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])).take 3).getD k
        #[] = novelK trace.shape.logMemory (trace.memory.getD k #[]) := by
      simp [List.getD_eq_getElem?_getD, hk, show k < 4 by omega]
    rw [e, hst_c1, hmem_honest hF t (by omega)]
  have hpublic := public_read (Values.hst trace program c2) trace.shape trace.shape.logMemory (digitsAt trace.shape t)
    t gamma (publicWords trace.publicInput)
    (((List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])).take 3)
    (K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 0 0),
      K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 2 0))
    (K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 1 0),
      K.ofLane (((List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)).getD 3 0))
    hmem rfl rfl rfl rfl
  refine constraint_holds_reads (Values.hst trace program c2) trace program c2 alphas beta gamma t
    Spec.Membership.basisSize hF.valid (colsOfT trace) (invOfT trace) (qflockOf trace)
    (fun table vpart hx c hc ↦ ?_) hcol (fun table ht ↦ hinv_honest trace t ht) (hq_honest trace)
    (qflock_size trace) (quoOfT trace) hexact _ (qpOf trace gamma) hpublic hpub hvalue
  rw [honest_sent hFA trace program c2 alphas beta gamma t hx hc]
  exact hcol table (List.of_mem_zip hx).1 c

/-- `honestMain`'s constraint value is the seventh value after the tables' (`Values.seven`). -/
theorem constraintValue_seven (hr : Pi1.Complete.Core.readsAgree = true) (trace : Trace) (program : Program) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E) :
    (honestMain trace program c2 alphas beta gamma t).constraintValue =
      (Values.seven trace program c2 alphas beta t).getD 6 0 := by
  unfold honestMain
  rw [Assemble.constraintValue_of, Values.drop_valuesAt hr, ← Values.digitsAt_eq]

/-- **The constraint relation in `Assemble.Pieces.constraint`'s form**: on the verifier's parts and the value it reads,
given that value is `Q_W(t)`. -/
theorem constraint_piece (hFA : Values.flushesAgree = true) (hr : Pi1.Complete.Core.readsAgree = true) {trace : Trace}
    {program : Program} {publicInput : Bytes} (hF : TraceFacts trace program publicInput) (hD : DeployedSizes trace)
    (c2 : C2Data) (alphas : List E) (beta gamma t : E)
    (hvalue : (Values.seven trace program c2 alphas beta t).getD 6 0 = qwAt trace gamma t) :
    RelationHolds (Values.hst trace program c2)
      (constraintRelationE trace.shape (honestMain trace program c2 alphas beta gamma t).parts
        (publicWords trace.publicInput) gamma t (digitsAt trace.shape t)
        ((Values.seven trace program c2 alphas beta t).getD 6 0)) := by
  have h := constraint_holds_honest hFA hF hD c2 alphas beta gamma t
    ((constraintValue_seven hr trace program c2 alphas beta gamma t).trans hvalue)
  simp only [honestConstraint] at h
  rw [constraintValue_seven hr] at h
  exact h

end Pi1.Complete.Core.Assemble.C1

end

/-- info: 'Pi1.Complete.Core.Assemble.C1.hcol_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.hcol_honest

/-- info: 'Pi1.Complete.Core.Assemble.C1.constraint_holds_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.constraint_holds_honest

/-- info: 'Pi1.Complete.Core.Assemble.C1.constraint_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.constraint_piece
