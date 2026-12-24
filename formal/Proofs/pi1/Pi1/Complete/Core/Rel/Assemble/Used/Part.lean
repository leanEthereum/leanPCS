-- New here: a table's honest part's pull and push at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Active
public import Pi1.Ids.EvalTables

/-!
# A table's part at `t`

The verifier's part of table `o` (`tablePartE` on the prover's values at `t`) has its pull and push the products of the
flushes' fingerprints at the columns at `t` (WP-π1s3's `Pi1.Ids.tablePartE_spec`, its relations holding by R2's
`tablePart_holds`); the columns at `t` are their polynomials' (`hcol_honest`), and every monomial of the tables'
flushes has degree at most two (`lowDeg`), so the fingerprints are `prodP`'s at `t` (**`part_eval`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.Quot

/-! ## Forms of degree at most two -/

/-- Every monomial of the tables' flushes has degree at most two. -/
def lowDegB : Bool :=
  tables.all fun t ↦ (t.flushes.pull ++ t.flushes.push).all fun tuple ↦ tuple.all fun f ↦
    f.terms.all fun mc ↦ decide (mc.1.length ≤ 2)

theorem lowDegB_eq : lowDegB = true := by decide +kernel

theorem lowDeg {t : Table} (ht : t ∈ tables) {tuple : List Form}
    (htu : tuple ∈ t.flushes.pull ∨ tuple ∈ t.flushes.push) : ∀ f ∈ tuple, ∀ mc ∈ f.terms, mc.1.length ≤ 2 := by
  have h := lowDegB_eq
  simp only [lowDegB, List.all_eq_true, decide_eq_true_eq, List.mem_append] at h
  exact h t ht tuple htu

theorem monoVal_eq (X : ℕ → E) (mc : List ℕ × E) (h : mc.1.length ≤ 2) :
    Values.monoVal X mc = Pi1.Ids.monoVal X mc := by
  rcases mc with ⟨m, c⟩
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · rfl
  · simp [Values.monoVal, Pi1.Ids.monoVal]
  · simp [Values.monoVal, Pi1.Ids.monoVal]
  · simp at h

theorem formAt_eq_formVal (f : Form) (X : ℕ → E) (h : ∀ mc ∈ f.terms, mc.1.length ≤ 2) :
    formAt f X = Pi1.Ids.formVal f X := by
  unfold Pi1.Ids.formVal
  rw [Values.formAt_eq]
  suffices H : ∀ (l : List (List ℕ × E)) (a : E), (∀ mc ∈ l, mc.1.length ≤ 2) →
      l.foldl (fun s mc ↦ s + Values.monoVal X mc) a = a + (l.map (Pi1.Ids.monoVal X)).sum by
    rw [H f.terms 0 h, zero_add]
  intro l
  induction l with
  | nil => intro a _; simp
  | cons mc l ih =>
    intro a hl
    rw [List.foldl_cons, ih _ fun m hm ↦ hl m (List.mem_cons_of_mem _ hm), List.map_cons, List.sum_cons,
      monoVal_eq X mc (hl mc List.mem_cons_self)]
    ring

/-- A tuple's fingerprint of degree at most two is `β` plus its value. -/
theorem fingerprintAt_tupleVal (tuple : List Form) (W : Array E) (beta : E) (X : ℕ → E)
    (h : ∀ f ∈ tuple, ∀ mc ∈ f.terms, mc.1.length ≤ 2) :
    fingerprintAt tuple W beta X = beta + Pi1.Ids.tupleVal tuple W.toList X := by
  rw [fingerprintAt_eq]
  unfold Pi1.Ids.tupleVal
  congr 1
  suffices H : ∀ (l : List (Form × E)) (a : E), (∀ fw ∈ l, fw.1 ∈ tuple) →
      l.foldl (fun s fw ↦ s + fw.2 * formAt fw.1 X) a = a + (l.map fun fw ↦ fw.2 * Pi1.Ids.formVal fw.1 X).sum by
    rw [H _ 0 (fun fw hfw ↦ (List.of_mem_zip hfw).1), zero_add]
  intro l
  induction l with
  | nil => intro a _; simp
  | cons fw l ih =>
    intro a hl
    rw [List.foldl_cons, ih _ fun m hm ↦ hl m (List.mem_cons_of_mem _ hm), List.map_cons, List.sum_cons,
      formAt_eq_formVal fw.1 X (h fw.1 (hl fw List.mem_cons_self))]
    ring

theorem foldl_mul_prod {α : Type} (g : α → E) : ∀ (l : List α) (a : E),
    l.foldl (fun acc x ↦ acc * g x) a = a * (l.map g).prod
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_mul_prod g l, List.map_cons, List.prod_cons]; ring

/-! ## The relations' evaluation -/

/-- The honest stacks' columns, as WP-π1s3's evaluation. -/
def evOf (st : Stacks) : Column → List E → E := fun col pt ↦ columnAt (st col.commitment) col pt

theorem relHolds_of (st : Stacks) (rel : Relation E)
    (hterms : ∀ tm ∈ rel.terms, ∃ col pt k, (∀ j, col ≠ .qflockSlot j) ∧ tm = term col pt k)
    (h : RelationHolds st rel) : Pi1.Ids.RelHolds (evOf st) rel := by
  unfold Pi1.Ids.RelHolds
  unfold RelationHolds at h
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun tm htm ↦ ?_)
  obtain ⟨col, pt, k, hc, rfl⟩ := hterms tm htm
  rw [termValue_term st col hc]
  rfl

/-! ## The part -/

section Part

variable {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes}

theorem tables_getD_mem {o : ℕ} (ho : o < 6) : tables.getD o default ∈ tables := by
  rw [List.getD_eq_getElem _ _ (by rw [Pi1.Ids.tables_lengthE]; exact ho)]
  exact List.getElem_mem _

theorem parts_getElem! (F : Table → TablePart E) {o : ℕ} (ho : o < 6) :
    (tables.map F).toArray[o]! = F (tables.getD o default) := by
  have hl : o < (tables.map F).length := by rw [List.length_map, Pi1.Ids.tables_lengthE]; exact ho
  rw [getElem!_pos (tables.map F).toArray o (by simpa using hl), List.getElem_toArray, List.getElem_map,
    List.getD_eq_getElem _ _ (by rw [Pi1.Ids.tables_lengthE]; exact ho)]

/-- **A table's honest part at `t`**: its pull and push are the flushes' fingerprints' products on the columns'
polynomials at `t`. -/
theorem part_eval (hFA : flushesAgree = true) (hF : TraceFacts trace program publicInput) (c2 : C2Data)
    (alphas : List E) (hα : alphas.length = 4) (beta gamma t : E) {o : ℕ} (ho : o < 6) :
    ((honestMain trace program c2 alphas beta gamma t).parts.toArray[o]!).pull =
        (prodP (tables.getD o default).flushes.pull (eqTableE alphas) beta
          fun c ↦ memPoly (trace.shape.heights.getD o 0) ((honestColumns trace o).getD c #[])).eval t ∧
      ((honestMain trace program c2 alphas beta gamma t).parts.toArray[o]!).push =
        (prodP (tables.getD o default).flushes.push (eqTableE alphas) beta
          fun c ↦ memPoly (trace.shape.heights.getD o 0) ((honestColumns trace o).getD c #[])).eval t := by
  set a := tables.getD o default with hadef
  have ha : a ∈ tables := tables_getD_mem ho
  have hop : a.opcode = o := Pi1.Ids.tables_opcodeE o ho
  set w := digitsAt trace.shape t
  set r := trace.shape.heights.getD o 0
  set st := Values.hst trace program c2
  set colAt : ℕ → E := fun c ↦ (atArr trace.shape (c1Of trace) w a).getD c 0
  rw [C1.honestMain_parts hFA, parts_getElem! _ ho, uniEqKernel_eq]
  have hlin : Pi1.Ids.LinTable a = true := List.all_eq_true.mp Pi1.Ids.linTable_tables a ha
  have hlen : (sentColumns a).length ≤ (honestChunk trace alphas beta w a).length := by
    unfold honestChunk tableChunk
    rw [List.length_append, List.length_map]
    omega
  have hrels := tablePart_holds st (tableAgrees_of hFA ha) (trace.shape.heights.getD a.opcode 0) (eqTableE alphas)
    (eqTableE_size alphas hα) beta w colAt (fun c ↦ table_value trace program c2 ha w c)
  have hold : ∀ rel ∈ (tablePartE a (trace.shape.heights.getD a.opcode 0) (eqTableE alphas).toList beta w
      (honestChunk trace alphas beta w a)).1.2, Pi1.Ids.RelHolds (evOf st) rel := fun rel hrel ↦
    relHolds_of st rel (fun tm htm ↦ by
      obtain ⟨c, k, rfl⟩ := Pi1.Ids.tablePartE_terms _ _ _ _ _ _ rel hrel tm htm
      exact ⟨_, _, _, (fun _ h ↦ by cases h), rfl⟩) (hrels rel hrel)
  obtain ⟨e1, e2, -⟩ := Pi1.Ids.tablePartE_spec a hlin _ _ beta w _ (evOf st) hlen hold
  have hX : Pi1.Ids.xOf a (w.take (trace.shape.heights.getD a.opcode 0)) (evOf st) =
      fun c ↦ (memPoly r ((honestColumns trace o).getD c #[])).eval t := by
    funext c
    show columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) (.table a.opcode c)
      (w.take (trace.shape.heights.getD a.opcode 0)) = _
    rw [C1.hcol_honest hF t ha c, hop]
    rfl
  rw [e1, e2, hX, prodP_eval, prodP_eval, foldl_mul_prod, foldl_mul_prod, one_mul, one_mul]
  simp only [Pi1.Ids.LinTable, Bool.and_eq_true, beq_iff_eq] at hlin
  have hpl := hlin.1.2
  constructor
  · rw [show ((a.flushes.pull.zip a.flushes.push).map fun fl ↦ beta + Pi1.Ids.tupleVal fl.1 (eqTableE alphas).toList
        fun c ↦ (memPoly r ((honestColumns trace o).getD c #[])).eval t) =
        ((a.flushes.pull.zip a.flushes.push).map Prod.fst).map (fun tu ↦ beta + Pi1.Ids.tupleVal tu
          (eqTableE alphas).toList fun c ↦ (memPoly r ((honestColumns trace o).getD c #[])).eval t) by
        rw [List.map_map]; rfl,
      List.map_fst_zip (by omega)]
    exact congrArg List.prod (List.map_congr_left fun tu htu ↦
      (fingerprintAt_tupleVal tu _ beta _ (lowDeg ha (Or.inl htu))).symm)
  · rw [show ((a.flushes.pull.zip a.flushes.push).map fun fl ↦ beta + Pi1.Ids.tupleVal fl.2 (eqTableE alphas).toList
        fun c ↦ (memPoly r ((honestColumns trace o).getD c #[])).eval t) =
        ((a.flushes.pull.zip a.flushes.push).map Prod.snd).map (fun tu ↦ beta + Pi1.Ids.tupleVal tu
          (eqTableE alphas).toList fun c ↦ (memPoly r ((honestColumns trace o).getD c #[])).eval t) by
        rw [List.map_map]; rfl,
      List.map_snd_zip (by omega)]
    exact congrArg List.prod (List.map_congr_left fun tu htu ↦
      (fingerprintAt_tupleVal tu _ beta _ (lowDeg ha (Or.inr htu))).symm)

end Part

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.part_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.part_eval
