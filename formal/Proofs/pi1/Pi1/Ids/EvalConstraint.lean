-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Constraint.lean (`copyFoldK_spec`, `crStepK_spec`,
-- `crFoldK_spec`, `crOfK_holds`) on the code link's `constraintRelationE`.
module

public import Pi1.Ids.EvalMain

@[expose] public section

/-!
# The constraint quotient's relation at `t`

`constraintRelationE` folds the constraints `(M_i, W_i)` in `constraintsP`'s order, each scaled by the next power of
`γ` and its lift `M_i(t)`: what the sent values give in `known`, the columns' claims as terms. Where its terms read the
columns' polynomials at `t` (`EvOK`) and the sent values are the columns' (`SentVals`), its terms' reading plus `known`
is `Σ_i γ^i M_i(t) W_i(t)` (**`constraintRelationE_read`**).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-- The constraints' sum from the power `γ^k` on. -/
noncomputable def cSum (gamma t : E) (k : ℕ) (L : List (Polynomial E × Polynomial E)) : E :=
  ((L.zipIdx k).map fun mw ↦ gamma ^ mw.2 * (mw.1.1 * mw.1.2).eval t).sum

theorem cSum_nil (gamma t : E) (k : ℕ) : cSum gamma t k [] = 0 := by simp [cSum]

theorem cSum_cons (gamma t : E) (k : ℕ) (x : Polynomial E × Polynomial E) (L : List (Polynomial E × Polynomial E)) :
    cSum gamma t k (x :: L) = gamma ^ k * (x.1 * x.2).eval t + cSum gamma t (k + 1) L := by
  simp [cSum, List.zipIdx_cons]

theorem cSum_append (gamma t : E) : ∀ (k : ℕ) (A B : List (Polynomial E × Polynomial E)),
    cSum gamma t k (A ++ B) = cSum gamma t k A + cSum gamma t (k + A.length) B
  | k, [], B => by simp [cSum_nil]
  | k, x :: A, B => by
    rw [List.cons_append, cSum_cons, cSum_cons, cSum_append gamma t (k + 1) A B]
    simp only [List.length_cons]
    rw [show k + 1 + A.length = k + (A.length + 1) by omega]
    ring

/-- The terms' reading. -/
def readC (ev : Column → List E → E) (terms : Array (Term E)) : E :=
  (terms.toList.map fun tm ↦ tm.coefficient * ev tm.column tm.point).sum

theorem readC_push (ev : Column → List E → E) (terms : Array (Term E)) (tm : Term E) :
    readC ev (terms.push tm) = readC ev terms + tm.coefficient * ev tm.column tm.point := by
  simp [readC, List.sum_append]

section Fold

variable (S : Shape) (c1 : Stk) (gamma t : E) (w : List E) (ev : Column → List E → E)

/-- **What the constraint relation's terms read**: each table column at its table's digits, its counters' inverse,
the memory's limbs, `q_flock`'s slots at `y`. -/
structure EvOK (y : List E) (InF : Term E → Prop) : Prop where
  table : ∀ o < 6, ∀ c, ev (.table o c) (w.take (S.heights.getD o 0)) = (c1P S c1 (.table o c)).eval t
  inverse : ∀ o < 6, ev (.inverse o) (w.take (S.heights.getD o 0)) = (c1P S c1 (.inverse o)).eval t
  memory : ∀ k, ev (.memory k) (w.take S.logMemory) = (c1P S c1 (.memory k)).eval t
  slot : ∀ j g, InF (term (.qflockSlot j) y g) → ev (.qflockSlot j) y = (slotP S c1 j).eval t

/-- A sent value of a table's part. -/
def sentVal (part : TablePart E) (c : ℕ) : E := (part.sent.getD c none).getD default

theorem eK_zeroE : eK 0 = 0 := rfl

/-! ## The folds keep their terms -/

theorem slotFold_mono (table : Table) (r : ℕ) (y : List E) (lift : E) :
    ∀ (L : List (String × ℕ)) (acc : ConstraintAcc), ∀ tm ∈ acc.2.1,
      tm ∈ (L.foldl (constraintSlotStepE table r w y lift gamma) acc).2.1
  | [], _, _, h => h
  | (name, col) :: L, ⟨known, terms, power⟩, tm, h => by
    rw [List.foldl_cons]
    refine slotFold_mono table r y lift L _ tm ?_
    unfold constraintSlotStepE
    dsimp only
    rcases keccakSlot name with _ | slot
    · exact h
    · simp [h]

theorem tableStep_mono (acc : ConstraintAcc) (tp : Table × TablePart E) :
    ∀ tm ∈ acc.2.1, tm ∈ (constraintTableStepE S gamma t w acc tp).2.1 := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨tab, part⟩ := tp
  intro tm h
  unfold constraintTableStepE
  dsimp only
  split_ifs
  · exact absurd (by assumption : tab.opcode = opJump) (by
      intro hj; have hk : tab.opcode = opSha3 := by assumption
      rw [hj] at hk; exact absurd hk (by decide))
  · exact slotFold_mono gamma w tab _ _ _ _ _ tm (by simp [h])
  · simp [h]
  · simp [h]

theorem tablesFold_mono : ∀ (L : List (Table × TablePart E)) (acc : ConstraintAcc), ∀ tm ∈ acc.2.1,
    tm ∈ (L.foldl (constraintTableStepE S gamma t w) acc).2.1
  | [], _, _, h => h
  | tp :: L, acc, tm, h => tablesFold_mono L _ tm (tableStep_mono S gamma t w acc tp tm h)

theorem linesFold_mono (lm : ℕ) (lift : E) : ∀ (L : List ((E × E) × ℕ)) (acc : ConstraintAcc), ∀ tm ∈ acc.2.1,
    tm ∈ (L.foldl (constraintLineStepE lm w lift gamma t) acc).2.1
  | [], _, _, h => h
  | ((low, high), k) :: L, ⟨known, terms, power⟩, tm, h => by
    rw [List.foldl_cons]
    exact linesFold_mono lm lift L _ tm (by simp [constraintLineStepE, h])

/-- **The slots' fold**: each lane tied to its `q_flock` slot. -/
theorem slotFold_spec (y : List E) (InF : Term E → Prop) (hev : EvOK S c1 t w ev y InF) (table : Table)
    (h6 : table.opcode < 6) (r : ℕ) (hr : r = S.heights.getD table.opcode 0)
    (lift : E) (hlift : lift = (liftP r S.constraintVars).eval t) :
    ∀ (L : List (String × ℕ)) (known : E) (terms : Array (Term E)) (k : ℕ),
      (∀ tm ∈ (L.foldl (constraintSlotStepE table r w y lift gamma) (known, terms, gamma ^ k)).2.1, InF tm) →
      (L.foldl (constraintSlotStepE table r w y lift gamma) (known, terms, gamma ^ k)).1 +
          readC ev (L.foldl (constraintSlotStepE table r w y lift gamma) (known, terms, gamma ^ k)).2.1 =
        known + readC ev terms + cSum gamma t k (L.filterMap fun nc ↦ (keccakSlot nc.1).map fun slot ↦
          (liftP r S.constraintVars, c1P S c1 (.table table.opcode nc.2) + slotP S c1 slot +
            C (eK (keccakSlotOffset nc.1)))) ∧
      (L.foldl (constraintSlotStepE table r w y lift gamma) (known, terms, gamma ^ k)).2.2 =
        gamma ^ (k + (L.filterMap fun nc ↦ (keccakSlot nc.1).map fun slot ↦
          (liftP r S.constraintVars, c1P S c1 (.table table.opcode nc.2) + slotP S c1 slot +
            C (eK (keccakSlotOffset nc.1)))).length)
  | [], known, terms, k, _ => by simp [cSum_nil]
  | (name, col) :: L, known, terms, k, hF => by
    rw [List.foldl_cons] at hF ⊢
    rcases hs : keccakSlot name with _ | slot
    · have e : constraintSlotStepE table r w y lift gamma (known, terms, gamma ^ k) (name, col) =
          (known, terms, gamma ^ k) := by simp [constraintSlotStepE, hs]
      rw [e] at hF ⊢
      rw [List.filterMap_cons]
      simp only [hs, Option.map_none]
      exact slotFold_spec y InF hev table h6 r hr lift hlift L known terms k hF
    · have e : constraintSlotStepE table r w y lift gamma (known, terms, gamma ^ k) (name, col) =
          (if keccakSlotOffset name ≠ 0 then known + gamma ^ k * lift * eK (keccakSlotOffset name) else known,
            (terms.push (term (.table table.opcode col) (w.take r) (gamma ^ k * lift))).push
              (term (.qflockSlot slot) y (gamma ^ k * lift)), gamma ^ (k + 1)) := by
        simp [constraintSlotStepE, hs, pow_succ]
      rw [e] at hF ⊢
      rw [List.filterMap_cons]
      simp only [hs, Option.map_some]
      have hin := hF (term (.qflockSlot slot) y (gamma ^ k * lift)) (slotFold_mono gamma w table r y lift L _ _ (by simp))
      obtain ⟨i1, i2⟩ := slotFold_spec y InF hev table h6 r hr lift hlift L _ _ (k + 1) hF
      refine ⟨?_, by rw [i2]; simp [List.length_cons]; ring_nf⟩
      rw [i1, cSum_cons, readC_push, readC_push]
      simp only [term, Polynomial.eval_mul, Polynomial.eval_add, eval_C, ← hlift]
      subst hr
      rw [hev.table _ h6, hev.slot _ _ hin]
      split_ifs with ho
      · ring
      · simp only [not_not] at ho
        rw [ho, eK_zeroE]
        ring

theorem foldl_prod_map (f : ℕ → E) : ∀ (l : List ℕ) (c : E),
    l.foldl (fun acc x ↦ acc * f x) c = c * (l.map f).prod
  | [], c => by simp
  | x :: l, c => by rw [List.foldl_cons, foldl_prod_map f l, List.map_cons, List.prod_cons]; ring

theorem vanishingRatioE_eval (S : Shape) (t : E) (r : ℕ) (hr : S.constraintVars ≤ nD S) :
    vanishingRatioE (wOf S t) r S.constraintVars = (liftP r S.constraintVars).eval t := by
  unfold vanishingRatioE liftP
  rw [Polynomial.eval_list_prod, List.map_map, foldl_mul_init, one_mul]
  have key : ∀ (l : List ℕ), (∀ j ∈ l, j < nD S) → l.foldl (fun acc j ↦ acc * ((wOf S t)[j]! + 1)) 1 =
      (l.map ((Polynomial.eval t) ∘ fun j ↦ digitP j + 1)).prod := by
    intro l hl
    rw [foldl_prod_map (fun j ↦ (wOf S t)[j]! + 1), one_mul]
    exact congrArg List.prod (List.map_congr_left fun j hj ↦ by
      simp [wOf_bang S t (hl j hj)])
  exact key _ fun j hj ↦ by simp at hj; omega

/-- **A table's step** of the constraint relation: its constraints, each at the next power of `γ`. -/
theorem tableStep_spec (y : List E) (InF : Term E → Prop) (hev : EvOK S c1 t w ev y InF)
    (hy : y = coordinatesAtE t (coordinateFunctionals (S.heights.getD opSha3 0))) (tab : Table) (h6 : tab.opcode < 6)
    (part : TablePart E)
    (hsent : ∀ c ∈ sentColumns tab, sentVal part c = (c1P S c1 (.table tab.opcode c)).eval t)
    (hjump : tab.opcode = opJump → colIndex tab.columns "b" ∈ sentColumns tab ∧
      colIndex tab.columns "v_cond" ∈ sentColumns tab)
    (hlift : vanishingRatioE w (S.heights.getD tab.opcode 0) S.constraintVars =
      (liftP (S.heights.getD tab.opcode 0) S.constraintVars).eval t)
    (known : E) (terms : Array (Term E)) (k : ℕ)
    (hF : ∀ tm ∈ (constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tab, part)).2.1, InF tm) :
    (constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tab, part)).1 +
        readC ev (constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tab, part)).2.1 =
      known + readC ev terms + cSum gamma t k (tableConstraintsP S c1 tab) ∧
    (constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tab, part)).2.2 =
      gamma ^ (k + (tableConstraintsP S c1 tab).length) := by
  have hcount : tab.countColumns.foldl (fun acc c ↦ acc * (part.sent.getD c none).getD default) 1 =
      (tab.countColumns.map fun c ↦ (c1P S c1 (.table tab.opcode c)).eval t).prod := by
    rw [foldl_prod_map (fun c ↦ (part.sent.getD c none).getD default), one_mul]
    exact congrArg List.prod (List.map_congr_left fun c hc ↦
      hsent c (List.mem_append_left _ hc))
  have hP : (tab.countColumns.map fun c ↦ (c1P S c1 (.table tab.opcode c)).eval t).prod =
      ((tab.countColumns.map fun c ↦ c1P S c1 (.table tab.opcode c)).prod).eval t := by
    rw [Polynomial.eval_list_prod, List.map_map]; rfl
  by_cases hJ : tab.opcode = opJump
  · have hK : ¬ tab.opcode = opSha3 := by rw [hJ]; decide
    obtain ⟨hb, hv⟩ := hjump hJ
    have eb := hsent _ hb
    have ev' := hsent _ hv
    unfold sentVal at eb ev'
    simp only [constraintTableStepE, tableConstraintsP, ite_eq_left hJ, ite_eq_right hK, hcount, hlift]
    refine ⟨?_, by simp [pow_succ, mul_assoc]⟩
    simp only [List.cons_append, List.nil_append, List.append_nil, cSum_cons, cSum_nil, readC_push, term, eb, ev',
      hev.table _ h6, hev.inverse _ h6, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, ← hP]
    ring
  · by_cases hK : tab.opcode = opSha3
    · have hy' : y = coordinatesAtE t (coordinateFunctionals (S.heights.getD tab.opcode 0)) := by rw [hK]; exact hy
      simp only [constraintTableStepE, tableConstraintsP, ite_eq_right hJ, ite_eq_left hK, hcount, hlift,
        List.nil_append, ← hy', ← pow_succ] at hF ⊢
      obtain ⟨i1, i2⟩ := slotFold_spec S c1 gamma t w ev y InF hev tab h6 (S.heights.getD tab.opcode 0) rfl _ rfl
        tab.columns.zipIdx _ _ (k + 1) hF
      refine ⟨?_, ?_⟩
      · rw [i1, List.singleton_append, cSum_cons, readC_push]
        simp only [term, hev.inverse _ h6, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, ← hP]
        ring
      · rw [i2]; simp only [List.singleton_append, List.length_cons]; ring_nf
    · simp only [constraintTableStepE, tableConstraintsP, ite_eq_right hJ, ite_eq_right hK, hcount, hlift,
        List.nil_append, List.append_nil]
      refine ⟨?_, by simp [pow_succ]⟩
      simp only [cSum_cons, cSum_nil, readC_push, term, hev.inverse _ h6, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, ← hP]
      ring

/-- **The constraint relation's fold over the tables.** -/
theorem tablesFold_spec (y : List E) (InF : Term E → Prop) (hev : EvOK S c1 t w ev y InF)
    (hy : y = coordinatesAtE t (coordinateFunctionals (S.heights.getD opSha3 0))) :
    ∀ (L : List (Table × TablePart E)),
      (∀ tp ∈ L, tp.1.opcode < 6 ∧ (∀ c ∈ sentColumns tp.1, sentVal tp.2 c = (c1P S c1 (.table tp.1.opcode c)).eval t) ∧
        (tp.1.opcode = opJump → colIndex tp.1.columns "b" ∈ sentColumns tp.1 ∧
          colIndex tp.1.columns "v_cond" ∈ sentColumns tp.1) ∧
        vanishingRatioE w (S.heights.getD tp.1.opcode 0) S.constraintVars =
          (liftP (S.heights.getD tp.1.opcode 0) S.constraintVars).eval t) →
      ∀ (known : E) (terms : Array (Term E)) (k : ℕ),
      (∀ tm ∈ (L.foldl (constraintTableStepE S gamma t w) (known, terms, gamma ^ k)).2.1, InF tm) →
      (L.foldl (constraintTableStepE S gamma t w) (known, terms, gamma ^ k)).1 +
          readC ev (L.foldl (constraintTableStepE S gamma t w) (known, terms, gamma ^ k)).2.1 =
        known + readC ev terms + cSum gamma t k (L.flatMap fun tp ↦ tableConstraintsP S c1 tp.1) ∧
      (L.foldl (constraintTableStepE S gamma t w) (known, terms, gamma ^ k)).2.2 =
        gamma ^ (k + (L.flatMap fun tp ↦ tableConstraintsP S c1 tp.1).length)
  | [], _, known, terms, k, _ => by simp [cSum_nil]
  | tp :: L, hL, known, terms, k, hF => by
    obtain ⟨h0, h1, h2, h3⟩ := hL tp List.mem_cons_self
    rw [List.foldl_cons] at hF ⊢
    obtain ⟨s1, s2⟩ := tableStep_spec S c1 gamma t w ev y InF hev hy tp.1 h0 tp.2 h1 h2 h3 known terms k
      fun tm htm ↦ hF tm (tablesFold_mono S gamma t w L _ tm htm)
    have hstep : constraintTableStepE S gamma t w (known, terms, gamma ^ k) tp =
        ((constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tp.1, tp.2)).1,
          (constraintTableStepE S gamma t w (known, terms, gamma ^ k) (tp.1, tp.2)).2.1,
          gamma ^ (k + (tableConstraintsP S c1 tp.1).length)) := by
      rw [← s2]
    rw [hstep] at hF ⊢
    obtain ⟨i1, i2⟩ := tablesFold_spec y InF hev hy L (fun tp' h ↦ hL tp' (List.mem_cons_of_mem _ h)) _ _
      (k + (tableConstraintsP S c1 tp.1).length) hF
    rw [i1, i2, List.flatMap_cons, cSum_append, List.length_append]
    refine ⟨?_, by rw [add_assoc]⟩
    linear_combination s1

/-- **The constraint relation's fold over the public lines.** -/
theorem linesFold_spec (y : List E) (InF : Term E → Prop) (hev : EvOK S c1 t w ev y InF)
    (hl : vanishingRatioE w 1 S.constraintVars = (liftP 1 S.constraintVars).eval t) :
    ∀ (L : List ((E × E) × ℕ)) (known : E) (terms : Array (Term E)) (k : ℕ),
      (L.foldl (constraintLineStepE S.logMemory w (vanishingRatioE w 1 S.constraintVars) gamma t)
          (known, terms, gamma ^ k)).1 +
        readC ev (L.foldl (constraintLineStepE S.logMemory w (vanishingRatioE w 1 S.constraintVars) gamma t)
          (known, terms, gamma ^ k)).2.1 =
      known + readC ev terms + cSum gamma t k (L.map fun lk ↦
        (liftP 1 S.constraintVars, c1P S c1 (.memory lk.2) + C lk.1.1 + X * C (lk.1.1 + lk.1.2)))
  | [], known, terms, k => by simp [cSum_nil]
  | ((low, high), j) :: L, known, terms, k => by
    rw [List.foldl_cons]
    have e : constraintLineStepE S.logMemory w (vanishingRatioE w 1 S.constraintVars) gamma t
        (known, terms, gamma ^ k) ((low, high), j) =
        (known + gamma ^ k * vanishingRatioE w 1 S.constraintVars * (low + t * (low + high)),
          terms.push (term (.memory j) (w.take S.logMemory) (gamma ^ k * vanishingRatioE w 1 S.constraintVars)),
          gamma ^ (k + 1)) := by
      simp [constraintLineStepE, pow_succ]
    rw [e, linesFold_spec y InF hev hl L _ _ (k + 1), List.map_cons, cSum_cons, readC_push]
    simp only [term, hev.memory, Polynomial.eval_mul, Polynomial.eval_add, eval_C, Polynomial.eval_X, hl]
    ring

/-- **The constraint relation's terms and value at `t`**: `Σ_i γ^i M_i(t) W_i(t)` and the quotient's term. -/
theorem constraintRelationE_read (pw : List E) (cv : E) (parts : List (TablePart E)) (hparts : parts.length = 6)
    (hsent : ∀ o < 6, ∀ c ∈ sentColumns (tables.getD o default),
      sentVal (parts.getD o default) c = (c1P S c1 (.table (tables.getD o default).opcode c)).eval t)
    (hw : w = wOf S t) (y : List E) (InF : Term E → Prop) (hev : EvOK S c1 t w ev y InF)
    (hF : ∀ tm ∈ (constraintRelationE S parts pw gamma t w cv).terms, InF tm)
    (hy : y = coordinatesAtE t (coordinateFunctionals (S.heights.getD opSha3 0))) :
    ((constraintRelationE S parts pw gamma t w cv).terms.map fun tm ↦ tm.coefficient * ev tm.column tm.point).sum +
        (constraintRelationE S parts pw gamma t w cv).value =
      cSum gamma t 0 (constraintsP S c1 pw) + cv * w[S.constraintVars]! := by
  have hrw : S.constraintVars ≤ nD S := by unfold nD; omega
  have hlen6 : tables.length = 6 := tables_lengthE
  have hF' : ∀ tm ∈ ((tables.zip parts).foldl (constraintTableStepE S gamma t w) ((0 : E), (#[] : Array (Term E)),
      gamma ^ 0)).2.1, InF tm := fun tm htm ↦ hF tm (by
    unfold constraintRelationE
    dsimp only
    rw [Array.mem_toList_iff]
    exact linesFold_mono gamma t w _ _ _ _ tm (by rw [← pow_zero gamma]; exact htm))
  obtain ⟨a1, a2⟩ := tablesFold_spec S c1 gamma t w ev y InF hev hy (tables.zip parts) (fun tp htp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htp
    simp only [List.length_zip, hlen6, hparts, min_self] at hi
    simp only [List.getElem_zip]
    have ht : tables[i]'(by omega) = tables.getD i default := (List.getD_eq_getElem _ _ _).symm
    have hp : parts[i]'(by omega) = parts.getD i default := (List.getD_eq_getElem _ _ _).symm
    rw [ht, hp, tables_opcodeE i hi]
    refine ⟨hi, fun c hc ↦ by rw [hsent i hi c hc, tables_opcodeE i hi], fun hj ↦ ?_, ?_⟩
    · have := List.all_eq_true.mp jump_sent (tables.getD i default) (by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      rw [tables_opcodeE i hi] at this
      simp only [hj, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at this
      rw [hj]; exact this
    · rw [hw]; exact vanishingRatioE_eval S t _ hrw) 0 #[] 0 hF'
  have hzip : (tables.zip parts).flatMap (fun tp ↦ tableConstraintsP S c1 tp.1) =
      tables.flatMap (tableConstraintsP S c1) := by
    rw [← List.flatMap_map (f := Prod.fst) (g := tableConstraintsP S c1), List.map_fst_zip (by omega)]
  rw [hzip] at a1 a2
  unfold constraintRelationE
  dsimp only
  generalize hA : (tables.zip parts).foldl (constraintTableStepE S gamma t w) ((0 : E), (#[] : Array (Term E)), (1 : E)) = A
  have hA' : (tables.zip parts).foldl (constraintTableStepE S gamma t w) ((0 : E), (#[] : Array (Term E)), gamma ^ 0) =
      A := by rw [pow_zero, hA]
  rw [hA'] at a1 a2
  have hlines : [(pw[0]!, pw[2]!), (pw[1]!, pw[3]!), ((0 : E), (0 : E))] = linesOf pw := by
    simp only [linesOf, bangE]
  rw [hlines]
  obtain ⟨A1, A2, A3⟩ := A
  simp only at a2
  rw [a2]
  have b1 := linesFold_spec S c1 gamma t w ev y InF hev (by rw [hw]; exact vanishingRatioE_eval S t 1 hrw)
    (linesOf pw).zipIdx A1 A2 (0 + (tables.flatMap (tableConstraintsP S c1)).length)
  have hcs : cSum gamma t 0 (constraintsP S c1 pw) = cSum gamma t 0 (tables.flatMap (tableConstraintsP S c1)) +
      cSum gamma t (0 + (tables.flatMap (tableConstraintsP S c1)).length) (linesP S c1 pw) := by
    rw [constraintsP, cSum_append]
  rw [hcs]
  simp only [readC] at b1 a1
  have : ((linesOf pw).zipIdx.map fun lk ↦
      (liftP 1 S.constraintVars, c1P S c1 (.memory lk.2) + C lk.1.1 + X * C (lk.1.1 + lk.1.2))) = linesP S c1 pw := rfl
  rw [this] at b1
  simp only [zero_add] at a1
  grind

end Fold

end Pi1.Ids

end

/-- info: 'Pi1.Ids.constraintRelationE_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.constraintRelationE_read
