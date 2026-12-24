-- New here: the tables' relations at `t` (their sent columns and their fingerprints) hold on the honest stacks.
module

public import Pi1.Complete.Core.Rel.Values.Linearise
public import Pi1.Complete.Core.Rel.Values.ReadBack

/-!
# The tables' relations at `t`

Each table's part (`Pi1.Sound.Code.tablePartE`) on the values the honest prover sends for it states:

* each sent column's value read back (`tableSent_holds`: the prover's value is the column's multilinear at the digits
  of `t`, `table_value`);
* each fingerprint the sent values do not give, read and bound (`boundRel_holds`: `linearise`'s terms and known part
  against the prover's fingerprint, `lineariseE_val`, `fingerprintAt_eq`).

**`tablePart_holds`**: every relation of a table's part holds, and **`tablesRels_holds`**: every relation of the
tables' fold (`mainRelsE`'s first part) holds, given the evaluated `flushesAgree`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-! ## A table's columns -/

theorem tables_opcode_nodup : (Spec.KeccakVm.tables.map Spec.KeccakVm.Table.opcode).Nodup := by decide

theorem tables_opcode_inj {t1 t2 : Spec.KeccakVm.Table} (h1 : t1 ∈ Spec.KeccakVm.tables)
    (h2 : t2 ∈ Spec.KeccakVm.tables) (h : t1.opcode = t2.opcode) : t1 = t2 :=
  List.inj_on_of_nodup_map tables_opcode_nodup h1 h2 h

/-- **A table's columns' values at `t`** (`valuesAt`'s `at_`). -/
def atArr (shape : Shape) (c1 : Array K) (w : List E) (table : Spec.KeccakVm.Table) : Array E :=
  (Array.range table.width).map fun c ↦ mleB (stackK (StackLayout.new (c1Columns shape)) c1 (.table table.opcode c)) w

/-- **A table's column at `t`** on the honest `C1` is the prover's value (`0` past the table's columns). -/
theorem table_value (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) {t : Spec.KeccakVm.Table}
    (ht : t ∈ Spec.KeccakVm.tables) (w : List E) (c : Nat) :
    columnAt (hst trace program c2 (Column.table t.opcode c).commitment) (.table t.opcode c)
        (w.take (trace.shape.heights.getD t.opcode 0)) = (atArr trace.shape (c1Of trace) w t).getD c 0 := by
  by_cases hc : c < t.width
  · show mleLimbs (StackLayout.new (c1Columns trace.shape)) (c1Of trace) (.table t.opcode c)
      (w.take (trace.shape.heights.getD t.opcode 0)) = _
    rw [mleLimbs_kColumn _ _ _ w (limbs_kColumn fun v e hm ↦ ⟨(c1_table hm).1.le, (c1_table hm).2.1⟩)]
    simp [atArr, Array.getD_eq_getD_getElem?, hc]
  · have hnil : (StackLayout.new (c1Columns trace.shape)).limbs (.table t.opcode c) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨e, hm, -⟩ := mem_limbs hx
      obtain ⟨-, -, t', ht', hop, hlt⟩ := c1_table hm
      exact hc (tables_opcode_inj ht' ht hop ▸ hlt)
    have h0 : (atArr trace.shape (c1Of trace) w t).getD c 0 = 0 := by
      simp [atArr, Array.getD_eq_getD_getElem?, hc]
    rw [h0]
    show mleLimbs (StackLayout.new (c1Columns trace.shape)) (c1Of trace) (.table t.opcode c)
      (w.take (trace.shape.heights.getD t.opcode 0)) = 0
    rw [mleLimbs_eq]
    unfold limbValue
    rw [hnil]
    simp

/-! ## Folds -/

/-- An invariant kept by each step holds after the fold. -/
theorem foldl_inv {α σ : Type} (P : σ → Prop) (step : σ → α → σ) :
    ∀ (l : List α) (s : σ), P s → (∀ s a, a ∈ l → P s → P (step s a)) → P (l.foldl step s)
  | [], _, h, _ => h
  | a :: l, s, h, hs =>
    foldl_inv P step l (step s a) (hs s a (List.mem_cons_self ..) h) fun s' b hb ↦ hs s' b (List.mem_cons_of_mem _ hb)

/-- `foldReads` on concatenated chunks folds over the chunks. -/
theorem foldReads_flatMap {σ α : Type} (step : σ → α → List E → σ) (k : α → Nat) (g : α → List E) :
    ∀ (l : List α) (s : σ) (rest : List E), (∀ a ∈ l, (g a).length = k a) →
      foldReads step k l s (l.flatMap g ++ rest) = l.foldl (fun s a ↦ step s a (g a)) s
  | [], _, _, _ => rfl
  | a :: l, s, rest, h => by
    have ha := h a (List.mem_cons_self ..)
    simp only [foldReads, List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [List.take_left' ha, List.drop_left' ha]
    exact foldReads_flatMap step k g l _ rest fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

theorem foldReads_flatMap' {σ α : Type} (step : σ → α → List E → σ) (k : α → Nat) (g : α → List E)
    (l : List α) (s : σ) (h : ∀ a ∈ l, (g a).length = k a) :
    foldReads step k l s (l.flatMap g) = l.foldl (fun s a ↦ step s a (g a)) s := by
  simpa using foldReads_flatMap step k g l s [] h

/-! ## The sent columns -/

/-- Zipping a list with its image pairs each element with its value. -/
theorem zip_map_self (f : Nat → E) : ∀ l : List Nat, l.zip (l.map f) = l.map fun c ↦ (c, f c)
  | [] => rfl
  | c :: l => by simp [zip_map_self f l]

/-- **The sent columns read back**: `tableSentE`'s sent values are the columns' (`SentAt`), and its relations hold. -/
theorem tableSent_holds (st : Stacks) (t : Spec.KeccakVm.Table) (pt : List E) (colAt : Nat → E)
    (hcol : ∀ c, columnAt (st (Column.table t.opcode c).commitment) (.table t.opcode c) pt = colAt c) :
    SentAt colAt (tableSentE t pt ((sentColumns t).map colAt)).1 ∧
      ∀ r ∈ (tableSentE t pt ((sentColumns t).map colAt)).2, RelationHolds st r := by
  unfold tableSentE
  rw [zip_map_self]
  refine foldl_inv (fun acc : Array (Option E) × Array (Relation E) ↦
      SentAt colAt acc.1 ∧ ∀ r ∈ acc.2, RelationHolds st r) _ _ _ ⟨?_, ?_⟩ ?_
  · intro i v hv
    simp [Array.getElem?_replicate] at hv
    split_ifs at hv <;> simp at hv
  · simp
  · intro acc cv hcv ⟨h1, h2⟩
    obtain ⟨c, hcv⟩ := List.mem_map.mp hcv
    obtain ⟨-, rfl⟩ := hcv
    refine ⟨fun i v hv ↦ ?_, fun r hr ↦ ?_⟩
    · by_cases h : c = i
      · subst h
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self] at hv
        split_ifs at hv
        · simp at hv
          exact hv.symm
        · simp at hv
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h] at hv
        exact h1 i v hv
    · rcases Array.mem_push.mp hr with hr | rfl
      · exact h2 r hr
      · exact holds_single st _ (fun _ h ↦ by cases h) pt _ (hcol c)

/-! ## The fingerprints -/

/-- **A fingerprint read and bound**: `linearise`'s terms on the table's columns and the prover's fingerprint less
its known part. -/
theorem boundRel_holds (st : Stacks) (t : Spec.KeccakVm.Table) (pt : List E) (colAt : Nat → E)
    (hcol : ∀ c, columnAt (st (Column.table t.opcode c).commitment) (.table t.opcode c) pt = colAt c)
    (tuple : List Form) (weights : Array E) (beta : E) (sent : Array (Option E)) (hsent : SentAt colAt sent)
    (width : Nat) (hex : ∀ f ∈ tuple, ∀ mc ∈ f.terms, monoExact (sent.map Option.isSome) width mc = true) :
    RelationHolds st ⟨(lineariseE tuple weights.toList sent).2.map (fun (c, k) ↦ term (.table t.opcode c) pt k),
      fingerprintAt tuple weights beta colAt + beta + (lineariseE tuple weights.toList sent).1⟩ := by
  unfold RelationHolds
  have hv : ∀ p : Nat × E, termValue st (term (.table t.opcode p.1) pt p.2) = p.2 * colAt p.1 := fun p ↦ by
    rw [termValue_term _ _ (fun _ h ↦ by cases h), hcol]
  have hsum : (((lineariseE tuple weights.toList sent).2.map (fun (c, k) ↦ term (.table t.opcode c) pt k)).map
      (termValue st)).sum = termsVal colAt (lineariseE tuple weights.toList sent).2 := by
    rw [List.map_map]
    unfold termsVal
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    obtain ⟨c, k⟩ := p
    exact hv (c, k)
  rw [hsum, fingerprintAt_eq]
  have hl := lineariseE_val colAt tuple weights.toList sent hsent width hex
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination hl - (beta + (lineariseE tuple weights.toList sent).1) * h2

/-! ## A flush's step -/

theorem tupleExact_mono {pattern : Array Bool} {width : Nat} {tuple : List Form}
    (h : tupleExact pattern width tuple = true) : ∀ f ∈ tuple, ∀ mc ∈ f.terms, monoExact pattern width mc = true := by
  intro f hf mc hmc
  simp only [tupleExact, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 f hf mc hmc

/-- What `tableAgrees` says of one flush. -/
theorem tableAgrees_flush {t : Spec.KeccakVm.Table} (h : tableAgrees t = true) {pp : List Form × List Form}
    (hpp : pp ∈ t.flushes.pull.zip t.flushes.push) :
    tupleExact (sentPatternE t) t.width pp.1 = true ∧ tupleExact (sentPatternE t) t.width pp.2 = true ∧
      readsUnsent pp.1 (sentMarks t) = !(lineariseColsE pp.1 16 (sentPatternE t)).isEmpty ∧
      readsUnsent (flushDifference pp.2 pp.1) (sentMarks t) =
        !(lineariseColsE (flushDifference pp.2 pp.1) 16 (sentPatternE t)).isEmpty := by
  simp only [tableAgrees, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have := h.2 pp hpp
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- The fingerprints the prover sends for one flush. -/
def flushVals (t : Spec.KeccakVm.Table) (fp : List Form → E) (pp : List Form × List Form) : List E :=
  (if readsUnsent pp.1 (sentMarks t) then [fp pp.1] else []) ++
    (if readsUnsent (flushDifference pp.2 pp.1) (sentMarks t) then [fp pp.2] else [])

/-- **A flush's step**: the relations it adds hold. -/
theorem flushStep_holds (st : Stacks) {t : Spec.KeccakVm.Table} (hagree : tableAgrees t = true) (pt : List E)
    (colAt : Nat → E)
    (hcol : ∀ c, columnAt (st (Column.table t.opcode c).commitment) (.table t.opcode c) pt = colAt c)
    (weights : Array E) (hw : weights.size = 16) (beta : E) (sent : Array (Option E)) (hsent : SentAt colAt sent)
    (hpat : sent.map Option.isSome = sentPatternE t) (pp : List Form × List Form)
    (hpp : pp ∈ t.flushes.pull.zip t.flushes.push) (acc : E × E × Array (Relation E))
    (hacc : ∀ r ∈ acc.2.2, RelationHolds st r) :
    ∀ r ∈ (flushStepE t pt weights.toList beta sent acc pp
      (flushVals t (fun tuple ↦ fingerprintAt tuple weights beta colAt) pp)).2.2, RelationHolds st r := by
  obtain ⟨hex1, hex2, hr1, hr2⟩ := tableAgrees_flush hagree hpp
  have hlen : weights.toList.length = 16 := by rw [Array.length_toList, hw]
  rw [← isEmpty_lineariseE pp.1 weights.toList hlen sent hpat] at hr1
  rw [← isEmpty_lineariseE (flushDifference pp.2 pp.1) weights.toList hlen sent hpat] at hr2
  have hexS : ∀ tuple, tupleExact (sentPatternE t) t.width tuple = true →
      ∀ f ∈ tuple, ∀ mc ∈ f.terms, monoExact (sent.map Option.isSome) t.width mc = true := fun tuple h ↦ by
    rw [hpat]
    exact tupleExact_mono h
  have hb1 := boundRel_holds st t pt colAt hcol pp.1 weights beta sent hsent t.width (hexS _ hex1)
  have hb2 := boundRel_holds st t pt colAt hcol pp.2 weights beta sent hsent t.width (hexS _ hex2)
  obtain ⟨pull, push, rels⟩ := acc
  obtain ⟨pulled, pushed⟩ := pp
  simp only at hr1 hr2 hb1 hb2 hacc
  unfold flushVals
  simp only
  rcases hL : lineariseE pulled weights.toList sent with ⟨known, terms⟩
  rcases hD : lineariseE (flushDifference pushed pulled) weights.toList sent with ⟨kd, dterms⟩
  rcases hP : lineariseE pushed weights.toList sent with ⟨kp, pterms⟩
  rw [hL] at hr1 hb1
  rw [hD] at hr2
  rw [hP] at hb2
  simp only at hr1 hr2 hb1 hb2
  intro r hr
  simp only [flushStepE, hL, hD, hP] at hr
  by_cases h1 : terms.isEmpty = true
  · have hu1 : readsUnsent pulled (sentMarks t) = false := by rw [hr1, h1]; rfl
    by_cases h2 : dterms.isEmpty = true
    · simp only [h1, h2, ↓reduceIte] at hr
      exact hacc r hr
    · have hu2 : readsUnsent (flushDifference pushed pulled) (sentMarks t) = true := by
        rw [hr2]
        simpa using h2
      simp only [h1, h2, hu1, hu2, ↓reduceIte, Bool.false_eq_true] at hr
      rcases Array.mem_push.mp hr with hr | rfl
      · exact hacc r hr
      · exact hb2
  · have hu1 : readsUnsent pulled (sentMarks t) = true := by
      rw [hr1]
      simpa using h1
    by_cases h2 : dterms.isEmpty = true
    · simp only [h1, h2, hu1, ↓reduceIte, Bool.false_eq_true] at hr
      rcases Array.mem_push.mp hr with hr | rfl
      · exact hacc r hr
      · exact hb1
    · have hu2 : readsUnsent (flushDifference pushed pulled) (sentMarks t) = true := by
        rw [hr2]
        simpa using h2
      simp only [h1, h2, hu1, hu2, ↓reduceIte, Bool.false_eq_true] at hr
      rcases Array.mem_push.mp hr with hr | rfl
      · rcases Array.mem_push.mp hr with hr | rfl
        · exact hacc r hr
        · exact hb1
      · exact hb2

/-! ## A table's part -/

/-- **The values the prover sends for a table**: its sent columns', then each flush's fingerprints. -/
def tableChunk (t : Spec.KeccakVm.Table) (colAt : Nat → E) (fp : List Form → E) : List E :=
  (sentColumns t).map colAt ++ (t.flushes.pull.zip t.flushes.push).flatMap (flushVals t fp)

theorem length_flushVals {t : Spec.KeccakVm.Table} (hagree : tableAgrees t = true) (fp : List Form → E)
    {pp : List Form × List Form} (hpp : pp ∈ t.flushes.pull.zip t.flushes.push) :
    (flushVals t fp pp).length = flushReadsE (sentPatternE t) pp := by
  obtain ⟨-, -, hr1, hr2⟩ := tableAgrees_flush hagree hpp
  unfold flushVals flushReadsE
  rw [hr1, hr2]
  cases (lineariseColsE pp.1 16 (sentPatternE t)).isEmpty <;>
    cases (lineariseColsE (flushDifference pp.2 pp.1) 16 (sentPatternE t)).isEmpty <;> rfl

/-- A table's chunk has `tableReadsE t` values. -/
theorem length_tableChunk {t : Spec.KeccakVm.Table} (hagree : tableAgrees t = true) (colAt : Nat → E)
    (fp : List Form → E) : (tableChunk t colAt fp).length = tableReadsE t := by
  unfold tableChunk tableReadsE
  rw [List.length_append, List.length_map, List.length_flatMap]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun pp hpp ↦ length_flushVals hagree fp hpp)

/-- **A table's part's relations hold** on the values the prover sends for it. -/
theorem tablePart_holds (st : Stacks) {t : Spec.KeccakVm.Table} (hagree : tableAgrees t = true) (logHeight : Nat)
    (weights : Array E) (hw : weights.size = 16) (beta : E) (point : List E) (colAt : Nat → E)
    (hcol : ∀ c, columnAt (st (Column.table t.opcode c).commitment) (.table t.opcode c) (point.take logHeight) =
      colAt c) :
    ∀ r ∈ (tablePartE t logHeight weights.toList beta point
      (tableChunk t colAt fun tuple ↦ fingerprintAt tuple weights beta colAt)).1.2, RelationHolds st r := by
  have hn : ((sentColumns t).map colAt).length = (sentColumns t).length := List.length_map ..
  unfold tablePartE tableChunk
  simp only [List.take_left' hn, List.drop_left' hn]
  rcases hS : tableSentE t (point.take logHeight) ((sentColumns t).map colAt) with ⟨sent, rels⟩
  have hsent := tableSent_holds st t (point.take logHeight) colAt hcol
  rw [hS] at hsent
  have hpat := pattern_tableSent t (point.take logHeight) ((sentColumns t).map colAt) hn
  rw [hS] at hpat
  simp only
  rw [foldReads_flatMap' _ _ _ _ _ (fun pp hpp ↦ length_flushVals hagree _ hpp)]
  · rcases hF : List.foldl _ ((1 : E), (1 : E), rels) (t.flushes.pull.zip t.flushes.push) with ⟨pull, push, rels'⟩
    have hinv := foldl_inv (fun acc : E × E × Array (Relation E) ↦ ∀ r ∈ acc.2.2, RelationHolds st r)
      (fun s pp ↦ flushStepE t (point.take logHeight) weights.toList beta sent s pp
        (flushVals t (fun tuple ↦ fingerprintAt tuple weights beta colAt) pp))
      (t.flushes.pull.zip t.flushes.push) ((1 : E), (1 : E), rels) hsent.2
      (fun s pp hpp hs ↦ flushStep_holds st hagree _ colAt hcol weights hw beta sent hsent.1 hpat pp hpp s hs)
    rw [hF] at hinv
    intro r hr
    exact hinv r (by simpa using hr)

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.table_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.table_value

/-- info: 'Pi1.Complete.Core.Values.tableSent_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.tableSent_holds

/-- info: 'Pi1.Complete.Core.Values.boundRel_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.boundRel_holds

/-- info: 'Pi1.Complete.Core.Values.flushStep_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.flushStep_holds

/-- info: 'Pi1.Complete.Core.Values.tablePart_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.tablePart_holds
