-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniSound/UniSound/Ids/Facts.lean (`linearise_spec`, `tablePartOf_spec`) and
-- formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Facts.lean (`TablesLinK`, `tablePartOf_specOf`), on the code
-- link's `tablePartE` (`Pi1.Sound.Code.Pure`).
module

public import Pi1.Ids.EvalHeap
-- The tables' column names are strings, whose tests the kernel evaluates with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

@[expose] public section

/-!
# A table's part at `t`

`tablePartE` reads a table's sent values (each bound to its column's claim at `w_{<h}`) and, flush by flush, the
fingerprints `linearise` cannot compute from them (each bound to the claims of the columns it leaves). Where those
relations hold, with `X c` the claim of column `c`:

* **`lineariseE_read`**: `linearise` splits `Σ_s eq(α, s) τ_s(X)` into what the sent values give and the terms it
  leaves, where every product of two columns has a sent one (`LinForms`);
* **`tablePartE_spec`**: the part's pull and push products are `Π_j (β + Σ_s eq(α, s) τ_s(X))` over the pulled and
  pushed tuples, and every sent value is its column's claim, at the Keccak VM's tables (`LinTable`, by `decide`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-! ## Forms' values -/

/-- A monomial's value (`linearise` reads degree at most two). -/
def monoVal (X : ℕ → E) (mc : List ℕ × E) : E :=
  match mc.1 with
  | [] => mc.2
  | [i] => mc.2 * X i
  | [i, j] => mc.2 * X i * X j
  | _ => 0

/-- A form's value. -/
def formVal (f : Form) (X : ℕ → E) : E := (f.terms.map (monoVal X)).sum

/-- A tuple's fingerprint without `β`: `Σ_s eq(α, s) τ_s(X)`. -/
def tupleVal (tuple : List Form) (weights : List E) (X : ℕ → E) : E :=
  ((tuple.zip weights).map fun fw ↦ fw.2 * formVal fw.1 X).sum

theorem monoVal_add (X : ℕ → E) (m : List ℕ) (a b : E) : monoVal X (m, a + b) = monoVal X (m, a) + monoVal X (m, b) := by
  unfold monoVal
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ <;> simp <;> ring

theorem formP_eval (f : Form) (cols : ℕ → Polynomial E) (t : E) :
    (formP f cols).eval t = formVal f (fun i ↦ (cols i).eval t) := by
  unfold formP formVal
  rw [eval_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun mc _ ↦ ?_)
  obtain ⟨m, c⟩ := mc
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ <;> simp [monoVal]

theorem tupleP_eval (tuple : List Form) (weights : List E) (cols : ℕ → Polynomial E) (t : E) :
    (tupleP tuple weights cols).eval t = tupleVal tuple weights (fun i ↦ (cols i).eval t) := by
  unfold tupleP tupleVal
  rw [eval_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun fw _ ↦ ?_)
  simp [formP_eval]

theorem addAt_val (X : ℕ → E) : ∀ (l : List (List ℕ × E)) (m : List ℕ) (v : E),
    ((Form.addAt l m v).map (monoVal X)).sum = (l.map (monoVal X)).sum + monoVal X (m, v)
  | [], m, v => by simp [Form.addAt]
  | (m', c) :: rest, m, v => by
    unfold Form.addAt
    split_ifs with h1 h2
    · simp only [beq_iff_eq] at h1
      subst h1
      simp only [List.map_cons, List.sum_cons, monoVal_add]
      ring
    · simp only [List.map_cons, List.sum_cons, zero_add]
      ring
    · simp only [List.map_cons, List.sum_cons, addAt_val X rest m v]
      ring

theorem formVal_addScaled (X : ℕ → E) (a b : Form) : formVal (a.addScaled b 1) X = formVal a X + formVal b X := by
  unfold Form.addScaled formVal
  dsimp only
  generalize a.terms = A
  induction b.terms generalizing A with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m, c⟩ := x
    rw [List.foldl_cons, ih, addAt_val, one_mul, List.map_cons, List.sum_cons]
    ring

theorem tupleVal_diff (X : ℕ → E) : ∀ (pushed pulled : List Form) (weights : List E), pushed.length = pulled.length →
    tupleVal (flushDifference pushed pulled) weights X = tupleVal pushed weights X + tupleVal pulled weights X
  | [], [], _, _ => by simp [tupleVal, flushDifference]
  | a :: as, b :: bs, [], _ => by simp [tupleVal, flushDifference]
  | a :: as, b :: bs, w :: ws, h => by
    have ih := tupleVal_diff X as bs ws (by simpa using h)
    simp only [flushDifference, tupleVal, List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, formVal_addScaled]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-! ## `linearise` -/

/-- The terms' reading. -/
def readT (X : ℕ → E) (terms : Array (ℕ × E)) : E := (terms.toList.map fun ck ↦ ck.2 * X ck.1).sum

theorem addTermE_read (X : ℕ → E) (terms : Array (ℕ × E)) (column : ℕ) (coefficient : E) :
    readT X (addTermE terms column coefficient) = readT X terms + coefficient * X column := by
  unfold addTermE
  split
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [beq_iff_eq] at hp
    unfold readT
    rw [getElem!_pos terms i hlt]
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    have := sum_map_set (fun x : ℕ × E ↦ x.2 * X x.1) terms.toList i (column, terms[i].2 + coefficient)
      (by simpa using hlt)
    simp only [Array.getElem_toList] at this
    rw [← hp] at this ⊢
    linear_combination this
  · unfold readT
    simp [List.sum_append]

/-- **Sent values are their columns' values.** -/
def SentOK (sent : Array (Option E)) (X : ℕ → E) : Prop := ∀ i v, sent[i]?.join = some v → v = X i

/-- `linearise`'s step adds the monomial's value, where a product of two columns has a sent one. -/
theorem lineariseStepE_read (sent : Array (Option E)) (X : ℕ → E) (hS : SentOK sent X) (wt : E)
    (acc : E × Array (ℕ × E)) (mc : List ℕ × E)
    (hlin : mc.1.length = 2 → (sent[mc.1.getD 0 0]?.join).isSome ∨ (sent[mc.1.getD 1 0]?.join).isSome) :
    (lineariseStepE sent wt acc mc).1 + readT X (lineariseStepE sent wt acc mc).2 =
      acc.1 + readT X acc.2 + wt * monoVal X mc := by
  obtain ⟨known, terms⟩ := acc
  obtain ⟨m, c⟩ := mc
  unfold lineariseStepE
  dsimp only
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ <;> simp [monoVal]
  simp only [hc, ↓reduceIte]
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · simp only [monoVal]; ring
  · rcases hi : sent[i]?.join with _ | v
    · simp only [hi, addTermE_read, monoVal]; ring
    · simp only [hi, monoVal, hS i v hi]; ring
  · rcases hi : sent[i]?.join with _ | a <;> rcases hj : sent[j]?.join with _ | b
    · have := hlin rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ, hi, hj, Option.isSome_none, Bool.false_eq_true,
        or_self] at this
    · simp only [hi, hj, addTermE_read, monoVal, hS j b hj]; ring
    · simp only [hi, hj, addTermE_read, monoVal, hS i a hi]; ring
    · simp only [hi, hj, monoVal, hS i a hi, hS j b hj]; ring
  · simp only [monoVal]; ring

/-- **Every product of two columns in a tuple has a sent column.** -/
def LinForms (cols : List ℕ) (tuple : List Form) : Bool :=
  tuple.all fun f ↦ f.terms.all fun mc ↦ mc.1.length != 2 || cols.contains (mc.1.getD 0 0) ||
    cols.contains (mc.1.getD 1 0)

/-- **`linearise` is the tuple's fingerprint**: what it gives plus its terms' reading. -/
theorem lineariseE_read (sent : Array (Option E)) (X : ℕ → E) (hS : SentOK sent X) (cols : List ℕ)
    (hsent : ∀ c ∈ cols, (sent[c]?.join).isSome) (tuple : List Form) (hlin : LinForms cols tuple = true)
    (weights : List E) :
    (lineariseE tuple weights sent).1 + ((lineariseE tuple weights sent).2.map fun ck ↦ ck.2 * X ck.1).sum =
      tupleVal tuple weights X := by
  unfold lineariseE tupleVal
  dsimp only
  have hinner' : ∀ (l : List (List ℕ × E)), (∀ mc ∈ l, mc.1.length != 2 || cols.contains (mc.1.getD 0 0) ||
      cols.contains (mc.1.getD 1 0)) → ∀ (wt : E) (acc : E × Array (ℕ × E)),
      (l.foldl (lineariseStepE sent wt) acc).1 + readT X (l.foldl (lineariseStepE sent wt) acc).2 =
        acc.1 + readT X acc.2 + wt * (l.map (monoVal X)).sum := by
    intro l
    induction l with
    | nil => intro _ _ acc; simp
    | cons mc l ih =>
      intro hf wt acc
      rw [List.foldl_cons, ih (fun mc' h ↦ hf mc' (List.mem_cons_of_mem _ h)) wt,
        lineariseStepE_read sent X hS wt acc mc fun h2 ↦ ?_]
      · simp only [List.map_cons, List.sum_cons]; ring
      · have := hf mc List.mem_cons_self
        simp only [h2, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at this
        rcases this with h | h
        · exact Or.inl (hsent _ h)
        · exact Or.inr (hsent _ h)
  have hinner : ∀ (f : Form), (∀ mc ∈ f.terms, mc.1.length != 2 || cols.contains (mc.1.getD 0 0) ||
      cols.contains (mc.1.getD 1 0)) → ∀ (wt : E) (acc : E × Array (ℕ × E)),
      (f.terms.foldl (lineariseStepE sent wt) acc).1 + readT X (f.terms.foldl (lineariseStepE sent wt) acc).2 =
        acc.1 + readT X acc.2 + wt * formVal f X := fun f hf ↦ hinner' f.terms hf
  have houter : ∀ (L : List (Form × E)), (∀ fw ∈ L, ∀ mc ∈ fw.1.terms, mc.1.length != 2 ||
      cols.contains (mc.1.getD 0 0) || cols.contains (mc.1.getD 1 0)) → ∀ (acc : E × Array (ℕ × E)),
      (L.foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc) acc).1 +
          readT X (L.foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc) acc).2 =
        acc.1 + readT X acc.2 + (L.map fun fw ↦ fw.2 * formVal fw.1 X).sum := by
    intro L
    induction L with
    | nil => intro _ acc; simp
    | cons fw L ih =>
      intro hL acc
      rw [List.foldl_cons, ih (fun fw' h ↦ hL fw' (List.mem_cons_of_mem _ h)),
        hinner fw.1 (hL fw List.mem_cons_self) fw.2 acc]
      simp only [List.map_cons, List.sum_cons]
      ring
  have h := houter (tuple.zip weights) (fun fw hfw mc hmc ↦ by
    have := List.all_eq_true.mp hlin fw.1 (List.of_mem_zip hfw).1
    exact List.all_eq_true.mp this mc hmc) (0, #[])
  simp only [readT, List.map_nil, List.sum_nil, add_zero, zero_add] at h
  exact h

/-! ## A table's sent values -/

theorem getElem?_set!_join (a : Array (Option E)) (c i : ℕ) (v : E) :
    (a.set! c (some v))[i]?.join = if c = i ∧ c < a.size then some v else a[i]?.join := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : c = i
  · subst h
    by_cases hc : c < a.size
    · simp [hc]
    · simp [hc]
  · simp [h]

/-- **`tableSentE`**: every sent value has its relation, every relation is a sent one, every sent column is sent
when the values suffice. -/
theorem tableSentE_spec (t : Table) (pt : List E) :
    ∀ (L : List (ℕ × E)) (acc : Array (Option E) × Array (Relation E)),
      (∀ i v, acc.1[i]?.join = some v → (⟨[term (.table t.opcode i) pt 1], v⟩ : Relation E) ∈ acc.2) →
      (∀ r ∈ acc.2, ∃ i v, r = (⟨[term (.table t.opcode i) pt 1], v⟩ : Relation E)) →
      let R := L.foldl (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
        (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) pt 1], cv.2⟩)) acc
      (∀ i v, R.1[i]?.join = some v → (⟨[term (.table t.opcode i) pt 1], v⟩ : Relation E) ∈ R.2) ∧
        (∀ r ∈ R.2, ∃ i v, r = (⟨[term (.table t.opcode i) pt 1], v⟩ : Relation E)) ∧ R.1.size = acc.1.size ∧
        ∀ c, (c ∈ L.map (·.1) ∧ c < acc.1.size) ∨ (acc.1[c]?.join).isSome → (R.1[c]?.join).isSome
  | [], acc, h1, h2 => ⟨h1, h2, rfl, fun c h ↦ match h with
    | .inl ⟨h, _⟩ => by simp at h
    | .inr h => h⟩
  | (c, v) :: L, acc, h1, h2 => by
    have ih := tableSentE_spec t pt L (acc.1.set! c (some v), acc.2.push ⟨[term (.table t.opcode c) pt 1], v⟩)
      (fun i v' h ↦ by
        rw [getElem?_set!_join] at h
        split_ifs at h with hc
        · cases h; obtain ⟨rfl, -⟩ := hc; exact Array.mem_push.mpr (Or.inr rfl)
        · exact Array.mem_push.mpr (Or.inl (h1 i v' h)))
      (fun r hr ↦ by
        rcases Array.mem_push.mp hr with hr | rfl
        · exact h2 r hr
        · exact ⟨c, v, rfl⟩)
    rw [List.foldl_cons]
    refine ⟨ih.1, ih.2.1, by rw [ih.2.2.1]; simp, fun c' hc' ↦ ih.2.2.2 c' ?_⟩
    simp only [Array.size_set!]
    rcases hc' with ⟨hm, hlt⟩ | hs
    · simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hm
      · right
        rw [getElem?_set!_join, ite_eq_left ⟨rfl, hlt⟩]
        rfl
      · exact Or.inl ⟨hm, hlt⟩
    · right
      rw [getElem?_set!_join]
      split_ifs
      · rfl
      · exact hs

/-! ## A table's flushes -/

section Flush

variable (t : Table) (pt weights : List E) (beta : E) (sent : Array (Option E)) (ev : Column → List E → E)

/-- A column's claim at the table's point. -/
def xOf (c : ℕ) : E := ev (.table t.opcode c) pt

theorem boundTerms_holds (terms : List (ℕ × E)) (v : E)
    (h : RelHolds ev ⟨terms.map fun ck ↦ term (.table t.opcode ck.1) pt ck.2, v⟩) :
    (terms.map fun ck ↦ ck.2 * xOf t pt ev ck.1).sum = v := by
  unfold RelHolds at h
  simp only [List.map_map] at h
  rw [← h]
  rfl

/-- The relations of a flush step are of table columns at the point. -/
def TableRels (rels : Array (Relation E)) : Prop :=
  ∀ r ∈ rels, ∀ tm ∈ r.terms, ∃ c k, tm = term (.table t.opcode c) pt k

theorem flushStepE_spec (cols : List ℕ) (hS : SentOK sent (xOf t pt ev))
    (hsent : ∀ c ∈ cols, (sent[c]?.join).isSome) (acc : E × E × Array (Relation E)) (pp : List Form × List Form)
    (vs : List E) (hl : pp.1.length = pp.2.length) (h1 : LinForms cols pp.1 = true) (h2 : LinForms cols pp.2 = true)
    (h3 : LinForms cols (flushDifference pp.2 pp.1) = true) :
    (∀ r ∈ acc.2.2, r ∈ (flushStepE t pt weights beta sent acc pp vs).2.2) ∧
      (TableRels t pt acc.2.2 → TableRels t pt (flushStepE t pt weights beta sent acc pp vs).2.2) ∧
      ((∀ r ∈ (flushStepE t pt weights beta sent acc pp vs).2.2, RelHolds ev r) →
        (flushStepE t pt weights beta sent acc pp vs).1 = acc.1 * (beta + tupleVal pp.1 weights (xOf t pt ev)) ∧
        (flushStepE t pt weights beta sent acc pp vs).2.1 = acc.2.1 * (beta + tupleVal pp.2 weights (xOf t pt ev))) := by
  obtain ⟨pull, push, rels⟩ := acc
  obtain ⟨pulled, pushed⟩ := pp
  have L1 := lineariseE_read sent _ hS cols hsent pulled h1 weights
  have L2 := lineariseE_read sent _ hS cols hsent pushed h2 weights
  have L3 := lineariseE_read sent _ hS cols hsent _ h3 weights
  rw [tupleVal_diff _ _ _ _ hl.symm] at L3
  rcases hA : lineariseE pulled weights sent with ⟨known, terms⟩
  rcases hB : lineariseE (flushDifference pushed pulled) weights sent with ⟨kd, dterms⟩
  rcases hC : lineariseE pushed weights sent with ⟨kp, pterms⟩
  rw [hA] at L1
  rw [hB] at L3
  rw [hC] at L2
  dsimp only at L1 L2 L3
  unfold flushStepE
  dsimp only
  simp only [hA, hB, hC]
  have hT : ∀ (ts : List (ℕ × E)) (v : E) (r : Relation E),
      r ∈ (#[] : Array (Relation E)).push ⟨ts.map fun ck ↦ term (.table t.opcode ck.1) pt ck.2, v⟩ →
        ∀ tm ∈ r.terms, ∃ c k, tm = term (.table t.opcode c) pt k := by
    intro ts v r hr tm htm
    simp only [Array.push_empty, Array.mem_singleton] at hr
    subst hr
    obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm
    exact ⟨_, _, rfl⟩
  by_cases hE : terms.isEmpty <;> by_cases hD : dterms.isEmpty <;>
    simp only [hE, hD, ↓reduceIte, Bool.false_eq_true]
  · have ht : terms = [] := List.isEmpty_iff.mp hE
    have hd : dterms = [] := List.isEmpty_iff.mp hD
    subst ht hd
    simp only [List.map_nil, List.sum_nil, add_zero] at L1 L3
    refine ⟨fun r hr ↦ hr, id, fun _ ↦ ⟨by rw [L1], ?_⟩⟩
    rw [L1, L3]
    grind
  · have ht : terms = [] := List.isEmpty_iff.mp hE
    subst ht
    simp only [List.map_nil, List.sum_nil, add_zero] at L1
    refine ⟨fun r hr ↦ Array.mem_push.mpr (Or.inl hr), fun hR r hr ↦ ?_, fun hold ↦ ⟨by rw [L1], ?_⟩⟩
    · rcases Array.mem_push.mp hr with hr | rfl
      · exact hR r hr
      · intro tm htm; obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩
    · have := boundTerms_holds t pt ev pterms _ (hold _ (Array.mem_push.mpr (Or.inr rfl)))
      rw [← L2]
      grind
  · have hd : dterms = [] := List.isEmpty_iff.mp hD
    subst hd
    simp only [List.map_nil, List.sum_nil, add_zero] at L3
    refine ⟨fun r hr ↦ Array.mem_push.mpr (Or.inl hr), fun hR r hr ↦ ?_, fun hold ↦ ?_⟩
    · rcases Array.mem_push.mp hr with hr | rfl
      · exact hR r hr
      · intro tm htm; obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩
    · have := boundTerms_holds t pt ev terms _ (hold _ (Array.mem_push.mpr (Or.inr rfl)))
      refine ⟨?_, ?_⟩
      · rw [← L1]; grind
      · rw [L3, ← L1]; grind
  · refine ⟨fun r hr ↦ Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl hr))), fun hR r hr ↦ ?_,
      fun hold ↦ ?_⟩
    · rcases Array.mem_push.mp hr with hr | rfl
      · rcases Array.mem_push.mp hr with hr | rfl
        · exact hR r hr
        · intro tm htm; obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩
      · intro tm htm; obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩
    · have e1 := boundTerms_holds t pt ev terms _
        (hold _ (Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inr rfl)))))
      have e2 := boundTerms_holds t pt ev pterms _ (hold _ (Array.mem_push.mpr (Or.inr rfl)))
      refine ⟨?_, ?_⟩
      · rw [← L1]; grind
      · rw [← L2]; grind

/-- `table_part`'s flushes. -/
def flushFoldE (L : List (List Form × List Form)) (acc : E × E × Array (Relation E)) (vs : List E) :
    E × E × Array (Relation E) :=
  foldReads (flushStepE t pt weights beta sent) (flushReadsE (sentPatternE t)) L acc vs

theorem flushStepE_mono (acc : E × E × Array (Relation E)) (pp : List Form × List Form) (vs : List E) :
    ∀ r ∈ acc.2.2, r ∈ (flushStepE t pt weights beta sent acc pp vs).2.2 := by
  obtain ⟨pull, push, rels⟩ := acc
  intro r hr
  unfold flushStepE
  dsimp only at hr ⊢
  split_ifs <;> simp [hr]

theorem flushFoldE_mono : ∀ (L : List (List Form × List Form)) (acc : E × E × Array (Relation E)) (vs : List E),
    ∀ r ∈ acc.2.2, r ∈ (flushFoldE t pt weights beta sent L acc vs).2.2
  | [], _, _, _, h => h
  | fl :: L, acc, _, r, h => flushFoldE_mono L _ _ r (flushStepE_mono t pt weights beta sent acc fl _ r h)

theorem flushStepE_rels (acc : E × E × Array (Relation E)) (pp : List Form × List Form) (vs : List E)
    (h : TableRels t pt acc.2.2) : TableRels t pt (flushStepE t pt weights beta sent acc pp vs).2.2 := by
  obtain ⟨pull, push, rels⟩ := acc
  intro r hr tm htm
  unfold flushStepE at hr
  dsimp only at hr h
  split_ifs at hr <;> simp only [Array.mem_push] at hr <;>
    first
    | exact h r hr tm htm
    | (rcases hr with (hr | rfl) | rfl <;> first | exact h r hr tm htm |
        (obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩))
    | (rcases hr with hr | rfl <;> first | exact h r hr tm htm |
        (obtain ⟨ck, -, rfl⟩ := List.mem_map.mp htm; exact ⟨_, _, rfl⟩))

theorem flushFoldE_rels : ∀ (L : List (List Form × List Form)) (acc : E × E × Array (Relation E)) (vs : List E),
    TableRels t pt acc.2.2 → TableRels t pt (flushFoldE t pt weights beta sent L acc vs).2.2
  | [], _, _, h => h
  | fl :: L, acc, _, h => flushFoldE_rels L _ _ (flushStepE_rels t pt weights beta sent acc fl _ h)

/-- A flush's facts: its tuples of one length, every product of two columns with a sent one. -/
def FlushOK (cols : List ℕ) (fl : List Form × List Form) : Prop :=
  fl.1.length = fl.2.length ∧ LinForms cols fl.1 = true ∧ LinForms cols fl.2 = true ∧
    LinForms cols (flushDifference fl.2 fl.1) = true

theorem flushFoldE_spec (cols : List ℕ) (hS : SentOK sent (xOf t pt ev))
    (hsent : ∀ c ∈ cols, (sent[c]?.join).isSome) :
    ∀ (L : List (List Form × List Form)) (acc : E × E × Array (Relation E)) (vs : List E),
      (∀ fl ∈ L, FlushOK cols fl) →
      (∀ r ∈ acc.2.2, r ∈ (flushFoldE t pt weights beta sent L acc vs).2.2) ∧
      (TableRels t pt acc.2.2 → TableRels t pt (flushFoldE t pt weights beta sent L acc vs).2.2) ∧
      ((∀ r ∈ (flushFoldE t pt weights beta sent L acc vs).2.2, RelHolds ev r) →
        (flushFoldE t pt weights beta sent L acc vs).1 =
          acc.1 * (L.map fun fl ↦ beta + tupleVal fl.1 weights (xOf t pt ev)).prod ∧
        (flushFoldE t pt weights beta sent L acc vs).2.1 =
          acc.2.1 * (L.map fun fl ↦ beta + tupleVal fl.2 weights (xOf t pt ev)).prod)
  | [], acc, _, _ => ⟨fun _ h ↦ h, id, fun _ ↦ by simp [flushFoldE, foldReads]⟩
  | fl :: L, acc, vs, hL => by
    obtain ⟨hl, h1, h2, h3⟩ := hL fl List.mem_cons_self
    have hstep := flushStepE_spec t pt weights beta sent ev cols hS hsent acc fl
      (vs.take (flushReadsE (sentPatternE t) fl)) hl h1 h2 h3
    have ih := flushFoldE_spec cols hS hsent L
      (flushStepE t pt weights beta sent acc fl (vs.take (flushReadsE (sentPatternE t) fl)))
      (vs.drop (flushReadsE (sentPatternE t) fl)) fun fl' h ↦ hL fl' (List.mem_cons_of_mem _ h)
    have e : flushFoldE t pt weights beta sent (fl :: L) acc vs = flushFoldE t pt weights beta sent L
        (flushStepE t pt weights beta sent acc fl (vs.take (flushReadsE (sentPatternE t) fl)))
        (vs.drop (flushReadsE (sentPatternE t) fl)) := rfl
    rw [e]
    refine ⟨fun r hr ↦ ih.1 r (hstep.1 r hr), fun h ↦ ih.2.1 (hstep.2.1 h), fun hold ↦ ?_⟩
    obtain ⟨i1, i2⟩ := ih.2.2 hold
    obtain ⟨s1, s2⟩ := hstep.2.2 fun r hr ↦ hold r (ih.1 r hr)
    rw [i1, i2, s1, s2, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end Flush

/-! ## A table's part -/

/-- **A table's facts**: its sent columns inside it, its flushes paired, each `FlushOK`. -/
def LinTable (t : Table) : Bool :=
  (sentColumns t).all (· < t.width) && t.flushes.pull.length == t.flushes.push.length &&
    (t.flushes.pull.zip t.flushes.push).all fun fl ↦ fl.1.length == fl.2.length &&
      LinForms (sentColumns t) fl.1 && LinForms (sentColumns t) fl.2 &&
      LinForms (sentColumns t) (flushDifference fl.2 fl.1)

set_option maxRecDepth 100000 in
/-- **The Keccak VM's tables have their facts.** -/
theorem linTable_tables : tables.all LinTable = true := by decide +kernel

theorem tablePartE_eq (t : Table) (r : ℕ) (weights : List E) (beta : E) (w vals : List E) :
    (tablePartE t r weights beta w vals).1 =
      (⟨(flushFoldE t (w.take r) weights beta (tableSentE t (w.take r) (vals.take (sentColumns t).length)).1
          (t.flushes.pull.zip t.flushes.push)
          (1, 1, (tableSentE t (w.take r) (vals.take (sentColumns t).length)).2)
          (vals.drop (sentColumns t).length)).1,
        (flushFoldE t (w.take r) weights beta (tableSentE t (w.take r) (vals.take (sentColumns t).length)).1
          (t.flushes.pull.zip t.flushes.push)
          (1, 1, (tableSentE t (w.take r) (vals.take (sentColumns t).length)).2)
          (vals.drop (sentColumns t).length)).2.1,
        (tableSentE t (w.take r) (vals.take (sentColumns t).length)).1⟩,
       (flushFoldE t (w.take r) weights beta (tableSentE t (w.take r) (vals.take (sentColumns t).length)).1
          (t.flushes.pull.zip t.flushes.push)
          (1, 1, (tableSentE t (w.take r) (vals.take (sentColumns t).length)).2)
          (vals.drop (sentColumns t).length)).2.2.toList) := rfl

theorem getD_getD_of_join {a : Array (Option E)} {c : ℕ} {v : E} (h : a[c]?.join = some v) :
    (a.getD c none).getD default = v := by
  rw [Array.getD_eq_getD_getElem?]
  rcases hc : a[c]? with _ | x
  · rw [hc] at h; cases h
  · rw [hc] at h
    simp only [Option.join_some] at h
    subst h
    rfl

/-- **A table's part at `t`**, where its relations hold and its values suffice: its pull and push products are the
flushes' fingerprints at the columns' claims, its sent values the claims. -/
theorem tablePartE_spec (t : Table) (hlin : LinTable t = true) (r : ℕ) (weights : List E) (beta : E)
    (w vals : List E) (ev : Column → List E → E) (hlen : (sentColumns t).length ≤ vals.length)
    (hold : ∀ rel ∈ (tablePartE t r weights beta w vals).1.2, RelHolds ev rel) :
    (tablePartE t r weights beta w vals).1.1.pull =
        ((t.flushes.pull.zip t.flushes.push).map fun fl ↦ beta + tupleVal fl.1 weights (xOf t (w.take r) ev)).prod ∧
      (tablePartE t r weights beta w vals).1.1.push =
        ((t.flushes.pull.zip t.flushes.push).map fun fl ↦ beta + tupleVal fl.2 weights (xOf t (w.take r) ev)).prod ∧
      ∀ c ∈ sentColumns t, ((tablePartE t r weights beta w vals).1.1.sent.getD c none).getD default =
        xOf t (w.take r) ev c := by
  simp only [LinTable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hlin
  obtain ⟨⟨hw, -⟩, hfl⟩ := hlin
  rw [tablePartE_eq] at hold ⊢
  simp only [Array.mem_toList_iff] at hold
  generalize hS : tableSentE t (w.take r) (vals.take (sentColumns t).length) = S at hold ⊢
  have hspec := tableSentE_spec t (w.take r) ((sentColumns t).zip (vals.take (sentColumns t).length))
    (Array.replicate t.width none, #[]) (fun i v h ↦ by
      simp only [Array.getElem?_replicate] at h; split_ifs at h <;> simp at h) (fun r h ↦ by simp at h)
  have hSdef : tableSentE t (w.take r) (vals.take (sentColumns t).length) =
      ((sentColumns t).zip (vals.take (sentColumns t).length)).foldl
        (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
          (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) (w.take r) 1], cv.2⟩))
        (Array.replicate t.width none, #[]) := rfl
  rw [← hSdef, hS] at hspec
  obtain ⟨hs1, -, hsz, hs4⟩ := hspec
  have hmono := flushFoldE_mono t (w.take r) weights beta S.1 (t.flushes.pull.zip t.flushes.push) (1, 1, S.2)
    (vals.drop (sentColumns t).length)
  have hSok : SentOK S.1 (xOf t (w.take r) ev) := fun i v h ↦ by
    have := hold _ (hmono _ (hs1 i v h))
    simp only [RelHolds, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul] at this
    exact this.symm
  have hsent : ∀ c ∈ sentColumns t, (S.1[c]?.join).isSome := fun c hc ↦ hs4 c (Or.inl ⟨by
      rw [List.map_fst_zip (by simp; omega)]; exact hc, by simpa using hw c hc⟩)
  obtain ⟨-, -, hf⟩ := flushFoldE_spec t (w.take r) weights beta S.1 ev (sentColumns t) hSok hsent
    (t.flushes.pull.zip t.flushes.push) (1, 1, S.2) (vals.drop (sentColumns t).length) fun fl h ↦ by
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hfl fl h
      exact ⟨a, b, c, d⟩
  obtain ⟨e1, e2⟩ := hf hold
  refine ⟨by rw [e1, one_mul], by rw [e2, one_mul], fun c hc ↦ ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsent c hc)
  rw [getD_getD_of_join hv]
  exact hSok c v hv

/-- **A table's part's relations** are of the table's columns at `w_{<h}`. -/
theorem tablePartE_terms (t : Table) (r : ℕ) (weights : List E) (beta : E) (w vals : List E) :
    ∀ rel ∈ (tablePartE t r weights beta w vals).1.2, ∀ tm ∈ rel.terms,
      ∃ c k, tm = term (.table t.opcode c) (w.take r) k := by
  rw [tablePartE_eq]
  simp only [Array.mem_toList_iff]
  generalize hS : tableSentE t (w.take r) (vals.take (sentColumns t).length) = S
  have hspec := tableSentE_spec t (w.take r) ((sentColumns t).zip (vals.take (sentColumns t).length))
    (Array.replicate t.width none, #[]) (fun i v h ↦ by
      simp only [Array.getElem?_replicate] at h; split_ifs at h <;> simp at h) (fun r h ↦ by simp at h)
  have hSdef : tableSentE t (w.take r) (vals.take (sentColumns t).length) =
      ((sentColumns t).zip (vals.take (sentColumns t).length)).foldl
        (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
          (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) (w.take r) 1], cv.2⟩))
        (Array.replicate t.width none, #[]) := rfl
  rw [← hSdef, hS] at hspec
  have h0 : TableRels t (w.take r) S.2 := fun rel hrel tm htm ↦ by
    obtain ⟨i, v, rfl⟩ := hspec.2.1 rel hrel
    simp only [List.mem_singleton] at htm
    exact ⟨i, 1, htm⟩
  exact flushFoldE_rels t (w.take r) weights beta S.1 _ _ _ h0

/-- **A sent column's relation** is among a table's part's, where the values suffice. -/
theorem tablePartE_sentRel (t : Table) (hlin : LinTable t = true) (r : ℕ) (weights : List E) (beta : E)
    (w vals : List E) (hlen : (sentColumns t).length ≤ vals.length) (c : ℕ) (hc : c ∈ sentColumns t) :
    ∃ v, (⟨[term (.table t.opcode c) (w.take r) 1], v⟩ : Relation E) ∈ (tablePartE t r weights beta w vals).1.2 := by
  simp only [LinTable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hlin
  obtain ⟨⟨hw, -⟩, -⟩ := hlin
  rw [tablePartE_eq]
  simp only [Array.mem_toList_iff]
  generalize hS : tableSentE t (w.take r) (vals.take (sentColumns t).length) = S
  have hspec := tableSentE_spec t (w.take r) ((sentColumns t).zip (vals.take (sentColumns t).length))
    (Array.replicate t.width none, #[]) (fun i v h ↦ by
      simp only [Array.getElem?_replicate] at h; split_ifs at h <;> simp at h) (fun r h ↦ by simp at h)
  have hSdef : tableSentE t (w.take r) (vals.take (sentColumns t).length) =
      ((sentColumns t).zip (vals.take (sentColumns t).length)).foldl
        (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
          (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) (w.take r) 1], cv.2⟩))
        (Array.replicate t.width none, #[]) := rfl
  rw [← hSdef, hS] at hspec
  obtain ⟨hs1, -, -, hs4⟩ := hspec
  have hsome := hs4 c (Or.inl ⟨by rw [List.map_fst_zip (by simp; omega)]; exact hc, by simpa using hw c hc⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨v, flushFoldE_mono t (w.take r) weights beta S.1 _ _ _ _ (hs1 c v hv)⟩

/-- The tables are the opcodes' (each its index), each with sent columns. -/
theorem tables_opcode : ∀ o < 6, (tables.getD o default).opcode = o := by decide +kernel

theorem tables_length : tables.length = 6 := rfl

set_option maxRecDepth 100000 in
theorem sentColumns_ne : ∀ o < 6, sentColumns (tables.getD o default) ≠ [] := by decide +kernel

set_option maxRecDepth 100000 in
/-- `JUMP`'s flag `b` and condition `v_cond` are sent. -/
theorem jump_sent : tables.all (fun tab ↦ tab.opcode != opJump ||
    ((sentColumns tab).contains (colIndex tab.columns "b") &&
      (sentColumns tab).contains (colIndex tab.columns "v_cond"))) = true := by decide +kernel

end Pi1.Ids

end

/-- info: 'Pi1.Ids.tablePartE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.tablePartE_spec

/-- info: 'Pi1.Ids.linTable_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.linTable_tables
