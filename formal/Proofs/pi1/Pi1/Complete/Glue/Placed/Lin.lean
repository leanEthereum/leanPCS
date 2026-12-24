-- New here: a table's part's relations are of the table's own columns (completeness, the batch's reading).
module

public import Pi1.Ids.EvalTables
-- The tables' column names are strings, whose tests the kernel evaluates with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# A table's part's relations are of the table's columns

`tablePartE`'s relations are of columns of the table (**`tablePartE_cols`**: `c < t.width`): its sent columns'
(`LinTable`'s first check) and the columns `linearise` leaves, which occur in the flushes' forms
(`lineariseE_cols`), every form's column below the table's width at the Keccak VM's tables (`formsBelow_tables`, by
the kernel).
-/

@[expose] public section

namespace Pi1.Complete.Glue.Placed

open LeanVM.Parameters Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Ids

/-- A column index occurs in a tuple's forms. -/
def InForms (tuple : List Form) (i : ℕ) : Prop := ∃ f ∈ tuple, ∃ mc ∈ f.terms, i ∈ mc.1

/-- Every column of a tuple's forms is below `w`. -/
def formsBelow (w : ℕ) (tuple : List Form) : Bool := tuple.all fun f ↦ f.terms.all fun mc ↦ mc.1.all (· < w)

theorem lt_of_formsBelow {w : ℕ} {tuple : List Form} (h : formsBelow w tuple = true) {i : ℕ} (hi : InForms tuple i) :
    i < w := by
  obtain ⟨f, hf, mc, hmc, hi⟩ := hi
  simp only [formsBelow, List.all_eq_true, decide_eq_true_eq] at h
  exact h f hf mc hmc i hi

set_option maxRecDepth 100000 in
/-- **The Keccak VM's tables' flushes are of their columns.** -/
theorem formsBelow_tables : tables.all (fun t ↦ t.flushes.pull.all (formsBelow t.width) &&
    t.flushes.push.all (formsBelow t.width)) = true := by decide +kernel

theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (l : List β) (hf : ∀ a, ∀ b ∈ l, P a → P (f a b)) :
    ∀ a, P a → P (l.foldl f a) := by
  induction l with
  | nil => exact fun _ h ↦ h
  | cons b l ih =>
    intro a ha
    rw [List.foldl_cons]
    exact ih (fun a' b' hb' ↦ hf a' b' (List.mem_cons_of_mem _ hb')) _ (hf a b List.mem_cons_self ha)

theorem mem_set!_cases {α : Type} (a : Array α) (j : ℕ) (v x : α) (h : x ∈ a.set! j v) : x ∈ a ∨ x = v := by
  have h' := Array.mem_toList_iff.mpr h
  rw [Array.set!, Array.toList_setIfInBounds] at h'
  rcases List.mem_or_eq_of_mem_set h' with h' | rfl
  · exact Or.inl (Array.mem_toList_iff.mp h')
  · exact Or.inr rfl

theorem addTermE_cols (P : ℕ → Prop) (terms : Array (ℕ × E)) (i : ℕ) (c : E) (h : ∀ x ∈ terms, P x.1)
    (hi : P i) : ∀ x ∈ addTermE terms i c, P x.1 := by
  intro x hx
  unfold addTermE at hx
  split at hx
  · rcases mem_set!_cases _ _ _ _ hx with hx | rfl
    · exact h x hx
    · exact hi
  · rcases Array.mem_push.mp hx with hx | rfl
    · exact h x hx
    · exact hi

theorem lineariseStepE_cols (P : ℕ → Prop) (sent : Array (Option E)) (weight : E) (acc : E × Array (ℕ × E))
    (mc : List ℕ × E) (hmc : ∀ i ∈ mc.1, P i) (h : ∀ x ∈ acc.2, P x.1) :
    ∀ x ∈ (lineariseStepE sent weight acc mc).2, P x.1 := by
  obtain ⟨known, terms⟩ := acc
  obtain ⟨mon, coef⟩ := mc
  unfold lineariseStepE
  dsimp only at h hmc ⊢
  split_ifs
  · exact h
  · split
    · exact h
    · split
      · exact h
      · exact addTermE_cols P terms _ _ h (hmc _ (by simp))
    · split
      · exact h
      · exact addTermE_cols P terms _ _ h (hmc _ (by simp))
      · exact addTermE_cols P terms _ _ h (hmc _ (by simp))
      · exact h
    · exact h

/-- **The columns `linearise` leaves occur in the tuple's forms.** -/
theorem lineariseE_cols (tuple : List Form) (weights : List E) (sent : Array (Option E)) :
    ∀ ck ∈ (lineariseE tuple weights sent).2, InForms tuple ck.1 := by
  unfold lineariseE
  dsimp only
  intro ck hck
  rw [Array.mem_toList_iff] at hck
  refine foldl_inv (fun acc : E × Array (ℕ × E) ↦ ∀ x ∈ acc.2, InForms tuple x.1) _ (tuple.zip weights)
    (fun acc fw hfw hacc ↦ ?_) _ (by simp) ck hck
  have hf : fw.1 ∈ tuple := (List.of_mem_zip hfw).1
  exact foldl_inv (fun acc : E × Array (ℕ × E) ↦ ∀ x ∈ acc.2, InForms tuple x.1) _ fw.1.terms
    (fun acc mc hmc h ↦ lineariseStepE_cols _ sent fw.2 acc mc (fun i hi ↦ ⟨fw.1, hf, mc, hmc, hi⟩) h) acc hacc

/-! ## A table's part -/

/-- **The relations are of the table's columns** at the point. -/
def TabRels (t : Table) (pt : List E) (rels : Array (Relation E)) : Prop :=
  ∀ r ∈ rels, ∀ tm ∈ r.terms, ∃ c k, tm = term (.table t.opcode c) pt k ∧ c < t.width

theorem flushStepE_tab (t : Table) (pt weights : List E) (beta : E) (sent : Array (Option E))
    (acc : E × E × Array (Relation E)) (pp : List Form × List Form) (vs : List E)
    (h1 : formsBelow t.width pp.1 = true) (h2 : formsBelow t.width pp.2 = true)
    (h : TabRels t pt acc.2.2) : TabRels t pt (flushStepE t pt weights beta sent acc pp vs).2.2 := by
  obtain ⟨pull, push, rels⟩ := acc
  obtain ⟨pulled, pushed⟩ := pp
  have hA : ∀ ck ∈ (lineariseE pulled weights sent).2, ck.1 < t.width := fun ck hck ↦
    lt_of_formsBelow h1 (lineariseE_cols _ _ _ ck hck)
  have hB : ∀ ck ∈ (lineariseE pushed weights sent).2, ck.1 < t.width := fun ck hck ↦
    lt_of_formsBelow h2 (lineariseE_cols _ _ _ ck hck)
  intro r hr tm htm
  unfold flushStepE at hr
  dsimp only at hr h
  split_ifs at hr <;> simp only [Array.mem_push] at hr <;>
    first
    | exact h r hr tm htm
    | (rcases hr with (hr | rfl) | rfl <;> first | exact h r hr tm htm |
        (obtain ⟨ck, hck, rfl⟩ := List.mem_map.mp htm
         exact ⟨_, _, rfl, by first | exact hA ck hck | exact hB ck hck⟩))
    | (rcases hr with hr | rfl <;> first | exact h r hr tm htm |
        (obtain ⟨ck, hck, rfl⟩ := List.mem_map.mp htm
         exact ⟨_, _, rfl, by first | exact hA ck hck | exact hB ck hck⟩))

theorem flushFoldE_tab (t : Table) (pt weights : List E) (beta : E) (sent : Array (Option E)) :
    ∀ (L : List (List Form × List Form)) (acc : E × E × Array (Relation E)) (vs : List E),
      (∀ pp ∈ L, formsBelow t.width pp.1 = true ∧ formsBelow t.width pp.2 = true) →
      TabRels t pt acc.2.2 → TabRels t pt (flushFoldE t pt weights beta sent L acc vs).2.2
  | [], _, _, _, h => h
  | fl :: L, acc, _, hL, h => flushFoldE_tab t pt weights beta sent L _ _
      (fun pp hpp ↦ hL pp (List.mem_cons_of_mem _ hpp))
      (flushStepE_tab t pt weights beta sent acc fl _ (hL fl List.mem_cons_self).1 (hL fl List.mem_cons_self).2 h)

theorem tableSentE_tab (t : Table) (pt : List E) :
    ∀ (L : List (ℕ × E)) (acc : Array (Option E) × Array (Relation E)), (∀ cv ∈ L, cv.1 < t.width) →
      TabRels t pt acc.2 →
      TabRels t pt (L.foldl (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
        (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) pt 1], cv.2⟩)) acc).2
  | [], _, _, h => h
  | (c, v) :: L, acc, hL, h => by
    rw [List.foldl_cons]
    refine tableSentE_tab t pt L _ (fun cv hcv ↦ hL cv (List.mem_cons_of_mem _ hcv)) fun r hr tm htm ↦ ?_
    rcases Array.mem_push.mp hr with hr | rfl
    · exact h r hr tm htm
    · simp only [List.mem_singleton] at htm
      exact ⟨c, 1, htm, hL (c, v) List.mem_cons_self⟩

/-- **A table's part's relations are of the table's columns** (`c < t.width`), at the Keccak VM's tables. -/
theorem tablePartE_cols (t : Table) (ht : t ∈ tables) (r : ℕ) (weights : List E) (beta : E) (w vals : List E) :
    ∀ rel ∈ (tablePartE t r weights beta w vals).1.2, ∀ tm ∈ rel.terms,
      ∃ c k, tm = term (.table t.opcode c) (w.take r) k ∧ c < t.width := by
  have hlin : LinTable t = true := List.all_eq_true.mp linTable_tables t ht
  simp only [LinTable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlin
  obtain ⟨⟨hw, -⟩, -⟩ := hlin
  have hfb := List.all_eq_true.mp formsBelow_tables t ht
  simp only [Bool.and_eq_true, List.all_eq_true] at hfb
  obtain ⟨hpull, hpush⟩ := hfb
  rw [tablePartE_eq]
  simp only [Array.mem_toList_iff]
  have h0 : TabRels t (w.take r) (tableSentE t (w.take r) (vals.take (sentColumns t).length)).2 :=
    tableSentE_tab t (w.take r) _ (Array.replicate t.width none, #[])
      (fun cv hcv ↦ hw cv.1 (List.of_mem_zip hcv).1) (fun r hr ↦ by simp at hr)
  exact flushFoldE_tab t (w.take r) weights beta _ _ _ _
    (fun pp hpp ↦ ⟨hpull pp.1 (List.of_mem_zip hpp).1, hpush pp.2 (List.of_mem_zip hpp).2⟩) h0

end Pi1.Complete.Glue.Placed

end

/-- info: 'Pi1.Complete.Glue.Placed.tablePartE_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.Placed.tablePartE_cols
