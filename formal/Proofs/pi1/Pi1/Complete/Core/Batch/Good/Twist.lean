-- New here: the constraint relation's terms are untwisted, and their slots are `SHA3`'s lanes'.
module

public import Pi1.Ids.Eval.Kinds

/-!
# The constraint relation: its twists and slots

Every term of the constraint relation is untwisted, and a `q_flock` slot term's slot is below `2^11` (`TwSl`,
**`constraintRelationE_twsl`**, step by step: `slotStep_twsl`, `tableStep_twsl`, `lineStep_twsl`, `tablesStep_twsl`):
the slots are the `SHA3` table's lanes' port words (`keccakSlot` of its columns' names: `slotsCheck`, evaluated; the
kernel does not evaluate `String.toNat?`; `sha3Slots_lt`). The other relations are walked in `Good/Honest.lean`
(`relationsWith_good`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Batch.Good

open LeanVM.Parameters Pi1.Rounds Spec Spec.Pi1 Spec.KeccakVm Pi1.Ids Pi1.Sound.Code LeanPcs.Field

/-- **A term untwisted, its slot below `2^11`.** -/
def TwSl (tm : Term E) : Prop := tm.twist = 0 ∧ ∀ j, tm.column = .qflockSlot j → j < 2 ^ 11

/-- **The `SHA3` lanes' slots are below `2^11`**: an evaluated check (`#eval slotsCheck`; the kernel does not evaluate
`String.toNat?`, whose loop runs on the string iterators). -/
def slotsCheck : Bool := sha3Columns.all fun name ↦ (keccakSlot name).all (· < 2 ^ 11)

theorem sha3Slots_lt (hc : slotsCheck = true) : ∀ name ∈ sha3Columns, ∀ j, keccakSlot name = some j → j < 2 ^ 11 := by
  intro name hn j hj
  have := List.all_eq_true.mp hc name hn
  rw [hj] at this
  simpa using this

/-- The `SHA3` table's columns are `sha3Columns`. -/
theorem columns_sha3 (tab : Table) (h : tab ∈ tables) (ho : tab.opcode = opSha3) : tab.columns = sha3Columns := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd ho (by decide)

theorem slotStep_twsl (hc : slotsCheck = true) (table : Table) (r : ℕ) (w y : List E) (lift gamma : E) :
    ∀ (L : List (String × ℕ)) (acc : ConstraintAcc), (∀ nc ∈ L, nc.1 ∈ sha3Columns) → (∀ tm ∈ acc.2.1, TwSl tm) →
      ∀ tm ∈ (L.foldl (constraintSlotStepE table r w y lift gamma) acc).2.1, TwSl tm
  | [], _, _, h => h
  | (name, col) :: L, ⟨known, terms, power⟩, hL, h => by
    rw [List.foldl_cons]
    refine slotStep_twsl hc table r w y lift gamma L _ (fun nc hnc ↦ hL nc (List.mem_cons_of_mem _ hnc)) fun tm htm ↦ ?_
    unfold constraintSlotStepE at htm
    dsimp only at htm
    rcases hs : keccakSlot name with _ | slot <;> simp only [hs] at htm
    · exact h tm htm
    · simp only [Array.mem_push] at htm
      rcases htm with (htm | rfl) | rfl
      · exact h tm htm
      · exact ⟨rfl, fun _ h ↦ by cases h⟩
      · refine ⟨rfl, fun j hj ↦ ?_⟩
        cases hj
        exact sha3Slots_lt hc name (hL _ (List.mem_cons_self ..)) slot hs

theorem tableStep_twsl (hc : slotsCheck = true) (S : Shape) (gamma t : E) (w : List E) (acc : ConstraintAcc)
    (tp : Table × TablePart E)
    (htab : tp.1 ∈ tables) (hacc : ∀ tm ∈ acc.2.1, TwSl tm) :
    ∀ tm ∈ (constraintTableStepE S gamma t w acc tp).2.1, TwSl tm := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨tab, part⟩ := tp
  intro tm htm
  unfold constraintTableStepE at htm
  dsimp only at htm
  have hplain : ∀ c p k, (∀ j, c ≠ Column.qflockSlot j) → TwSl (term c p k) :=
    fun _ _ _ hc ↦ ⟨rfl, fun j hj ↦ absurd hj (hc j)⟩
  split_ifs at htm with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (by decide)
  · refine slotStep_twsl hc tab _ w _ _ gamma _ _ (fun nc hnc ↦ ?_) (fun tm htm ↦ ?_) tm htm
    · rw [← columns_sha3 tab htab h1]
      exact List.fst_mem_of_mem_zipIdx hnc
    · rcases Array.mem_push.mp htm with htm | rfl
      · exact hacc tm htm
      · exact hplain _ _ _ fun _ h ↦ by cases h
  · simp only [Array.mem_push] at htm
    rcases htm with (htm | rfl) | rfl
    · exact hacc tm htm
    · exact hplain _ _ _ fun _ h ↦ by cases h
    · exact hplain _ _ _ fun _ h ↦ by cases h
  · rcases Array.mem_push.mp htm with htm | rfl
    · exact hacc tm htm
    · exact hplain _ _ _ fun _ h ↦ by cases h

theorem lineStep_twsl (lm : ℕ) (w : List E) (lift gamma t : E) :
    ∀ (L : List ((E × E) × ℕ)) (acc : ConstraintAcc), (∀ tm ∈ acc.2.1, TwSl tm) →
      ∀ tm ∈ (L.foldl (constraintLineStepE lm w lift gamma t) acc).2.1, TwSl tm
  | [], _, h => h
  | ((low, high), k) :: L, ⟨known, terms, power⟩, h => by
    rw [List.foldl_cons]
    refine lineStep_twsl lm w lift gamma t L _ fun tm htm ↦ ?_
    simp only [constraintLineStepE, Array.mem_push] at htm
    rcases htm with htm | rfl
    · exact h tm htm
    · exact ⟨rfl, fun _ h ↦ by cases h⟩

theorem tablesStep_twsl (hc : slotsCheck = true) (S : Shape) (gamma t : E) (w : List E) :
    ∀ (L : List (Table × TablePart E)) (acc : ConstraintAcc), (∀ tp ∈ L, tp.1 ∈ tables) →
      (∀ tm ∈ acc.2.1, TwSl tm) → ∀ tm ∈ (L.foldl (constraintTableStepE S gamma t w) acc).2.1, TwSl tm
  | [], _, _, h => h
  | tp :: L, acc, hL, h => by
    rw [List.foldl_cons]
    exact tablesStep_twsl hc S gamma t w L _ (fun tp' h' ↦ hL tp' (List.mem_cons_of_mem _ h'))
      (tableStep_twsl hc S gamma t w acc tp (hL tp (List.mem_cons_self ..)) h)

/-- **The constraint relation's terms** are untwisted, their slots below `2^11`. -/
theorem constraintRelationE_twsl (hc : slotsCheck = true) (S : Shape) (parts : List (TablePart E))
    (pw : List E) (gamma t : E)
    (w : List E) (cv : E) : ∀ tm ∈ (constraintRelationE S parts pw gamma t w cv).terms, TwSl tm := by
  intro tm htm
  unfold constraintRelationE at htm
  dsimp only at htm
  rw [Array.mem_toList_iff] at htm
  exact lineStep_twsl _ _ _ _ _ _ _ (tablesStep_twsl hc S gamma t w _ _
    (fun tp htp ↦ (List.of_mem_zip htp).1) (by simp)) tm htm

end Pi1.Complete.Core.Batch.Good

end
