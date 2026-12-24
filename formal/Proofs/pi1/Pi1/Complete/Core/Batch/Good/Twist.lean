-- New here: the relations at `t` are untwisted but Flock's, and their slots are `SHA3`'s lanes' (WP-π1c, core
-- fork D4).
module

public import Pi1.Ids.EvalKinds

/-!
# The relations at `t`: their twists and slots

Every relation of `Pi1.Ids.relsAt` but Flock's ring-switch relation (`ringRel`) has its terms untwisted, and a
`q_flock` slot term's slot below `2^11` (**`relsAt_twist_slots`**): the slots are the `SHA3` table's lanes' port words
(`keccakSlot` of its columns' names: `slotsCheck`, evaluated; the kernel does not evaluate `String.toNat?`). Walked as `Pi1.Ids.relsAt_kinds` is
(`mem_relsAt_cases`).
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Ids Pi1.Sound.Code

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

theorem tableStep_twsl (hc : slotsCheck = true) (S : Shape) (gamma t : E) (w : List E) (acc : ConstraintAcc) (tp : Table × TablePart E)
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
theorem constraintRelationE_twsl (hc : slotsCheck = true) (S : Shape) (parts : List (TablePart E)) (pw : List E) (gamma t : E)
    (w : List E) (cv : E) : ∀ tm ∈ (constraintRelationE S parts pw gamma t w cv).terms, TwSl tm := by
  intro tm htm
  unfold constraintRelationE at htm
  dsimp only at htm
  rw [Array.mem_toList_iff] at htm
  exact lineStep_twsl _ _ _ _ _ _ _ (tablesStep_twsl hc S gamma t w _ _
    (fun tp htp ↦ (List.of_mem_zip htp).1) (by simp)) tm htm

/-- **The relations at `t`**: Flock's ring-switch relation, or untwisted terms with slots below `2^11`. -/
theorem relsAt_twist_slots (hc : slotsCheck = true) (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    ∀ r ∈ relsAt D s ch fd t vals, r = ringRel D fd ∨ ∀ tm ∈ r.terms, TwSl tm := by
  intro r hr
  have hplain : ∀ tm : Term E, tm.twist = 0 → (∀ j, tm.column ≠ .qflockSlot j) → TwSl tm :=
    fun tm h1 h2 ↦ ⟨h1, fun j hj ↦ absurd hj (h2 j)⟩
  rcases mem_relsAt_cases D s ch fd t vals r hr with rfl | hm | rfl | rfl | rfl | rfl | ⟨bi, -, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    rw [mOf_relations] at hm
    simp only [Array.mem_push] at hm
    rcases hm with (((((hm | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · rcases mfold_back _ _ _ _ _ _ _ r hm with hm | ⟨tab, -, v, hv⟩
      · simp at hm
      · intro tm htm
        obtain ⟨c, k, rfl⟩ := tablePartE_terms _ _ _ _ _ _ r hv tm htm
        exact hplain _ rfl fun _ h ↦ by cases h
    · intro tm htm; simp only [List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
    · intro tm htm; simp only [List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
    · intro tm htm
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp htm
      exact hplain _ rfl fun _ h ↦ by cases h
    · intro tm htm; simp only [List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
    · intro tm htm; simp only [List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
    · exact constraintRelationE_twsl hc _ _ _ _ _ _ _
  · refine Or.inr fun tm htm ↦ ?_
    simp only [heapValRel, List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
  · refine Or.inr fun tm htm ↦ ?_
    simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl <;> exact hplain _ rfl fun _ h ↦ by cases h
  · refine Or.inr fun tm htm ↦ ?_
    simp only [rootRel, List.mem_singleton] at htm; subst htm; exact hplain _ rfl fun _ h ↦ by cases h
  · refine Or.inr fun tm htm ↦ ?_
    simp only [cqRel, quotientTermsE_eq] at htm
    obtain ⟨i, -, h1, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
    exact hplain _ h3 fun _ h ↦ by rw [h1] at h; cases h
  · refine Or.inr fun tm htm ↦ ?_
    rw [blockRelE_eq] at htm
    rcases List.mem_cons.mp htm with rfl | htm
    · exact hplain _ rfl fun _ h ↦ by cases h
    · obtain ⟨i, -, h1, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
      exact hplain _ h3 fun _ h ↦ by rw [h1] at h; cases h

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.relsAt_twist_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.relsAt_twist_slots
