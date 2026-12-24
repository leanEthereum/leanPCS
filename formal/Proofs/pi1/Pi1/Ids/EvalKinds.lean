-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Ev.lean (`c1_pointsK`) and
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsW/WeightMle.lean (`relsAtK_kinds`), on the code link's relations.
module

public import Pi1.Ids.EvalConstraint

@[expose] public section

/-!
# The relations at `t`, every one: their terms' points

Every relation at `t` (`relsAt`) is a table part's, one of the memory's and the bytecode's, the constraint
quotient's (`constraintRelationE`), one of `C2`'s, or Flock's ring-switch relation (`mem_relsAt_cases`). So
(**`relsAt_kinds`**): a relation on `C1` reads its terms at a prefix of the digits `w`, at `y(t)` (the `SHA3`
coordinate functionals at `t`) or at Flock's point; every `q_flock` slot term is at `y(t)`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-- `y(t)`: the `SHA3` coordinate functionals at `t`. -/
def yOf (S : Shape) (t : E) : List E := coordinatesAtE t (coordinateFunctionals (S.heights.getD opSha3 0))

/-! ## Backward membership -/

theorem heapFold_back (h : ℕ) (active w : List E) (m : MainRels) :
    ∀ (l : List (Block × ℕ)) (acc : Array (Relation E) × Array (ℕ × List ℕ)),
      ∀ r ∈ (l.foldl (heapBlockStepE h active w m) acc).1, r ∈ acc.1 ∨ ∃ bi ∈ l, r = blockRelE h active w m bi
  | [], _, _, hr => Or.inl hr
  | bi :: l, acc, r, hr => by
    rw [List.foldl_cons] at hr
    rcases heapFold_back h active w m l _ r hr with hr | ⟨bi', hbi', rfl⟩
    · rw [heapBlockStepE_fst] at hr
      rcases Array.mem_push.mp hr with hr | rfl
      · exact Or.inl hr
      · exact Or.inr ⟨bi, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨bi', List.mem_cons_of_mem _ hbi', rfl⟩

theorem heapRelationsE_back (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) (r : Relation E) (hr : r ∈ (heapRelationsE S active weights beta w m rels).1) :
    r ∈ rels ∨ r = heapValRel S w m ∨ r = treeRel S w m ∨ r = rootRel S weights beta ∨ r = cqRel S w m ∨
      ∃ bi ∈ S.heap.blocks.zipIdx, r = blockRelE S.heap.h active w m bi := by
  unfold heapRelationsE at hr
  dsimp only at hr
  rcases Array.mem_push.mp hr with hr | rfl
  · rcases heapFold_back S.heap.h active w m _ _ r hr with hr | h
    · simp only [Array.mem_push] at hr
      rcases hr with ((hr | rfl) | rfl) | rfl
      · exact Or.inl hr
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem mfold_back (heights : List ℕ) (weights : List E) (beta : E) (w : List E) :
    ∀ (l : List Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E),
      ∀ r ∈ (mfold heights weights beta w l acc vs).2, r ∈ acc.2 ∨
        ∃ tab ∈ l, ∃ v, r ∈ (tablePartE tab (heights.getD tab.opcode 0) weights beta w v).1.2
  | [], _, _, _, hr => Or.inl hr
  | a :: l, acc, vs, r, hr => by
    have e : mfold heights weights beta w (a :: l) acc vs = mfold heights weights beta w l
        (acc.1.push (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.1,
          acc.2 ++ (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.2.toArray)
        (vs.drop (tableReadsE a)) := rfl
    rw [e] at hr
    rcases mfold_back heights weights beta w l _ _ r hr with hr | ⟨tab, htab, v, hv⟩
    · rcases Array.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr ⟨a, List.mem_cons_self, _, by simpa using hr⟩
    · exact Or.inr ⟨tab, List.mem_cons_of_mem _ htab, v, hv⟩

/-! ## The constraint relation's terms -/

/-- **A constraint term**: untwisted, on `C1`, at a prefix of the digits (not a slot) or a slot at `y`. -/
def CTerm (w y : List E) (tm : Term E) : Prop :=
  tm.twist = 0 ∧ tm.column.commitment = .c1 ∧
    ((∃ k, tm.point = w.take k ∧ ∀ j, tm.column ≠ .qflockSlot j) ∨ (∃ j, tm.column = .qflockSlot j ∧ tm.point = y))

theorem slotStep_cterms (table : Table) (r : ℕ) (w y : List E) (lift gamma : E) :
    ∀ (L : List (String × ℕ)) (acc : ConstraintAcc), (∀ tm ∈ acc.2.1, CTerm w y tm) →
      ∀ tm ∈ (L.foldl (constraintSlotStepE table r w y lift gamma) acc).2.1, CTerm w y tm
  | [], _, h => h
  | (name, col) :: L, ⟨known, terms, power⟩, h => by
    rw [List.foldl_cons]
    refine slotStep_cterms table r w y lift gamma L _ fun tm htm ↦ ?_
    unfold constraintSlotStepE at htm
    dsimp only at htm
    rcases hs : keccakSlot name with _ | slot <;> simp only [hs] at htm
    · exact h tm htm
    · simp only [Array.mem_push] at htm
      rcases htm with (htm | rfl) | rfl
      · exact h tm htm
      · exact ⟨rfl, rfl, Or.inl ⟨r, rfl, fun _ h ↦ by cases h⟩⟩
      · exact ⟨rfl, rfl, Or.inr ⟨slot, rfl, rfl⟩⟩

theorem tableStep_cterms (S : Shape) (gamma t : E) (w : List E) (acc : ConstraintAcc) (tp : Table × TablePart E)
    (hacc : ∀ tm ∈ acc.2.1, CTerm w (yOf S t) tm) :
    ∀ tm ∈ (constraintTableStepE S gamma t w acc tp).2.1, CTerm w (yOf S t) tm := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨tab, part⟩ := tp
  intro tm htm
  unfold constraintTableStepE at htm
  dsimp only at htm
  have hinv : ∀ o k c, CTerm w (yOf S t) (term (.inverse o) (w.take k) c) :=
    fun _ _ _ ↦ ⟨rfl, rfl, Or.inl ⟨_, rfl, fun _ h ↦ by cases h⟩⟩
  have htab : ∀ o k c x, CTerm w (yOf S t) (term (.table o x) (w.take k) c) :=
    fun _ _ _ _ ↦ ⟨rfl, rfl, Or.inl ⟨_, rfl, fun _ h ↦ by cases h⟩⟩
  split_ifs at htm with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (by decide)
  · rw [h1] at htm
    refine slotStep_cterms tab _ w (yOf S t) _ gamma _ _ (fun tm htm ↦ ?_) tm htm
    rcases Array.mem_push.mp htm with htm | rfl
    · exact hacc tm htm
    · exact hinv _ _ _
  · simp only [Array.mem_push] at htm
    rcases htm with (htm | rfl) | rfl
    · exact hacc tm htm
    · exact htab _ _ _ _
    · exact hinv _ _ _
  · rcases Array.mem_push.mp htm with htm | rfl
    · exact hacc tm htm
    · exact hinv _ _ _

theorem lineStep_cterms (lm : ℕ) (w y : List E) (lift gamma t : E) :
    ∀ (L : List ((E × E) × ℕ)) (acc : ConstraintAcc), (∀ tm ∈ acc.2.1, CTerm w y tm) →
      ∀ tm ∈ (L.foldl (constraintLineStepE lm w lift gamma t) acc).2.1, CTerm w y tm
  | [], _, h => h
  | ((low, high), k) :: L, ⟨known, terms, power⟩, h => by
    rw [List.foldl_cons]
    refine lineStep_cterms lm w y lift gamma t L _ fun tm htm ↦ ?_
    simp only [constraintLineStepE, Array.mem_push] at htm
    rcases htm with htm | rfl
    · exact h tm htm
    · exact ⟨rfl, rfl, Or.inl ⟨lm, rfl, fun _ h ↦ by cases h⟩⟩

theorem tablesStep_cterms (S : Shape) (gamma t : E) (w : List E) :
    ∀ (L : List (Table × TablePart E)) (acc : ConstraintAcc), (∀ tm ∈ acc.2.1, CTerm w (yOf S t) tm) →
      ∀ tm ∈ (L.foldl (constraintTableStepE S gamma t w) acc).2.1, CTerm w (yOf S t) tm
  | [], _, h => h
  | tp :: L, acc, h => by
    rw [List.foldl_cons]
    exact tablesStep_cterms S gamma t w L _ (tableStep_cterms S gamma t w acc tp h)

/-- **The constraint relation's terms** are untwisted `C1` terms at prefixes of the digits or slots at `y(t)`. -/
theorem constraintRelationE_cterms (S : Shape) (parts : List (TablePart E)) (pw : List E) (gamma t : E)
    (w : List E) (cv : E) : ∀ tm ∈ (constraintRelationE S parts pw gamma t w cv).terms, CTerm w (yOf S t) tm := by
  intro tm htm
  unfold constraintRelationE at htm
  dsimp only at htm
  rw [Array.mem_toList_iff] at htm
  exact lineStep_cterms _ _ _ _ _ _ _ _ (tablesStep_cterms S gamma t w _ _ (by simp)) tm htm


/-! ## Every relation's terms -/

/-- **A relation's kind**: on `C1`, its terms at prefixes of the digits, `y(t)` or Flock's point; its slots at
`y(t)`. -/
def Kind (w y fp : List E) (r : Relation E) : Prop :=
  (r.commitment = .c1 → ∀ tm ∈ r.terms, (∃ k, tm.point = w.take k) ∨ tm.point = y ∨ tm.point = fp) ∧
    ∀ tm ∈ r.terms, ∀ j, tm.column = .qflockSlot j → tm.point = y ∧ r.commitment = .c1

theorem kind_of_other {w y fp : List E} {r : Relation E} {c : Commitment} (hc : c ≠ .c1)
    (h : ∀ tm ∈ r.terms, tm.column.commitment = c) : Kind w y fp r := by
  refine ⟨fun h1 tm htm ↦ absurd ((h tm htm).symm.trans ((commitment_of h tm htm).trans h1)) hc,
    fun tm htm j hj ↦ ?_⟩
  have := h tm htm
  rw [hj] at this
  exact absurd this.symm hc

theorem kind_of_pts {w y fp : List E} {r : Relation E}
    (h : ∀ tm ∈ r.terms, (∃ k, tm.point = w.take k) ∧ ∀ j, tm.column ≠ .qflockSlot j) : Kind w y fp r :=
  ⟨fun _ tm htm ↦ Or.inl (h tm htm).1, fun tm htm j hj ↦ absurd hj ((h tm htm).2 j)⟩

theorem mem_relsAt_cases (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) (r : Relation E)
    (hr : r ∈ relsAt D s ch fd t vals) :
    r = ringRel D fd ∨ r ∈ (mOf D s ch t vals).relations ∨ r = heapValRel D.shape (wOf D.shape t) (mOf D s ch t vals) ∨
      r = treeRel D.shape (wOf D.shape t) (mOf D s ch t vals) ∨
      r = rootRel D.shape (weightsOf (ch.getD 0 0)) (ch.getD 1 0) ∨
      r = cqRel D.shape (wOf D.shape t) (mOf D s ch t vals) ∨
      ∃ bi ∈ D.shape.heap.blocks.zipIdx, r = blockRelE D.shape.heap.h (activeOf D s t) (wOf D.shape t)
        (mOf D s ch t vals) bi := by
  rw [relsAt_eq, Array.toList_push] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact Or.inr (heapRelationsE_back _ _ _ _ _ _ _ r (Array.mem_toList_iff.mp hr))
  · exact Or.inl (List.mem_singleton.mp hr)

/-- **The relations at `t`, every one, by kind.** -/
theorem relsAt_kinds (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    ∀ r ∈ relsAt D s ch fd t vals, Kind (wOf D.shape t) (yOf D.shape t) (flockPointAt D.κ fd) r := by
  intro r hr
  rcases mem_relsAt_cases D s ch fd t vals r hr with rfl | hm | rfl | rfl | rfl | rfl | ⟨bi, -, rfl⟩
  · refine ⟨fun _ tm htm ↦ ?_, fun tm htm j hj ↦ ?_⟩
    · simp only [ringRel, List.mem_singleton] at htm
      subst htm
      exact Or.inr (Or.inr rfl)
    · simp only [ringRel, List.mem_singleton] at htm
      subst htm
      cases hj
  · rw [mOf_relations] at hm
    simp only [Array.mem_push] at hm
    rcases hm with (((((hm | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · rcases mfold_back _ _ _ _ _ _ _ r hm with hm | ⟨tab, -, v, hv⟩
      · simp at hm
      · exact kind_of_pts fun tm htm ↦ by
          obtain ⟨c, k, rfl⟩ := tablePartE_terms _ _ _ _ _ _ r hv tm htm
          exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact kind_of_pts fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact kind_of_other (c := .setup) (by decide) fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; rfl
    · exact kind_of_pts fun tm htm ↦ by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp htm; exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact kind_of_pts fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact kind_of_other (c := .setup) (by decide) fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; rfl
    · refine ⟨fun _ tm htm ↦ ?_, fun tm htm j hj ↦ ?_⟩
      · obtain ⟨-, -, h | ⟨j, -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
        · exact Or.inl ⟨h.choose, h.choose_spec.1⟩
        · exact Or.inr (Or.inl h)
      · obtain ⟨-, -, ⟨k, -, h⟩ | ⟨j', -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
        · exact absurd hj (h j)
        · exact ⟨h, (commitment_of (fun tm htm ↦ (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1) tm
            htm).symm.trans (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1⟩
  · exact kind_of_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [heapValRel, List.mem_singleton] at htm; subst htm; rfl
  · exact kind_of_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl <;> rfl
  · exact kind_of_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [rootRel, List.mem_singleton] at htm; subst htm; rfl
  · exact kind_of_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [cqRel, quotientTermsE_eq] at htm
      obtain ⟨i, -, h1, -, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
      rw [h1]; rfl
  · exact kind_of_other (c := .c2) (by decide) fun tm htm ↦ by
      rw [blockRelE_eq] at htm
      rcases List.mem_cons.mp htm with rfl | htm
      · rfl
      · obtain ⟨i, -, h1, -, -⟩ := mem_qTermsR _ _ _ _ _ tm htm
        rw [h1]; rfl

end Pi1.Ids

end

/-- info: 'Pi1.Ids.relsAt_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.relsAt_kinds
