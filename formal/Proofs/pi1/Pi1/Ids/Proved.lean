-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Final

@[expose] public section

/-!
# Bridges proved

* **`allCommitted`** (`FinalBridges.allCommitted`): every commitment has relations at `t`: `C1` the memory's final
  counts, `C2` the heap's value, the setup the memory's addresses; so `combineE` returns a claim on each.
* **`layoutVars`** (`FinalBridges.layoutVars`): every stack has at most the batch's variables.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code

/-- A fold whose steps keep their accumulator's first component keeps it. -/
theorem mem_foldl_fst {α β γ : Type} (l : List α) (f : Array β × γ → α → Array β × γ)
    (h : ∀ acc x, ∀ y ∈ acc.1, y ∈ (f acc x).1) : ∀ (a : Array β × γ), ∀ y ∈ a.1, y ∈ (l.foldl f a).1 := by
  induction l with
  | nil => intro a y hy; exact hy
  | cons x l ih => intro a y hy; exact ih _ y (h a x y hy)

/-- **`C2`'s relations keep the relations before them and hold the heap's value.** -/
theorem heapRelationsE_mem (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    (∀ r ∈ relations, r ∈ (heapRelationsE S active weights beta w m relations).1) ∧
      (⟨[term .heap (w.take S.heap.h) 1], m.heapValue⟩ : Relation E) ∈
        (heapRelationsE S active weights beta w m relations).1 := by
  unfold heapRelationsE
  simp only [Array.mem_push]
  refine ⟨fun r hr ↦ Or.inl (mem_foldl_fst _ _ (fun acc x y hy ↦ ?_) _ _ ?_),
    Or.inl (mem_foldl_fst _ _ (fun acc x y hy ↦ ?_) _ _ ?_)⟩
  · obtain ⟨⟨lv, r, pos⟩, i⟩ := x
    cases lv <;> simp [hy]
  · simp [hr]
  · obtain ⟨⟨lv, r, pos⟩, i⟩ := x
    cases lv <;> simp [hy]
  · simp

theorem mainRelsE_c1 (S : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE S pw alphas weights beta gamma t w vals).relations, r.commitment = .c1 := by
  unfold mainRelsE
  simp only [Array.mem_push]
  exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))), rfl⟩

theorem mainRelsE_setup (S : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE S pw alphas weights beta gamma t w vals).relations, r.commitment = .setup := by
  unfold mainRelsE
  simp only [Array.mem_push]
  exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))), rfl⟩

/-- **Every commitment has a relation at `t`.** -/
theorem mem_relsAt (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) :
    ∀ c, ∃ r ∈ relsAt D s ch fd t vals, r.commitment = c := by
  intro c
  unfold relsAt
  simp only [Array.mem_toList_iff, Array.mem_push]
  cases c
  · obtain ⟨r, hr, hc⟩ := mainRelsE_c1 D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4)
      (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList (ch.getD 1 0) (ch.getD 2 0) t (wOf D.shape t) vals
    exact ⟨r, Or.inl ((heapRelationsE_mem _ _ _ _ _ _ _).1 _ hr), hc⟩
  · exact ⟨_, Or.inl (heapRelationsE_mem _ _ _ _ _ _ _).2, rfl⟩
  · obtain ⟨r, hr, hc⟩ := mainRelsE_setup D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4)
      (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList (ch.getD 1 0) (ch.getD 2 0) t (wOf D.shape t) vals
    exact ⟨r, Or.inl ((heapRelationsE_mem _ _ _ _ _ _ _).1 _ hr), hc⟩

/-- **`allCommitted`**: `combineE` returns a claim on every commitment. -/
theorem allCommitted (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) (ρ : E) (c : Commitment) :
    (combineE (relsAt D s ch fd t vals) c ρ).isSome := by
  obtain ⟨r, hr, hc⟩ := mem_relsAt D s ch fd t vals c
  have hne : ((relsAt D s ch fd t vals).filter (·.commitment == c)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_filter_pos_iff]
    exact ⟨r, hr, by simp [hc]⟩
  unfold combineE
  simp only [hne]
  rfl

/-- **`layoutVars`**: every stack has at most the batch's variables. -/
theorem layoutVars (S : Shape) (c : Commitment) : (layoutOf S c).vars ≤ batchV S := by
  unfold layoutOf batchV batchVarsOf
  generalize layoutsOf S = L
  have key : ∀ (L : List (Commitment × StackLayout)) (m : ℕ), m ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦
      max m x.2.vars) m ∧ ∀ x ∈ L, x.2.vars ≤ L.foldl (fun m (x : Commitment × StackLayout) ↦ max m x.2.vars) m := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons y L ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m y.2.vars)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx
  cases h : List.find? (fun x : Commitment × StackLayout ↦ x.1 == c) L with
  | none => simp only [Option.map_none, Option.getD_none]; exact Nat.zero_le _
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact (key L 0).2 x (List.mem_of_find?_eq_some h)

end Pi1.Ids

end
