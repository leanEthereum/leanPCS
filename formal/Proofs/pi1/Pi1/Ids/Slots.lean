-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsW/WeightMle.lean (`y_selfK`, `relsAtK_kinds`, `weightMleK_of`), on
-- the code link's `combineE` (`Pi1.Ids.Combine`).
module

public import Pi1.Ids.EvalAll

@[expose] public section

/-!
# The slots' points are short (`SlotsShort`)

A combined claim's term is one of its commitment's relations' terms, at that term's merged point
(`combineE_origin`). A `q_flock` slot term is the constraint relation's, at `y(t)` (`relsAt_kinds`), and off
`Z_bad`'s roots `y(t)` is its own merged point (`merged_y`): so a slot's point in a combined claim has `h_SHA3` of
`q_flock`'s `11 + h_SHA3` variables (**`slotsShort_of`**).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code

/-! ## A combined claim's terms -/

theorem mergeTermE_pred (Q : Column → ℕ → Prop) (arr : Array TermT) (col : Column) (p tw : ℕ) (c : E)
    (harr : ∀ x ∈ arr.toList, Q x.1 x.2.1) (hq : Q col p) :
    ∀ x ∈ (mergeTermE arr col p tw c).toList, Q x.1 x.2.1 := by
  unfold mergeTermE
  split
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    intro x hx
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact harr x hx
    · rw [getElem!_pos arr i hlt]
      exact harr arr[i] (Array.getElem_mem_toList hlt)
  · intro x hx
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact harr x hx
    · exact hq

/-- What a fold's term names: a term of the relations at the point its index names. -/
def Origin (ms : List (Relation E)) (P : Array (List E)) (col : Column) (p : ℕ) : Prop :=
  ∃ r ∈ ms, ∃ t' ∈ r.terms, t'.column = col ∧ p < P.size ∧ P[p]! = t'.point

theorem origin_pre {ms : List (Relation E)} {A B : Array (List E)} (h : Pre A B) {col : Column} {p : ℕ}
    (ho : Origin ms A col p) : Origin ms B col p := by
  obtain ⟨r, hr, t', ht', hc, hp, he⟩ := ho
  exact ⟨r, hr, t', ht', hc, lt_of_lt_of_le hp h.1, (h.2 p hp).trans he⟩

theorem inner_origin (ms : List (Relation E)) (r : Relation E) (hr : r ∈ ms) (s : E) :
    ∀ (ts : List (Term E)), (∀ t ∈ ts, t ∈ r.terms) → ∀ (pt : Array (List E) × Array TermT),
      (∀ x ∈ pt.2.toList, Origin ms pt.1 x.1 x.2.1) →
      ∀ x ∈ (ts.foldl (innerStep s) pt).2.toList, Origin ms (ts.foldl (innerStep s) pt).1 x.1 x.2.1
  | [], _, _, h => h
  | t :: ts, hts, pt, h => by
    rw [List.foldl_cons]
    refine inner_origin ms r hr s ts (fun t' h' ↦ hts t' (List.mem_cons_of_mem _ h')) _ ?_
    obtain ⟨p, h1, hle, hget, h2, -⟩ := innerStep_eq s pt t
    have hpre : Pre pt.1 (innerStep s pt t).1 := (innerStep_pre s pt t).1
    have hplt : p < (innerStep s pt t).1.size := by
      rw [h1]; split_ifs with h
      · exact h
      · simp; omega
    rw [h2]
    exact mergeTermE_pred (Origin ms (innerStep s pt t).1) _ _ _ _ _
      (fun x hx ↦ origin_pre hpre (h x hx)) ⟨r, hr, t, hts t List.mem_cons_self, rfl, hplt, hget⟩

theorem outer_origin (ms : List (Relation E)) (ρ : E) :
    ∀ (rs : List (Relation E)), (∀ r ∈ rs, r ∈ ms) → ∀ (acc : Array (List E) × Array TermT × E × E),
      (∀ x ∈ acc.2.1.toList, Origin ms acc.1 x.1 x.2.1) →
      ∀ x ∈ (rs.foldl (outerStep ρ) acc).2.1.toList, Origin ms (rs.foldl (outerStep ρ) acc).1 x.1 x.2.1
  | [], _, _, h => h
  | r :: rs, hrs, acc, h => by
    rw [List.foldl_cons]
    refine outer_origin ms ρ rs (fun r' h' ↦ hrs r' (List.mem_cons_of_mem _ h')) _ ?_
    rw [outerStep_eq]
    exact inner_origin ms r (hrs r List.mem_cons_self) acc.2.2.2 r.terms (fun _ h ↦ h) (acc.1, acc.2.1) h

/-- **A combined claim's term is one of its relations' terms, at that term's merged point.** -/
theorem combineE_origin (rels : List (Relation E)) (c : Commitment) (ρ : E) (cb : Combined E)
    (h : combineE rels c ρ = some cb) :
    ∀ tm ∈ cb.terms, ∃ r ∈ mine rels c, ∃ t' ∈ r.terms, t'.column = tm.1 ∧
      cb.points.getD tm.2.1 [] = mergedPoint (mine rels c) t'.point := by
  rw [combineE_eq] at h
  split_ifs at h
  cases h
  set ms := mine rels c
  have hPR : combinePoints ms = (ms.foldl (outerStep ρ) (#[], #[], 0, 1)).1 := combinePoints_eq ρ _
  have hnd := combinePoints_nodup ms
  rw [hPR] at hnd
  have ho := outer_origin ms ρ ms (fun _ h ↦ h) (#[], #[], 0, 1) (by simp)
  generalize hR : ms.foldl (outerStep ρ) (#[], #[], 0, 1) = R at hPR hnd ho
  intro tm htm
  simp only [finalizeE] at htm ⊢
  rw [← Array.foldl_toList] at htm
  have hm : ∀ (l : List TermT) (acc : Array TermT),
      (∀ x ∈ acc.toList, ∃ p, Origin ms R.1 x.1 p ∧ x.2.1 = renum R.1 p) →
      (∀ x ∈ l, Origin ms R.1 x.1 x.2.1) →
      ∀ x ∈ (l.foldl (mstep (renum R.1)) acc).toList, ∃ p, Origin ms R.1 x.1 p ∧ x.2.1 = renum R.1 p := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons y l ih =>
      intro acc hacc hl
      rw [List.foldl_cons]
      refine ih _ ?_ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨col, p, tw, cf⟩ := y
      exact mergeTermE_pred (fun col q ↦ ∃ p, Origin ms R.1 col p ∧ q = renum R.1 p) _ _ _ _ _ hacc
        ⟨p, hl _ List.mem_cons_self, rfl⟩
  obtain ⟨p, ⟨r, hr, t', ht', hc, hp, he⟩, hq⟩ := hm R.2.1.toList #[] (by simp) ho tm htm
  refine ⟨r, hr, t', ht', hc, ?_⟩
  rw [hq, renum_get hnd hp]
  have hix : ix R.1 t'.point = p := ix_eq hnd hp he
  show _ = (combinePoints ms)[longestIdx (combinePoints ms) (ix (combinePoints ms) t'.point)]!
  rw [hPR, hix]

/-! ## The slots -/

/-- **`SlotsShort`**, at a deployment whose shape has its facts. -/
theorem slotsShort_of (D : Dep) (hE : EvalShape D) : SlotsShort D := by
  intro s ch fd t vals ρ c _ _ hz tm htm j hj
  unfold combAt at htm ⊢
  rcases hcb : combineE (relsAt D s ch fd t vals) c ρ with _ | cb
  · rw [hcb] at htm; simp [zeroClaim] at htm
  rw [hcb] at htm
  simp only [Option.getD_some] at htm ⊢
  obtain ⟨r, hr, t', ht', hc, hpt⟩ := combineE_origin _ c ρ cb hcb tm htm
  rw [hpt]
  have hr' := List.mem_filter.mp hr
  rw [hj] at hc
  obtain ⟨hy, hrc⟩ := (relsAt_kinds D s ch fd t vals r hr'.1).2 t' ht' j hc
  have hcc : c = .c1 := by
    have := hr'.2
    simp only [beq_iff_eq] at this
    rw [← this, hrc]
  subst hcc
  rw [hy, merged_y D s ch fd t vals hE.kappa hz ⟨r, hr'.1, hrc, t', ht', hy⟩, yOf_length]
  have hl : lv (layoutOf D.shape .c1) .qflock = _root_.KeccakVm.kWords + D.κ := by
    simp [lv, (qfBlock D).limbs]
  rw [hl]
  show D.κ ≤ _
  omega

end Pi1.Ids

end

/-- info: 'Pi1.Ids.slotsShort_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.slotsShort_of
