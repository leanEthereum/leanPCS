-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Eval.lean (`coordinatesAt_getD`, `wP_eval`) and
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/{Ev,Eval}.lean (`y_selfK`, `ev_slotK`, `wPK_eval`).
module

public import Pi1.Ids.EvalKinds

@[expose] public section

/-!
# `y(t)` is its own merged point off `Z_bad`'s roots; the constraint quotient's identity at `t`

* `y(t)`, the `SHA3` coordinate functionals at `t`, is the coordinate functionals' polynomials at `t`
  (`coordinatesAtE_getD`); `Z_bad(t) = (y_0(t) + t)(y_0(t) + p_0)` (`zb_eval`).
* **`merged_y`**: off `Z_bad`'s roots, no `C1` point extends `y(t)` (the digits start with `t ≠ y_0(t)`, Flock's
  point with `p_0 ≠ y_0(t)`, `relsAt_kinds`), so `y(t)` is its own merged point, and a slot reads `q_flock`'s claim
  at `(bits(j), y(t))` (`evOK`).
* **`wP_eval`**: the constraint quotient's identity at `t` (trivially at `Z_bad`'s roots).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-! ## The coordinate functionals at `t` -/

theorem sqIterE (t : E) : ∀ m, (fun x : E ↦ x * x)^[m] t = t ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', sqIterE t m, ← pow_two, ← pow_mul, pow_succ]

theorem esum_eq (l : List E) (c : E) : l.foldl (· + ·) c = c + l.sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

theorem zip_sum_range (g : K × E → E) (hg : ∀ x, g (0, x) = 0) (f : ℕ → E) :
    ∀ (n : ℕ) (l : List K), ((l.zip ((List.range n).map f)).map g).sum =
      ((List.range n).map fun m ↦ g (l.getD m 0, f m)).sum
  | 0, l => by simp
  | n + 1, [] => by
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil, List.getD_nil, hg]
    simp
  | n + 1, a :: l => by
    rw [List.range_succ_eq_map, List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.map_map, zip_sum_range g hg (f ∘ Nat.succ) n l, List.map_cons, List.sum_cons, List.map_map]
    congr 1

theorem sum_filter_map {α : Type} (l : List α) (p : α → Bool) (f : α → E) (h : ∀ x, p x = false → f x = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x = true
    · simp [hp, ih]
    · simp [hp, ih, h x (by simpa using hp)]

theorem coordinatesAtE_length (t : E) (a : Array (Array K)) : (coordinatesAtE t a).length = a.size := by
  simp [coordinatesAtE]

/-- **`coordinatesAtE` is the coordinate functionals' polynomials at `t`.** -/
theorem coordinatesAtE_getD (t : E) (a : Array (Array K)) (l : ℕ) (hl : l < a.size) :
    (coordinatesAtE t a).getD l 0 = (yP a l).eval t := by
  unfold coordinatesAtE yP
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, eval_listSum, List.map_map]
  have hrow : a.toList[l]'(by simpa using hl) = a.getD l #[] := by
    rw [Array.getElem_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl]
    rfl
  rw [hrow, UniStatement.esum, esum_eq, zero_add, sum_filter_map _ _ _ (fun x hx ↦ by simp_all), successorsTakeE_eq,
    zip_sum_range (fun p ↦ ofK p.1 * p.2) (fun x ↦ by simp) _ a.size]
  refine congrArg List.sum (List.map_congr_left fun m _ ↦ ?_)
  simp only [Function.comp_apply, Polynomial.eval_mul, eval_C, eval_pow, eval_X, sqIterE]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem size_coordinateFunctionals' (r : ℕ) : (coordinateFunctionals r).size = r := by
  simp [coordinateFunctionals]

theorem yOf_length (S : Shape) (t : E) : (yOf S t).length = S.heights.getD opSha3 0 := by
  rw [yOf, coordinatesAtE_length, size_coordinateFunctionals']

theorem yOf_getD (S : Shape) (t : E) {l : ℕ} (hl : l < S.heights.getD opSha3 0) :
    (yOf S t).getD l 0 = (yP (coordinateFunctionals (S.heights.getD opSha3 0)) l).eval t :=
  coordinatesAtE_getD _ _ _ (by rw [size_coordinateFunctionals']; exact hl)

/-- **`Z_bad` at `t`**: `(y_0(t) + t)(y_0(t) + p_0)`. -/
theorem zb_eval (D : Dep) (fd : Done) (t : E) (hκ : 1 ≤ D.κ) :
    (zb D fd).eval t = ((yOf D.shape t).getD 0 0 + t) * ((yOf D.shape t).getD 0 0 + (flockPointAt D.κ fd).getD 0 0) := by
  rw [yOf_getD D.shape t hκ]
  simp [zb, zBad]

/-! ## The points of a commitment's relations -/

theorem combinePoints_back (ms : List (Relation E)) :
    ∀ x ∈ (combinePoints ms).toList, ∃ r ∈ ms, ∃ tm ∈ r.terms, tm.point = x := by
  have inner : ∀ (ts : List (Term E)) (P : Array (List E)), ∀ x ∈ (ts.foldl (fun points tm ↦
      match points.findIdx? (samePointE · tm.point) with
      | some _ => points
      | none => points.push tm.point) P).toList, x ∈ P.toList ∨ ∃ tm ∈ ts, tm.point = x := by
    intro ts
    induction ts with
    | nil => intro P x h; exact Or.inl h
    | cons tm ts ih =>
      intro P x h
      rw [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨tm', h', rfl⟩
      · split at h
        · exact Or.inl h
        · rw [Array.toList_push] at h
          rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨tm, List.mem_cons_self, (List.mem_singleton.mp h).symm⟩
      · exact Or.inr ⟨tm', List.mem_cons_of_mem _ h', rfl⟩
  have outer : ∀ (ms : List (Relation E)) (P : Array (List E)), ∀ x ∈ (ms.foldl (fun points r ↦ r.terms.foldl
      (fun points tm ↦ match points.findIdx? (samePointE · tm.point) with
        | some _ => points
        | none => points.push tm.point) points) P).toList, x ∈ P.toList ∨ ∃ r ∈ ms, ∃ tm ∈ r.terms, tm.point = x := by
    intro ms
    induction ms with
    | nil => intro P x h; exact Or.inl h
    | cons r ms ih =>
      intro P x h
      rw [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨r', hr', tm, htm, rfl⟩
      · rcases inner r.terms P x h with h | ⟨tm, htm, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, List.mem_cons_self, tm, htm, rfl⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', tm, htm, rfl⟩
  intro x hx
  rcases outer ms #[] x hx with h | h
  · simp at h
  · exact h

/-! ## `y(t)` merged -/

section Y

variable (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E)

/-- **`y(t)` is its own merged point**, off `Z_bad`'s roots, where it is a point of `C1`'s relations. -/
theorem merged_y (hκ : 1 ≤ D.κ) (hz : (zb D fd).eval t ≠ 0) (hy : IsPt D s ch fd t vals .c1 (yOf D.shape t)) :
    mergedPoint (mine (relsAt D s ch fd t vals) .c1) (yOf D.shape t) = yOf D.shape t := by
  obtain ⟨r, hr, hrc, tm, htm, hpt⟩ := hy
  set ms := mine (relsAt D s ch fd t vals) .c1 with hms
  have hrm : r ∈ ms := List.mem_filter.mpr ⟨hr, by simp [hrc]⟩
  have hmem := mem_combinePoints ms r hrm tm htm
  rw [hpt] at hmem
  have hnd := combinePoints_nodup ms
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hi' : i < (combinePoints ms).size := by simpa using hi
  have hPi : (combinePoints ms)[i]! = yOf D.shape t := by rw [getElem!_pos _ i hi']; simpa using he
  have hix : ix (combinePoints ms) (yOf D.shape t) = i := ix_eq hnd hi' hPi
  obtain ⟨hq, hpre, -⟩ := longestIdx_spec (combinePoints ms) hi'
  rw [hPi] at hpre
  have hm : mergedPoint ms (yOf D.shape t) = (combinePoints ms)[longestIdx (combinePoints ms) i]! := by
    rw [← hix]; rfl
  rw [hm]
  generalize hQ : (combinePoints ms)[longestIdx (combinePoints ms) i]! = q at hpre ⊢
  have hqmem : q ∈ (combinePoints ms).toList := by
    rw [← hQ, getElem!_pos (combinePoints ms) _ hq]; exact Array.getElem_mem_toList _
  obtain ⟨r', hr', tm', htm', hpt'⟩ := combinePoints_back ms q hqmem
  have hr'c : r'.commitment = .c1 := by simpa using (List.mem_filter.mp hr').2
  have hk := (relsAt_kinds D s ch fd t vals r' (List.mem_filter.mp hr').1).1 hr'c tm' htm'
  rw [hpt'] at hk
  have hyl : 1 ≤ (yOf D.shape t).length := by rw [yOf_length]; exact hκ
  have hy0 : (yOf D.shape t).getD 0 0 = q.getD 0 0 := by
    have := congrArg (fun l ↦ l.getD 0 0) (List.prefix_iff_eq_take.mp hpre)
    rw [take_getD _ hyl] at this
    exact this
  have hzt := zb_eval D fd t hκ
  rcases hk with ⟨k, rfl⟩ | rfl | rfl
  · exfalso
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      have h1 := hpre.length_le
      rw [List.length_take] at h1
      omega
    rw [take_getD _ hk1, wOf_getD _ _ (by unfold nD; omega), eval_digitP] at hy0
    simp only [Function.iterate_zero, id] at hy0
    rw [hy0, CharTwo.add_self_eq_zero, zero_mul] at hzt
    exact hz hzt
  · rfl
  · exfalso
    rw [hy0, CharTwo.add_self_eq_zero, mul_zero] at hzt
    exact hz hzt

end Y

end Pi1.Ids

end

/-- info: 'Pi1.Ids.merged_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.merged_y
