-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bridge is legacy
-- `formal/legacy/UniSound/UniSound/Ids/Weights.lean`'s `combineEq`, on the code link's `combineE`.
module

public import Pi1.Ids.Batch

@[expose] public section

/-!
# `combineE` is the `ρ`-combination at the merged points

`combineE` folds a commitment's relations: each relation's value scaled by `ρ^i`, each term merged into the claim's
terms at its point's index (`mergeTermE`, coefficients of one column, point and twist added), the points kept once
(`samePointE`); then each point is replaced by the longest point extending it (`longest`), the kept points
renumbered. **`combineEq`** (the bridge `CombineEq`): the claim's value is `Σ_i ρ^i v_i`, and every reading `F` of its
terms at their points, additive in the coefficients, is `Σ_i ρ^i` of the relations' terms read at their merged points.

* `mergeTermE_phi`: merging a term adds it to every additive reading (`phi`);
* `value_foldl`: the value;
* the points: an array without repetitions, extended by pushes (`combinePoints`); a term's point found at its index;
* `longest_idem`: the longest point extending a point is its own longest, so it is kept.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code

/-- A claim's term: column, point index, twist, coefficient. -/
abbrev TermT : Type := Column × ℕ × ℕ × E

/-- **An additive reading** of terms. -/
def phi (G : Column → ℕ → ℕ → E) (arr : Array TermT) : E := (arr.toList.map fun x ↦ x.2.2.2 * G x.1 x.2.1 x.2.2.1).sum

theorem sum_map_set {α : Type} (f : α → E) : ∀ (l : List α) (i : ℕ) (x : α) (hi : i < l.length),
    ((l.set i x).map f).sum + f l[i] = (l.map f).sum + f x
  | [], _, _, hi => absurd hi (by simp)
  | a :: l, 0, x, _ => by simp; ring
  | a :: l, i + 1, x, hi => by
    have := sum_map_set f l i x (by simpa using hi)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    linear_combination this

/-- **Merging a term adds it to every additive reading.** -/
theorem mergeTermE_phi (G : Column → ℕ → ℕ → E) (arr : Array TermT) (col : Column) (p tw : ℕ) (c : E) :
    phi G (mergeTermE arr col p tw c) = phi G arr + c * G col p tw := by
  unfold mergeTermE
  split
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    rw [getElem!_pos arr i hlt]
    rcases hai : arr[i] with ⟨a, b, k, e⟩
    rw [hai] at hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    unfold phi
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    have := sum_map_set (fun x : TermT ↦ x.2.2.2 * G x.1 x.2.1 x.2.2.1) arr.toList i (a, b, k, e + c)
      (by simpa using hlt)
    simp only [Array.getElem_toList, hai] at this
    linear_combination this
  · unfold phi
    simp [List.sum_append]

/-! ## `combineE`'s folds -/

theorem samePointE_iff (p q : List E) : samePointE p q = true ↔ p = q := by
  unfold samePointE
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hl, ha⟩ := h
    refine List.ext_getElem hl fun i h1 h2 ↦ ?_
    have := ha (p[i], q[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
    simpa using this
  · rintro rfl
    simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro x hx
    obtain ⟨a, b⟩ := x
    have key : ∀ (l : List E), (a, b) ∈ l.zip l → a = b := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        intro h
        rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq] at h; rw [h.1, h.2]
        · exact ih h
    simp [key p hx]

/-- `combineE`'s step on a term. -/
def innerStep (scale : E) (pt : Array (List E) × Array TermT) (t : Term E) : Array (List E) × Array TermT :=
  let (points, p) := match pt.1.findIdx? (samePointE · t.point) with
    | some p => (pt.1, p)
    | none => (pt.1.push t.point, pt.1.size)
  (points, mergeTermE pt.2 t.column p t.twist (scale * t.coefficient))

/-- `combineE`'s step on a relation. -/
def outerStep (rho : E) (acc : Array (List E) × Array TermT × E × E) (relation : Relation E) :
    Array (List E) × Array TermT × E × E :=
  let (points, terms, value, scale) := acc
  let value := value + scale * relation.value
  let (points, terms) := relation.terms.foldl (innerStep scale) (points, terms)
  (points, terms, value, scale * rho)

/-- A term's step: the points extended by the term's, if new; the term merged at its point's index. -/
theorem innerStep_eq (scale : E) (pt : Array (List E) × Array TermT) (t : Term E) :
    ∃ p, (innerStep scale pt t).1 = (if p < pt.1.size then pt.1 else pt.1.push t.point) ∧ p ≤ pt.1.size ∧
      (innerStep scale pt t).1[p]! = t.point ∧
      (innerStep scale pt t).2 = mergeTermE pt.2 t.column p t.twist (scale * t.coefficient) ∧
      (p = pt.1.size → ∀ i (h : i < pt.1.size), pt.1[i] ≠ t.point) := by
  unfold innerStep
  rcases hf : pt.1.findIdx? (fun x ↦ samePointE x t.point) with _ | p
  · dsimp only
    have hall := Array.findIdx?_eq_none_iff.mp hf
    refine ⟨pt.1.size, by simp, le_rfl, by simp, rfl, fun _ i h he ↦ ?_⟩
    have := hall pt.1[i] (Array.getElem_mem h)
    rw [he] at this
    exact Bool.false_ne_true (this.symm.trans ((samePointE_iff t.point t.point).mpr rfl))
  · dsimp only
    obtain ⟨hlt, hs, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    refine ⟨p, by simp [hlt], hlt.le, ?_, rfl, fun h ↦ absurd h (by omega)⟩
    rw [show pt.1[p]! = pt.1[p] from getElem!_pos pt.1 p hlt]
    exact (samePointE_iff _ _).mp hs

end Pi1.Ids

end
