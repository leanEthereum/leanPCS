-- New here: where a combined claim's terms and points come from (WP-π1c, core fork D4).
module

public import Pi1.Ids.Combine

/-!
# A combined claim's terms, from its relations

`combineE` merges a commitment's relations' terms; a claim term keeps its column and twist, and its point index
names its term's merged point:

* **`combineE_origin`**: every term of `combineE rels c ρ` comes from a term `tm` of a relation of `mine rels c`,
  with the same column and twist, the claim's point at its index `mergedPoint (mine rels c) tm.point`;
* **`mem_combinePoints_iff`**: the points `combineE` keeps are its terms' points (`combinePoints_mem`);
* **`mergedPoint_self`**: a term's merged point is its own when no other point extends it.
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Ids Pi1.Sound.Code

/-! ## Merging keeps what the terms' column, index and twist satisfy -/

/-- **`mergeTermE` keeps a property of the column, the point index and the twist.** -/
theorem mergeTermE_mem (Q : Column → ℕ → ℕ → Prop) (arr : Array TermT) (col : Column) (p tw : ℕ) (c : E)
    (harr : ∀ x ∈ arr, Q x.1 x.2.1 x.2.2.1) (hnew : Q col p tw) :
    ∀ x ∈ mergeTermE arr col p tw c, Q x.1 x.2.1 x.2.2.1 := by
  intro x hx
  unfold mergeTermE at hx
  split at hx
  · rename_i i hi
    obtain ⟨hlt, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    rw [getElem!_pos arr i hlt] at hx
    have hmem : arr[i] ∈ arr := Array.getElem_mem hlt
    revert hx hmem
    generalize arr[i] = v
    obtain ⟨a, b, k, e⟩ := v
    intro hx hmem
    have hx' : x ∈ (arr.setIfInBounds i (a, b, k, e + c)).toList := Array.mem_def.mp hx
    rw [Array.toList_setIfInBounds] at hx'
    rcases List.mem_or_eq_of_mem_set hx' with h | h
    · exact harr x (Array.mem_def.mpr h)
    · subst h
      exact harr (a, b, k, e) hmem
  · rcases Array.mem_push.mp hx with h | h
    · exact harr x h
    · subst h; exact hnew

/-! ## The terms before the final merge -/

/-- What a term of the fold is: a term of `S`, its column and twist, its index a point of `P` that is the term's. -/
def Origin (S : List (Term E)) (P : Array (List E)) (x : TermT) : Prop :=
  ∃ tm ∈ S, x.1 = tm.column ∧ x.2.2.1 = tm.twist ∧ x.2.1 < P.size ∧ P[x.2.1]! = tm.point

theorem inner_origin (s : E) (S : List (Term E)) (P : Array (List E)) :
    ∀ (ts : List (Term E)) (pt : Array (List E) × Array TermT), (∀ tm ∈ ts, tm ∈ S) →
      Pre (ts.foldl (innerStep s) pt).1 P → (∀ x ∈ pt.2, Origin S P x) →
        ∀ x ∈ (ts.foldl (innerStep s) pt).2, Origin S P x
  | [], _, _, _, h => h
  | t :: ts, pt, hS, hP, h => by
    rw [List.foldl_cons] at hP ⊢
    obtain ⟨p, h1, hle, hget, h2, -⟩ := innerStep_eq s pt t
    have hpre : Pre (innerStep s pt t).1 P := (inner_pre s ts (innerStep s pt t)).1.trans hP
    have hplt : p < (innerStep s pt t).1.size := by
      rw [h1]; split_ifs with h
      · exact h
      · simp; omega
    refine inner_origin s S P ts _ (fun tm htm ↦ hS tm (List.mem_cons_of_mem _ htm)) hP ?_
    rw [h2]
    refine mergeTermE_mem (fun col q tw ↦ ∃ tm ∈ S, col = tm.column ∧ tw = tm.twist ∧ q < P.size ∧ P[q]! = tm.point)
      pt.2 t.column p t.twist _ (fun x hx ↦ ?_) ⟨t, hS t (List.mem_cons_self ..), rfl, rfl,
        lt_of_lt_of_le hplt hpre.1, (hpre.2 p hplt).trans hget⟩
    obtain ⟨tm, htm, h1, h2, h3, h4⟩ := h x hx
    exact ⟨tm, htm, h1, h2, h3, h4⟩

theorem outer_origin (ρ : E) (ms : List (Relation E)) (P : Array (List E)) :
    ∀ (rs : List (Relation E)) (acc : Array (List E) × Array TermT × E × E), (∀ r ∈ rs, r ∈ ms) →
      Pre (rs.foldl (outerStep ρ) acc).1 P →
      (∀ x ∈ acc.2.1, Origin (ms.flatMap (·.terms)) P x) →
        ∀ x ∈ (rs.foldl (outerStep ρ) acc).2.1, Origin (ms.flatMap (·.terms)) P x
  | [], _, _, _, h => h
  | r :: rs, acc, hms, hP, h => by
    rw [List.foldl_cons] at hP ⊢
    have hpre := (outer_pre ρ rs (outerStep ρ acc r)).1.trans hP
    refine outer_origin ρ ms P rs _ (fun r' hr' ↦ hms r' (List.mem_cons_of_mem _ hr')) hP ?_
    rw [outerStep_eq] at hpre ⊢
    exact inner_origin acc.2.2.2 _ P r.terms (acc.1, acc.2.1)
      (fun tm htm ↦ List.mem_flatMap.mpr ⟨r, hms r (List.mem_cons_self ..), htm⟩) hpre h

/-! ## The final merge -/

theorem merge_origin (ren : ℕ → ℕ) (Q : Column → ℕ → ℕ → Prop) :
    ∀ (l : List TermT) (acc : Array TermT), (∀ x ∈ acc, Q x.1 x.2.1 x.2.2.1) →
      (∀ y ∈ l, Q y.1 (ren y.2.1) y.2.2.1) → ∀ x ∈ l.foldl (mstep ren) acc, Q x.1 x.2.1 x.2.2.1
  | [], _, h, _ => h
  | y :: l, acc, h, hl => by
    rw [List.foldl_cons]
    refine merge_origin ren Q l _ ?_ (fun y' hy' ↦ hl y' (List.mem_cons_of_mem _ hy'))
    obtain ⟨a, b, k, e⟩ := y
    exact mergeTermE_mem Q acc a (ren b) k e h (hl _ (List.mem_cons_self ..))

/-- **A combined claim's term comes from one of its relations' terms**: same column, same twist, the claim's point at
its index the term's merged point. -/
theorem combineE_origin (rels : List (Relation E)) (c : Commitment) (ρ : E) (claim : Combined E)
    (h : combineE rels c ρ = some claim) :
    ∀ x ∈ claim.terms, ∃ r ∈ mine rels c, ∃ tm ∈ r.terms, x.1 = tm.column ∧ x.2.2.1 = tm.twist ∧
      claim.points.getD x.2.1 [] = mergedPoint (mine rels c) tm.point := by
  rw [combineE_eq] at h
  split_ifs at h with he
  simp only [Option.some.injEq] at h
  subst h
  generalize hR : (mine rels c).foldl (outerStep ρ) (#[], #[], 0, 1) = R
  have hPR : combinePoints (mine rels c) = R.1 := by rw [← hR]; exact combinePoints_eq ρ _
  have hnd : R.1.toList.Nodup := hPR ▸ combinePoints_nodup _
  have hO : ∀ x ∈ R.2.1, Origin ((mine rels c).flatMap (·.terms)) R.1 x := by
    have := outer_origin ρ (mine rels c) R.1 (mine rels c) (#[], #[], 0, 1) (fun r hr ↦ hr)
      (by rw [hR]; exact Pre.refl _) (by simp)
    rwa [hR] at this
  intro x hx
  have key := merge_origin (renum R.1)
    (fun col q tw ↦ ∃ y ∈ R.2.1, col = y.1 ∧ tw = y.2.2.1 ∧ q = renum R.1 y.2.1)
    R.2.1.toList #[] (by simp) (fun y hy ↦ ⟨y, by simpa using hy, rfl, rfl, rfl⟩) x
    (by simpa [finalizeE, Array.foldl_toList] using hx)
  obtain ⟨y, hy, h1, h2, h3⟩ := key
  obtain ⟨tm, htm, g1, g2, g3, g4⟩ := hO y hy
  obtain ⟨r, hr, htr⟩ := List.mem_flatMap.mp htm
  refine ⟨r, hr, tm, htr, h1.trans g1, h2.trans g2, ?_⟩
  show ((keptOf R.1).map (R.1[·]!)).getD x.2.1 [] = _
  rw [h3, renum_get hnd g3]
  have hix : ix R.1 tm.point = y.2.1 := ix_eq hnd g3 g4
  simp only [mergedPoint, hPR]
  show _ = R.1[longestIdx R.1 (ix R.1 tm.point)]!
  rw [hix]

/-! ## The points -/

theorem inner_points_mem (S : List (Term E)) :
    ∀ (ts : List (Term E)) (points : Array (List E)), (∀ tm ∈ ts, tm ∈ S) →
      (∀ q ∈ points, ∃ tm ∈ S, tm.point = q) →
      ∀ q ∈ ts.foldl (fun points tm ↦ match points.findIdx? (samePointE · tm.point) with
        | some _ => points
        | none => points.push tm.point) points, ∃ tm ∈ S, tm.point = q
  | [], _, _, h => h
  | t :: ts, points, hS, h => by
    rw [List.foldl_cons]
    refine inner_points_mem S ts _ (fun tm htm ↦ hS tm (List.mem_cons_of_mem _ htm)) ?_
    split
    · exact h
    · intro q hq
      rcases Array.mem_push.mp hq with hq | hq
      · exact h q hq
      · exact ⟨t, hS t (List.mem_cons_self ..), hq.symm⟩

/-- **Every point `combineE` keeps is a term's point.** -/
theorem combinePoints_mem (ms : List (Relation E)) :
    ∀ q ∈ combinePoints ms, ∃ r ∈ ms, ∃ tm ∈ r.terms, tm.point = q := by
  have key : ∀ (rs : List (Relation E)) (points : Array (List E)), (∀ r ∈ rs, r ∈ ms) →
      (∀ q ∈ points, ∃ tm ∈ ms.flatMap (·.terms), tm.point = q) →
      ∀ q ∈ rs.foldl (fun points r ↦ r.terms.foldl (fun points tm ↦
        match points.findIdx? (samePointE · tm.point) with
        | some _ => points
        | none => points.push tm.point) points) points, ∃ tm ∈ ms.flatMap (·.terms), tm.point = q := by
    intro rs
    induction rs with
    | nil => intro _ _ h; exact h
    | cons r rs ih =>
      intro points hms h
      rw [List.foldl_cons]
      refine ih _ (fun r' hr' ↦ hms r' (List.mem_cons_of_mem _ hr')) ?_
      exact inner_points_mem _ r.terms points
        (fun tm htm ↦ List.mem_flatMap.mpr ⟨r, hms r (List.mem_cons_self ..), htm⟩) h
  intro q hq
  unfold combinePoints at hq
  obtain ⟨tm, htm, he⟩ := key ms #[] (fun r hr ↦ hr) (by simp) q hq
  obtain ⟨r, hr, htr⟩ := List.mem_flatMap.mp htm
  exact ⟨r, hr, tm, htr, he⟩

/-- **A term's merged point is its own** when every term point it is a prefix of is itself. -/
theorem mergedPoint_self (ms : List (Relation E)) (r : Relation E) (hr : r ∈ ms) (t : Term E) (ht : t ∈ r.terms)
    (honly : ∀ r' ∈ ms, ∀ tm ∈ r'.terms, t.point <+: tm.point → tm.point = t.point) :
    mergedPoint ms t.point = t.point := by
  have hnd := combinePoints_nodup ms
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_combinePoints ms r hr t ht)
  have hi' : i < (combinePoints ms).size := by simpa using hi
  have hpi : (combinePoints ms)[i]! = t.point := by rw [getElem!_pos _ i hi']; simpa using he
  have hix : ix (combinePoints ms) t.point = i := ix_eq hnd hi' hpi
  obtain ⟨hq, hpre, -⟩ := longestIdx_spec (combinePoints ms) hi'
  rw [hpi] at hpre
  have hmem : (combinePoints ms)[longestIdx (combinePoints ms) i]! ∈ combinePoints ms := by
    rw [getElem!_pos (combinePoints ms) _ hq]; exact Array.getElem_mem hq
  obtain ⟨r', hr', tm, htm, htq⟩ := combinePoints_mem ms _ hmem
  have hm : mergedPoint ms t.point = (combinePoints ms)[longestIdx (combinePoints ms) i]! := by
    rw [← hix]; rfl
  rw [hm, ← htq]
  exact honly r' hr' tm htm (htq ▸ hpre)

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.combineE_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.combineE_origin

/-- info: 'Pi1.Complete.Good.mergedPoint_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.mergedPoint_self
