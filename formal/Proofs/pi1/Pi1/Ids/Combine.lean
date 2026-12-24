-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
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
* `outer_value`: the value;
* the points: an array without repetitions (`combinePoints_nodup`), extended by pushes (`Pre`), a term's point found
  at its index (`ix`); `outer_phi`: every additive reading of the fold's terms at the points' indices;
* `longestIdx_idem`: the longest point extending a point is its own longest, so it is kept (`renum_get`);
* `combineEq`: the bridge.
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

/-- **The points' fold keeps only terms' points**: folding relations' terms with a step that keeps the array or
pushes the term's point (`combinePoints`, and `Pi1.Hazard.combinePointsT` on labelled scalars), every point kept is
some relation's term's point. -/
theorem pointsFold_back {S P : Type} (pt : Term S → P) (step : Array P → Term S → Array P)
    (hstep : ∀ A tm, step A tm = A ∨ step A tm = A.push (pt tm)) (ms : List (Relation S)) :
    ∀ x ∈ (ms.foldl (fun A r ↦ r.terms.foldl step A) #[]).toList, ∃ r ∈ ms, ∃ tm ∈ r.terms, pt tm = x := by
  have inner : ∀ (ts : List (Term S)) (A : Array P), ∀ x ∈ (ts.foldl step A).toList,
      x ∈ A.toList ∨ ∃ tm ∈ ts, pt tm = x := by
    intro ts
    induction ts with
    | nil => intro A x h; exact Or.inl h
    | cons tm ts ih =>
      intro A x h
      rw [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨tm', h', rfl⟩
      · rcases hstep A tm with hs | hs <;> rw [hs] at h
        · exact Or.inl h
        · rw [Array.toList_push] at h
          rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨tm, List.mem_cons_self, (List.mem_singleton.mp h).symm⟩
      · exact Or.inr ⟨tm', List.mem_cons_of_mem _ h', rfl⟩
  have outer : ∀ (ms : List (Relation S)) (A : Array P), ∀ x ∈ (ms.foldl (fun A r ↦ r.terms.foldl step A) A).toList,
      x ∈ A.toList ∨ ∃ r ∈ ms, ∃ tm ∈ r.terms, pt tm = x := by
    intro ms
    induction ms with
    | nil => intro A x h; exact Or.inl h
    | cons r ms ih =>
      intro A x h
      rw [List.foldl_cons] at h
      rcases ih _ x h with h | ⟨r', hr', tm, htm, rfl⟩
      · rcases inner r.terms A x h with h | ⟨tm, htm, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, List.mem_cons_self, tm, htm, rfl⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', tm, htm, rfl⟩
  intro x hx
  rcases outer ms #[] x hx with h | h
  · simp at h
  · exact h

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

/-! ## The points: extended by pushes, without repetitions -/

/-- `A`'s points are `B`'s first ones. -/
def Pre (A B : Array (List E)) : Prop := A.size ≤ B.size ∧ ∀ i < A.size, B[i]! = A[i]!

theorem Pre.refl (A : Array (List E)) : Pre A A := ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem Pre.trans {A B C : Array (List E)} (h1 : Pre A B) (h2 : Pre B C) : Pre A C :=
  ⟨h1.1.trans h2.1, fun i hi ↦ (h2.2 i (by have := h1.1; omega)).trans (h1.2 i hi)⟩

theorem pre_push (A : Array (List E)) (x : List E) : Pre A (A.push x) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  rw [getElem!_pos A i hi, getElem!_pos (A.push x) i (by simp; omega), Array.getElem_push_lt hi]

/-- A point's index: the first equal point's (`0` if none). -/
def ix (P : Array (List E)) (p : List E) : ℕ := (P.findIdx? (samePointE · p)).getD 0

theorem ix_eq {P : Array (List E)} (hP : P.toList.Nodup) {i : ℕ} (hi : i < P.size) {p : List E}
    (h : P[i]! = p) : ix P p = i := by
  rw [getElem!_pos P i hi] at h
  unfold ix
  rcases hf : P.findIdx? (fun x ↦ samePointE x p) with _ | j
  · have := Array.findIdx?_eq_none_iff.mp hf P[i] (Array.getElem_mem hi)
    rw [h] at this
    exact absurd (this.symm.trans ((samePointE_iff p p).mpr rfl)) Bool.false_ne_true
  · obtain ⟨hj, hs, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have hpj : P[j] = p := (samePointE_iff _ _).mp hs
    have := (List.Nodup.getElem_inj_iff hP (i := j) (j := i) (hi := by simpa using hj)
      (hj := by simpa using hi)).mp (by simp [hpj, h])
    exact this

theorem innerStep_pre (s : E) (pt : Array (List E) × Array TermT) (t : Term E) :
    Pre pt.1 (innerStep s pt t).1 ∧ (pt.1.toList.Nodup → (innerStep s pt t).1.toList.Nodup) := by
  obtain ⟨p, h1, hle, -, -, hnew⟩ := innerStep_eq s pt t
  rw [h1]
  split_ifs with hlt
  · exact ⟨Pre.refl _, id⟩
  · refine ⟨pre_push _ _, fun h ↦ ?_⟩
    have hnot : t.point ∉ pt.1.toList := by
      intro hm
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
      exact hnew (by omega) i (by simpa using hi) (by simpa using he)
    rw [Array.toList_push]
    exact List.Nodup.append h (List.nodup_singleton _) fun a ha hb ↦ hnot (by
      rw [List.mem_singleton] at hb; exact hb ▸ ha)

theorem inner_pre (s : E) : ∀ (ts : List (Term E)) (pt : Array (List E) × Array TermT),
    Pre pt.1 (ts.foldl (innerStep s) pt).1 ∧ (pt.1.toList.Nodup → (ts.foldl (innerStep s) pt).1.toList.Nodup)
  | [], _ => ⟨Pre.refl _, id⟩
  | t :: ts, pt => by
    have h1 := innerStep_pre s pt t
    have h2 := inner_pre s ts (innerStep s pt t)
    exact ⟨h1.1.trans h2.1, fun h ↦ h2.2 (h1.2 h)⟩

theorem inner_phi (s : E) (P : Array (List E)) (hP : P.toList.Nodup) :
    ∀ (ts : List (Term E)) (pt : Array (List E) × Array TermT), Pre (ts.foldl (innerStep s) pt).1 P →
      (∀ tm ∈ ts, ix P tm.point < P.size) ∧ ∀ G, phi G (ts.foldl (innerStep s) pt).2 =
        phi G pt.2 + s * (ts.map fun tm ↦ tm.coefficient * G tm.column (ix P tm.point) tm.twist).sum
  | [], _, _ => ⟨by simp, fun G ↦ by simp⟩
  | t :: ts, pt, hP' => by
    obtain ⟨p, h1, hle, hget, h2, -⟩ := innerStep_eq s pt t
    have hpre : Pre (innerStep s pt t).1 P := (inner_pre s ts (innerStep s pt t)).1.trans hP'
    have hplt : p < (innerStep s pt t).1.size := by
      rw [h1]; split_ifs with h
      · exact h
      · simp; omega
    have hpP : p < P.size := lt_of_lt_of_le hplt hpre.1
    have hix : ix P t.point = p := ix_eq hP hpP ((hpre.2 p hplt).trans hget)
    obtain ⟨hb, hphi⟩ := inner_phi s P hP ts (innerStep s pt t) hP'
    refine ⟨fun tm htm ↦ ?_, fun G ↦ ?_⟩
    · rcases List.mem_cons.mp htm with rfl | htm
      · rw [hix]; exact hpP
      · exact hb tm htm
    · rw [List.foldl_cons, hphi G, h2, mergeTermE_phi]
      simp only [List.map_cons, List.sum_cons, hix]
      ring

theorem outerStep_eq (ρ : E) (acc : Array (List E) × Array TermT × E × E) (r : Relation E) :
    outerStep ρ acc r = ((r.terms.foldl (innerStep acc.2.2.2) (acc.1, acc.2.1)).1,
      (r.terms.foldl (innerStep acc.2.2.2) (acc.1, acc.2.1)).2, acc.2.2.1 + acc.2.2.2 * r.value, acc.2.2.2 * ρ) := by
  obtain ⟨a, b, v, s⟩ := acc
  rfl

theorem outer_pre (ρ : E) : ∀ (ms : List (Relation E)) (acc : Array (List E) × Array TermT × E × E),
    Pre acc.1 (ms.foldl (outerStep ρ) acc).1 ∧ (acc.1.toList.Nodup → (ms.foldl (outerStep ρ) acc).1.toList.Nodup)
  | [], _ => ⟨Pre.refl _, id⟩
  | r :: ms, acc => by
    have h1 := inner_pre acc.2.2.2 r.terms (acc.1, acc.2.1)
    have h2 := outer_pre ρ ms (outerStep ρ acc r)
    rw [outerStep_eq] at h2
    exact ⟨h1.1.trans h2.1, fun h ↦ h2.2 (h1.2 h)⟩

/-- `Σ_i ρ^i X(l_i)`. -/
theorem zsum_succ (ρ : E) (X : Relation E → E) : ∀ (l : List (Relation E)) (n : ℕ),
    ((l.zipIdx (n + 1)).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum = ρ * ((l.zipIdx n).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum
  | [], _ => by simp
  | a :: l, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, zsum_succ ρ X l (n + 1)]
    ring

theorem zsum_cons (ρ : E) (X : Relation E → E) (a : Relation E) (l : List (Relation E)) :
    (((a :: l).zipIdx).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum = X a + ρ * ((l.zipIdx).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum := by
  simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, zsum_succ ρ X l 0]
  simp

theorem outer_value (ρ : E) : ∀ (ms : List (Relation E)) (acc : Array (List E) × Array TermT × E × E),
    (ms.foldl (outerStep ρ) acc).2.2.1 = acc.2.2.1 + acc.2.2.2 * ((ms.zipIdx).map fun ri ↦ ρ ^ ri.2 * ri.1.value).sum
  | [], _ => by simp
  | r :: ms, acc => by
    rw [List.foldl_cons, outer_value ρ ms, outerStep_eq, zsum_cons]
    ring

theorem outer_phi (ρ : E) (P : Array (List E)) (hP : P.toList.Nodup) :
    ∀ (ms : List (Relation E)) (acc : Array (List E) × Array TermT × E × E), Pre (ms.foldl (outerStep ρ) acc).1 P →
      (∀ r ∈ ms, ∀ tm ∈ r.terms, ix P tm.point < P.size) ∧ ∀ G, phi G (ms.foldl (outerStep ρ) acc).2.1 =
        phi G acc.2.1 + acc.2.2.2 * ((ms.zipIdx).map fun ri ↦ ρ ^ ri.2 *
          (ri.1.terms.map fun tm ↦ tm.coefficient * G tm.column (ix P tm.point) tm.twist).sum).sum
  | [], _, _ => ⟨by simp, fun G ↦ by simp⟩
  | r :: ms, acc, hP' => by
    rw [List.foldl_cons] at hP' ⊢
    obtain ⟨hb, hphi⟩ := outer_phi ρ P hP ms (outerStep ρ acc r) hP'
    have hpre := (outer_pre ρ ms (outerStep ρ acc r)).1.trans hP'
    rw [outerStep_eq] at hpre
    obtain ⟨hb1, hphi1⟩ := inner_phi acc.2.2.2 P hP r.terms (acc.1, acc.2.1) hpre
    refine ⟨fun r' hr' ↦ ?_, fun G ↦ ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hb1
      · exact hb r' hr'
    · rw [hphi G]
      simp only [outerStep_eq]
      rw [hphi1 G, zsum_cons ρ (fun r : Relation E ↦
        (r.terms.map fun tm ↦ tm.coefficient * G tm.column (ix P tm.point) tm.twist).sum)]
      ring

/-- `combinePoints`' step is the term step's points. -/
theorem innerStep_fst (s : E) (pt : Array (List E) × Array TermT) (t : Term E) :
    (innerStep s pt t).1 = match pt.1.findIdx? (samePointE · t.point) with
      | some _ => pt.1
      | none => pt.1.push t.point := by
  unfold innerStep
  rcases pt.1.findIdx? (fun x ↦ samePointE x t.point) with _ | p <;> rfl

theorem inner_fst (s : E) : ∀ (ts : List (Term E)) (pt : Array (List E) × Array TermT),
    (ts.foldl (innerStep s) pt).1 = ts.foldl (fun points tm ↦
      match points.findIdx? (samePointE · tm.point) with
      | some _ => points
      | none => points.push tm.point) pt.1
  | [], _ => rfl
  | t :: ts, pt => by
    rw [List.foldl_cons, inner_fst s ts, innerStep_fst, List.foldl_cons]

theorem outer_fst (ρ : E) : ∀ (ms : List (Relation E)) (acc : Array (List E) × Array TermT × E × E),
    (ms.foldl (outerStep ρ) acc).1 = ms.foldl (fun points r ↦ r.terms.foldl (fun points tm ↦
      match points.findIdx? (samePointE · tm.point) with
      | some _ => points
      | none => points.push tm.point) points) acc.1
  | [], _ => rfl
  | r :: ms, acc => by
    rw [List.foldl_cons, outer_fst ρ ms, outerStep_eq, List.foldl_cons, inner_fst]

theorem combinePoints_eq (ρ : E) (ms : List (Relation E)) :
    combinePoints ms = (ms.foldl (outerStep ρ) (#[], #[], 0, 1)).1 := by
  rw [outer_fst]; rfl

theorem combinePoints_nodup (ms : List (Relation E)) : (combinePoints ms).toList.Nodup := by
  rw [combinePoints_eq 0]
  exact (outer_pre 0 ms _).2 List.nodup_nil

/-! ## The longest points -/

/-- The points having point `p` as a prefix. -/
def cand (P : Array (List E)) (p : ℕ) : List ℕ :=
  (List.range P.size).filter fun q ↦
    P[q]!.length ≥ P[p]!.length && samePointE (P[q]!.take P[p]!.length) P[p]!

/-- Their largest length. -/
def top (P : Array (List E)) (p : ℕ) : ℕ := (cand P p).foldl (fun m q ↦ max m P[q]!.length) 0

theorem longestIdx_def (P : Array (List E)) (p : ℕ) :
    longestIdx P p = ((cand P p).find? fun q ↦ P[q]!.length == top P p).getD p := rfl

theorem mem_cand {P : Array (List E)} {p q : ℕ} : q ∈ cand P p ↔ q < P.size ∧ P[p]! <+: P[q]! := by
  unfold cand
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, samePointE_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ List.prefix_iff_eq_take.mpr h.2.symm, fun h ↦
    ⟨h.length_le, (List.prefix_iff_eq_take.mp h).symm⟩⟩

theorem foldl_max (g : ℕ → ℕ) : ∀ (l : List ℕ) (m : ℕ),
    (∀ q ∈ l, g q ≤ l.foldl (fun m q ↦ max m (g q)) m) ∧ m ≤ l.foldl (fun m q ↦ max m (g q)) m ∧
      (l.foldl (fun m q ↦ max m (g q)) m = m ∨ ∃ q ∈ l, l.foldl (fun m q ↦ max m (g q)) m = g q)
  | [], m => ⟨by simp, le_rfl, Or.inl rfl⟩
  | a :: l, m => by
    obtain ⟨h1, h2, h3⟩ := foldl_max g l (max m (g a))
    simp only [List.foldl_cons]
    refine ⟨fun q hq ↦ ?_, le_trans (le_max_left _ _) h2, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact le_trans (le_max_right _ _) h2
      · exact h1 q hq
    · rcases h3 with h | ⟨q, hq, h⟩
      · rcases le_total (g a) m with hle | hle
        · exact Or.inl (h.trans (max_eq_left hle))
        · exact Or.inr ⟨a, List.mem_cons_self, h.trans (max_eq_right hle)⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- **The longest point extending point `p`**: a point, extending `p`'s, at least as long as any that does. -/
theorem longestIdx_spec (P : Array (List E)) {p : ℕ} (hp : p < P.size) :
    longestIdx P p < P.size ∧ P[p]! <+: P[longestIdx P p]! ∧
      ∀ q < P.size, P[p]! <+: P[q]! → P[q]!.length ≤ P[longestIdx P p]!.length := by
  obtain ⟨h1, -, h3⟩ := foldl_max (fun q ↦ P[q]!.length) (cand P p) 0
  have hpc : p ∈ cand P p := mem_cand.mpr ⟨hp, List.prefix_refl _⟩
  have hex : ∃ q ∈ cand P p, P[q]!.length = top P p := by
    rcases h3 with h | h
    · exact ⟨p, hpc, le_antisymm ((h1 p hpc).trans_eq h) (Nat.zero_le _) |>.trans h.symm⟩
    · obtain ⟨q, hq, h⟩ := h
      exact ⟨q, hq, h.symm⟩
  rw [longestIdx_def]
  rcases hf : (cand P p).find? (fun q ↦ P[q]!.length == top P p) with _ | q
  · obtain ⟨q, hq, hl⟩ := hex
    have := List.find?_eq_none.mp hf q hq
    simp [hl] at this
  · have hq := mem_cand.mp (List.mem_of_find?_eq_some hf)
    have hl : P[q]!.length = top P p := by simpa using List.find?_some hf
    simp only [hf, Option.getD_some]
    refine ⟨hq.1, hq.2, fun q' hq' hpre ↦ ?_⟩
    rw [hl]
    exact h1 q' (mem_cand.mpr ⟨hq', hpre⟩)

theorem eq_of_getElem! {P : Array (List E)} (hP : P.toList.Nodup) {i j : ℕ} (hi : i < P.size) (hj : j < P.size)
    (h : P[i]! = P[j]!) : i = j := by
  rw [getElem!_pos P i hi, getElem!_pos P j hj] at h
  exact (List.Nodup.getElem_inj_iff hP (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)).mp (by simpa using h)

/-- **The longest point extending a longest point is itself.** -/
theorem longestIdx_idem {P : Array (List E)} (hP : P.toList.Nodup) {p : ℕ} (hp : p < P.size) :
    longestIdx P (longestIdx P p) = longestIdx P p := by
  obtain ⟨hq, hpq, hmax⟩ := longestIdx_spec P hp
  obtain ⟨hq2, hqq2, -⟩ := longestIdx_spec P hq
  have hle := hmax _ hq2 (hpq.trans hqq2)
  exact eq_of_getElem! hP hq2 hq (hqq2.eq_of_length (le_antisymm hqq2.length_le hle)).symm

/-! ## The claim -/

/-- Each point's longest extension. -/
def longestArr (P : Array (List E)) : Array ℕ := (Array.range P.size).map (longestIdx P)

/-- The kept points: their own longest. -/
def keptOf (P : Array (List E)) : List ℕ := (List.range P.size).filter fun p ↦ (longestArr P)[p]! == p

/-- A point's index among the kept ones. -/
def renum (P : Array (List E)) (p : ℕ) : ℕ := (keptOf P).idxOf (longestArr P)[p]!

/-- The final merge's step. -/
def mstep (ren : ℕ → ℕ) (merged : Array TermT) : TermT → Array TermT
  | (column, p, twist, coefficient) => mergeTermE merged column (ren p) twist coefficient

/-- `combineE`'s claim from its fold. -/
def finalizeE (len : ℕ) (R : Array (List E) × Array TermT × E × E) : Combined E :=
  ⟨(keptOf R.1).map (R.1[·]!), (R.2.1.foldl (mstep (renum R.1)) #[]).toList, R.2.2.1, len⟩

theorem combineE_eq (rels : List (Relation E)) (c : Commitment) (ρ : E) :
    combineE rels c ρ = if (mine rels c).isEmpty then none
      else some (finalizeE (mine rels c).length ((mine rels c).foldl (outerStep ρ) (#[], #[], 0, 1))) := rfl

theorem longestArr_get (P : Array (List E)) {p : ℕ} (hp : p < P.size) : (longestArr P)[p]! = longestIdx P p := by
  rw [getElem!_pos (longestArr P) p (by simp [longestArr, hp])]
  simp [longestArr]

/-- **A term's renumbered point is its point's longest extension.** -/
theorem renum_get {P : Array (List E)} (hP : P.toList.Nodup) {p : ℕ} (hp : p < P.size) :
    ((keptOf P).map (P[·]!)).getD (renum P p) [] = P[longestIdx P p]! := by
  have hq := (longestIdx_spec P hp).1
  have hmem : longestIdx P p ∈ keptOf P := by
    unfold keptOf
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hq, (longestArr_get P hq).trans (longestIdx_idem hP hp)⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  unfold renum
  rw [longestArr_get P hp, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    List.getElem_idxOf hlt]

theorem phi_empty (G : Column → ℕ → ℕ → E) : phi G #[] = 0 := by simp [phi]

theorem merge_fold (G : Column → ℕ → ℕ → E) (ren : ℕ → ℕ) : ∀ (l : List TermT) (acc : Array TermT),
    phi G (l.foldl (mstep ren) acc) = phi G acc + (l.map fun x ↦ x.2.2.2 * G x.1 (ren x.2.1) x.2.2.1).sum
  | [], _ => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, merge_fold G ren l]
    obtain ⟨a, b, k, e⟩ := x
    simp only [mstep, mergeTermE_phi, List.map_cons, List.sum_cons]
    ring

/-- **`combineEq`**: the bridge `CombineEq` holds. -/
theorem combineEq : CombineEq := by
  intro rels c ρ hne
  have he : ¬ ((mine rels c).isEmpty = true) := by simpa using hne
  rw [combineE_eq]
  simp only [he]
  have hPR : combinePoints (mine rels c) = ((mine rels c).foldl (outerStep ρ) (#[], #[], 0, 1)).1 :=
    combinePoints_eq ρ _
  have hnd := combinePoints_nodup (mine rels c)
  rw [hPR] at hnd
  obtain ⟨hb, hphi⟩ := outer_phi ρ _ hnd (mine rels c) (#[], #[], 0, 1) (Pre.refl _)
  refine ⟨_, rfl, ?_, fun F ↦ ?_⟩
  · show ((mine rels c).foldl (outerStep ρ) (#[], #[], 0, 1)).2.2.1 = _
    rw [outer_value]
    ring
  · generalize hR : (mine rels c).foldl (outerStep ρ) (#[], #[], 0, 1) = R at hPR hnd hb hphi
    show phi (fun c q tw ↦ F c (((keptOf R.1).map (R.1[·]!)).getD q []) tw)
      (R.2.1.foldl (mstep (renum R.1)) #[]) = _
    rw [← Array.foldl_toList, merge_fold, phi_empty, zero_add]
    have : (R.2.1.toList.map fun x ↦ x.2.2.2 * F x.1 (((keptOf R.1).map (R.1[·]!)).getD (renum R.1 x.2.1) [])
        x.2.2.1).sum = phi (fun c q tw ↦ F c (((keptOf R.1).map (R.1[·]!)).getD (renum R.1 q) []) tw) R.2.1 := rfl
    rw [this, hphi, phi_empty, zero_add, one_mul]
    refine congrArg List.sum (List.map_congr_left fun ri hri ↦ ?_)
    refine congrArg (ρ ^ ri.2 * ·) (congrArg List.sum (List.map_congr_left fun tm htm ↦ ?_))
    rw [renum_get hnd (hb ri.1 (List.fst_mem_of_mem_zipIdx hri) tm htm)]
    simp only [mergedPoint, hPR]
    rfl

/-! ## Every term's point is a point, and its merged point extends it -/

theorem Pre.mem {A B : Array (List E)} (h : Pre A B) {x : List E} (hx : x ∈ A.toList) : x ∈ B.toList := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < A.size := by simpa using hi
  have hB := h.2 i hi'
  rw [getElem!_pos B i (by have := h.1; omega), getElem!_pos A i hi'] at hB
  rw [Array.getElem_toList, ← hB]
  exact Array.getElem_mem_toList _

theorem inner_mem (s : E) : ∀ (ts : List (Term E)) (pt : Array (List E) × Array TermT),
    ∀ t ∈ ts, t.point ∈ (ts.foldl (innerStep s) pt).1.toList
  | [], _, _, h => absurd h (by simp)
  | t :: ts, pt, t', h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · refine ((inner_pre s ts (innerStep s pt t')).1).mem ?_
      obtain ⟨p, h1, hle, hget, -, -⟩ := innerStep_eq s pt t'
      have hplt : p < (innerStep s pt t').1.size := by
        rw [h1]; split_ifs with h
        · exact h
        · simp; omega
      rw [getElem!_pos _ p hplt] at hget
      rw [← hget]
      exact Array.getElem_mem_toList _
    · exact inner_mem s ts _ t' h

theorem outer_mem (ρ : E) : ∀ (ms : List (Relation E)) (acc : Array (List E) × Array TermT × E × E),
    ∀ r ∈ ms, ∀ t ∈ r.terms, t.point ∈ (ms.foldl (outerStep ρ) acc).1.toList
  | [], _, _, h, _, _ => absurd h (by simp)
  | r :: ms, acc, r', h, t, ht => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · refine ((outer_pre ρ ms (outerStep ρ acc r')).1).mem ?_
      rw [outerStep_eq]
      exact inner_mem _ _ _ t ht
    · exact outer_mem ρ ms _ r' h t ht

theorem mem_combinePoints (ms : List (Relation E)) (r : Relation E) (hr : r ∈ ms) (t : Term E)
    (ht : t ∈ r.terms) : t.point ∈ (combinePoints ms).toList := by
  rw [combinePoints_eq 0]
  exact outer_mem 0 ms _ r hr t ht

/-- **A term's merged point extends its point.** -/
theorem mergedPoint_take (ms : List (Relation E)) (r : Relation E) (hr : r ∈ ms) (t : Term E)
    (ht : t ∈ r.terms) : (mergedPoint ms t.point).take t.point.length = t.point := by
  have hnd := combinePoints_nodup ms
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_combinePoints ms r hr t ht)
  have hi' : i < (combinePoints ms).size := by simpa using hi
  have hix : ix (combinePoints ms) t.point = i :=
    ix_eq hnd hi' (by rw [getElem!_pos _ i hi']; simpa using he)
  have hpre := (longestIdx_spec (combinePoints ms) hi').2.1
  have hpi : (combinePoints ms)[i]! = t.point := by rw [getElem!_pos _ i hi']; simpa using he
  rw [hpi] at hpre
  have hm : mergedPoint ms t.point = (combinePoints ms)[longestIdx (combinePoints ms) i]! := by
    rw [← hix]; rfl
  rw [hm]
  exact (List.prefix_iff_eq_take.mp hpre).symm

/-- info: 'Pi1.Ids.combineEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.combineEq

end Pi1.Ids

end
