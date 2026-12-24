-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Combine

/-!
# The merges by node, read at values

`Spec.Pi1.combine` merges a commitment's relations into one claim, comparing points by `Channel.same`: on the
recorder by node, on `E` by value (`Pi1.Sound.Code.combineE`). **`combineT`** is the recorder's merge read at values:
`combineE` on relations whose scalars carry their node as a tag (`tagRels`), points compared by their coordinates'
tags (`samePointT`), coefficients and values computed on the values, the claim's points read at their values.

* `combineEqT` (the bridge `CombineEqT`, as `Pi1.Ids.combineEq` for `combineE`): the claim's value is `Σ_i ρ^i v_i`,
  and every additive reading of its terms at their points is `Σ_i ρ^i` of the relations' terms read at their merged
  points (`mergedPointT`, the longest point extending the term's by tag);
* `combineT_terms`: each of the claim's terms is a relation's term's column and twist at its merged point;
* `mergedPointT_prefix`, `combinePointsT_back`: a merged point is a term's point, extending the term's point by tag.
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Sound.Code Pi1.Ids

/-! ## Tags -/

/-- **A tagged point**: each coordinate a node and its value. -/
abbrev TPoint : Type := List (ℕ × E)

/-- A tagged point's tags. -/
def keyOf (p : TPoint) : List ℕ := p.map Prod.fst

/-- A tagged point's values. -/
def valsOf (p : TPoint) : List E := p.map Prod.snd

/-- A node tagged with its value. -/
def tagS (v : ℕ → E) (a : ℕ) : ℕ × E := (a, v a)

/-- A term's nodes tagged with their values. -/
def tagTerm (v : ℕ → E) (t : Term ℕ) : Term (ℕ × E) := ⟨t.column, t.point.map (tagS v), t.twist, tagS v t.coefficient⟩

/-- A relation's nodes tagged with their values. -/
def tagRel (v : ℕ → E) (r : Relation ℕ) : Relation (ℕ × E) := ⟨r.terms.map (tagTerm v), tagS v r.value⟩

/-- **Relations on nodes, each node tagged with its value `v`.** -/
def tagRels (v : ℕ → E) (rels : List (Relation ℕ)) : List (Relation (ℕ × E)) := rels.map (tagRel v)

/-- A tagged term's values. -/
def projTerm (t : Term (ℕ × E)) : Term E := ⟨t.column, valsOf t.point, t.twist, t.coefficient.2⟩

/-- A tagged relation's values. -/
def projRel (r : Relation (ℕ × E)) : Relation E := ⟨r.terms.map projTerm, r.value.2⟩

/-- **Tagged relations read at their values.** -/
def projRels (rels : List (Relation (ℕ × E))) : List (Relation E) := rels.map projRel

/-- **A combined claim's scalars mapped.** -/
def _root_.Spec.Pi1.Combined.mapS {S T : Type} (f : S → T) (cb : Combined S) : Combined T :=
  ⟨cb.points.map (·.map f), cb.terms.map fun x ↦ (x.1, x.2.1, x.2.2.1, f x.2.2.2), f cb.value, cb.relations⟩

/-! ## `combineT` -/

/-- Two tagged points are equal by tag (`samePoint` on the recorder). -/
def samePointT (p q : TPoint) : Bool := p.length == q.length && (p.zip q).all fun (x, y) ↦ x.1 == y.1

/-- `combineT`'s fold: the points, the terms, the value, the power of `ρ`. -/
abbrev TAcc : Type := Array TPoint × Array TermT × E × E

/-- A point's index among the points by tag, the point pushed if new. -/
def findT (points : Array TPoint) (q : TPoint) : Array TPoint × ℕ :=
  match points.findIdx? (samePointT · q) with
  | some p => (points, p)
  | none => (points.push q, points.size)

/-- `combineT`'s step on a term. -/
def innerStepT (scale : E) (pt : Array TPoint × Array TermT) (t : Term (ℕ × E)) : Array TPoint × Array TermT :=
  let pp := findT pt.1 t.point
  (pp.1, mergeTermE pt.2 t.column pp.2 t.twist (scale * t.coefficient.2))

/-- `innerStepT` finds the term's point and merges its scaled coefficient. -/
theorem innerStepT_def (scale : E) (pt : Array TPoint × Array TermT) (t : Term (ℕ × E)) :
    innerStepT scale pt t = ((findT pt.1 t.point).1,
      mergeTermE pt.2 t.column (findT pt.1 t.point).2 t.twist (scale * t.coefficient.2)) := rfl

/-- `combineT`'s step on a relation. -/
def outerStepT (rho : E) (acc : TAcc) (relation : Relation (ℕ × E)) : TAcc :=
  let (points, terms, value, scale) := acc
  let value := value + scale * relation.value.2
  let (points, terms) := relation.terms.foldl (innerStepT scale) (points, terms)
  (points, terms, value, scale * rho)

/-- The longest point extending point `p` by tag (the first among the longest). -/
def longestIdxT (points : Array TPoint) (p : ℕ) : ℕ :=
  let candidates := (List.range points.size).filter fun q ↦
    points[q]!.length ≥ points[p]!.length && samePointT (points[q]!.take points[p]!.length) points[p]!
  let top := candidates.foldl (fun m q ↦ max m points[q]!.length) 0
  (candidates.find? fun q ↦ points[q]!.length == top).getD p

/-- Each point's longest extension. -/
def longestArrT (P : Array TPoint) : Array ℕ := (Array.range P.size).map (longestIdxT P)

/-- The kept points: their own longest. -/
def keptOfT (P : Array TPoint) : List ℕ := (List.range P.size).filter fun p ↦ (longestArrT P)[p]! == p

/-- A point's index among the kept ones. -/
def renumT (P : Array TPoint) (p : ℕ) : ℕ := (keptOfT P).idxOf (longestArrT P)[p]!

/-- `combineT`'s claim from its fold, its points read at their values. -/
def finalizeT (len : ℕ) (R : TAcc) : Combined E :=
  ⟨(keptOfT R.1).map fun i ↦ valsOf R.1[i]!, (R.2.1.foldl (mstep (renumT R.1)) #[]).toList, R.2.2.1, len⟩

/-- A commitment's tagged relations, in order. -/
def mineT (rels : List (Relation (ℕ × E))) (c : Commitment) : List (Relation (ℕ × E)) :=
  rels.filter (·.commitment == c)

/-- **The recorder's merge read at values**: `combineE` with points compared by tag, coefficients and values on the
values, the claim's points read at their values. -/
def combineT (relations : List (Relation (ℕ × E))) (commitment : Commitment) (rho : E) : Option (Combined E) :=
  if (mineT relations commitment).isEmpty then none
  else some (finalizeT (mineT relations commitment).length
    ((mineT relations commitment).foldl (outerStepT rho) (#[], #[], 0, 1)))

/-- `combineT`'s points: every term's point, each tag sequence once, in order of first use. -/
def combinePointsT (rels : List (Relation (ℕ × E))) : Array TPoint :=
  rels.foldl (fun points r ↦ r.terms.foldl (fun points tm ↦
    match points.findIdx? (samePointT · tm.point) with
    | some _ => points
    | none => points.push tm.point) points) #[]

/-- **The point `combineT` reads a term at `p` with**: of the points extending `p` by tag, the longest. -/
def mergedPointT (rels : List (Relation (ℕ × E))) (p : TPoint) : TPoint :=
  let points := combinePointsT rels
  points[longestIdxT points ((points.findIdx? (samePointT · p)).getD 0)]!

/-- **`combineT` is the `ρ`-combination at the merged points**, by tag. -/
def CombineEqT : Prop :=
  ∀ (rels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E), mineT rels c ≠ [] →
    ∃ cb, combineT rels c ρ = some cb ∧
      cb.value = ((mineT rels c).zipIdx.map fun ri ↦ ρ ^ ri.2 * ri.1.value.2).sum ∧
      cb.relations = (mineT rels c).length ∧
      ∀ F : Column → List E → ℕ → E,
        (cb.terms.map fun tm ↦ tm.2.2.2 * F tm.1 (cb.points.getD tm.2.1 []) tm.2.2.1).sum =
          ((mineT rels c).zipIdx.map fun ri ↦ ρ ^ ri.2 * (ri.1.terms.map fun tm ↦
            tm.coefficient.2 * F tm.column (valsOf (mergedPointT (mineT rels c) tm.point)) tm.twist).sum).sum

/-! ## Points equal by tag -/

/-- `samePointT` holds exactly when the two points have the same tags. -/
theorem samePointT_iff (p q : TPoint) : samePointT p q = true ↔ keyOf p = keyOf q := by
  induction p generalizing q with
  | nil => cases q <;> simp [samePointT, keyOf]
  | cons a p ih =>
    cases q with
    | nil => simp [samePointT, keyOf]
    | cons b q =>
      have h := ih q
      simp only [samePointT, keyOf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      simp only [samePointT, keyOf, List.length_cons, List.zip_cons_cons, List.all_cons, List.map_cons,
        List.cons.injEq, Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff, List.all_eq_true] at h ⊢
      rw [← h]
      tauto

/-- **Merging a term keeps every term's key in a set** that holds the new key. -/
theorem mergeTermE_supp (Q : Column → ℕ → ℕ → Prop) (arr : Array TermT) (col : Column) (p tw : ℕ) (c : E)
    (h : ∀ y ∈ arr.toList, Q y.1 y.2.1 y.2.2.1) (hn : Q col p tw) :
    ∀ y ∈ (mergeTermE arr col p tw c).toList, Q y.1 y.2.1 y.2.2.1 := by
  unfold mergeTermE
  split
  · rename_i i hi
    obtain ⟨hlt, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    rw [getElem!_pos arr i hlt]
    have hmem : arr[i] ∈ arr.toList := Array.getElem_mem_toList _
    rcases hai : arr[i] with ⟨a, b, k, e⟩
    rw [hai] at hmem
    intro y hy
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact h y hy
    · exact h (a, b, k, e) hmem
  · intro y hy
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact h y hy
    · exact hn

/-! ## The fold's points: extended by pushes, without repeated tags -/

/-- `A`'s points are `B`'s first ones. -/
def PreT (A B : Array TPoint) : Prop := A.size ≤ B.size ∧ ∀ i < A.size, B[i]! = A[i]!

theorem PreT.refl (A : Array TPoint) : PreT A A := ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem PreT.trans {A B C : Array TPoint} (h1 : PreT A B) (h2 : PreT B C) : PreT A C :=
  ⟨h1.1.trans h2.1, fun i hi ↦ (h2.2 i (by have := h1.1; omega)).trans (h1.2 i hi)⟩

theorem preT_push (A : Array TPoint) (x : TPoint) : PreT A (A.push x) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  rw [getElem!_pos A i hi, getElem!_pos (A.push x) i (by simp; omega), Array.getElem_push_lt hi]

/-- No two points with the same tags. -/
def KNodup (P : Array TPoint) : Prop := (P.toList.map keyOf).Nodup

/-- A point's index: the first point with its tags (`0` if none). -/
def ixT (P : Array TPoint) (p : TPoint) : ℕ := (P.findIdx? (samePointT · p)).getD 0

theorem ixT_eq {P : Array TPoint} (hP : KNodup P) {i : ℕ} (hi : i < P.size) {p : TPoint}
    (h : keyOf P[i]! = keyOf p) : ixT P p = i := by
  rw [getElem!_pos P i hi] at h
  unfold ixT
  rcases hf : P.findIdx? (fun x ↦ samePointT x p) with _ | j
  · have := Array.findIdx?_eq_none_iff.mp hf P[i] (Array.getElem_mem hi)
    exact absurd (this.symm.trans ((samePointT_iff _ _).mpr h)) Bool.false_ne_true
  · obtain ⟨hj, hs, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have hpj : keyOf P[j] = keyOf p := (samePointT_iff _ _).mp hs
    have := (List.Nodup.getElem_inj_iff hP (i := j) (j := i) (hi := by simpa using hj)
      (hj := by simpa using hi)).mp (by simp [hpj, h])
    exact this

/-- A term's step: the points extended by the term's, if its tags are new; the term merged at its point's index. -/
theorem innerStepT_eq (scale : E) (pt : Array TPoint × Array TermT) (t : Term (ℕ × E)) :
    ∃ p, (innerStepT scale pt t).1 = (if p < pt.1.size then pt.1 else pt.1.push t.point) ∧ p ≤ pt.1.size ∧
      keyOf (innerStepT scale pt t).1[p]! = keyOf t.point ∧
      (innerStepT scale pt t).2 = mergeTermE pt.2 t.column p t.twist (scale * t.coefficient.2) ∧
      (p = pt.1.size → ∀ i (h : i < pt.1.size), keyOf pt.1[i] ≠ keyOf t.point) := by
  unfold innerStepT findT
  rcases hf : pt.1.findIdx? (fun x ↦ samePointT x t.point) with _ | p
  · dsimp only
    have hall := Array.findIdx?_eq_none_iff.mp hf
    refine ⟨pt.1.size, by simp, le_rfl, by simp, rfl, fun _ i h he ↦ ?_⟩
    have := hall pt.1[i] (Array.getElem_mem h)
    exact Bool.false_ne_true (this.symm.trans ((samePointT_iff _ _).mpr he))
  · dsimp only
    obtain ⟨hlt, hs, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    refine ⟨p, by simp [hlt], hlt.le, ?_, rfl, fun h ↦ absurd h (by omega)⟩
    rw [show pt.1[p]! = pt.1[p] from getElem!_pos pt.1 p hlt]
    exact (samePointT_iff _ _).mp hs

theorem innerStepT_pre (s : E) (pt : Array TPoint × Array TermT) (t : Term (ℕ × E)) :
    PreT pt.1 (innerStepT s pt t).1 ∧ (KNodup pt.1 → KNodup (innerStepT s pt t).1) := by
  obtain ⟨p, h1, hle, -, -, hnew⟩ := innerStepT_eq s pt t
  rw [h1]
  split_ifs with hlt
  · exact ⟨PreT.refl _, id⟩
  · refine ⟨preT_push _ _, fun h ↦ ?_⟩
    have hnot : keyOf t.point ∉ pt.1.toList.map keyOf := by
      intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
      exact hnew (by omega) i (by simpa using hi) (by rw [show pt.1[i] = x by simpa using he, hxe])
    unfold KNodup
    rw [Array.toList_push, List.map_append]
    exact List.Nodup.append h (List.nodup_singleton _) fun a ha hb ↦ hnot (by
      rw [List.map_singleton, List.mem_singleton] at hb; exact hb ▸ ha)

theorem inner_preT (s : E) : ∀ (ts : List (Term (ℕ × E))) (pt : Array TPoint × Array TermT),
    PreT pt.1 (ts.foldl (innerStepT s) pt).1 ∧ (KNodup pt.1 → KNodup (ts.foldl (innerStepT s) pt).1)
  | [], _ => ⟨PreT.refl _, id⟩
  | t :: ts, pt => by
    have h1 := innerStepT_pre s pt t
    have h2 := inner_preT s ts (innerStepT s pt t)
    exact ⟨h1.1.trans h2.1, fun h ↦ h2.2 (h1.2 h)⟩

/-- The fold's terms on a term list: each term's point at its index, its tags those of the point there; the terms'
additive readings; the terms' keys. -/
theorem inner_phiT (s : E) (P : Array TPoint) (hP : KNodup P) :
    ∀ (ts : List (Term (ℕ × E))) (pt : Array TPoint × Array TermT), PreT (ts.foldl (innerStepT s) pt).1 P →
      (∀ tm ∈ ts, ixT P tm.point < P.size ∧ keyOf P[ixT P tm.point]! = keyOf tm.point) ∧
      (∀ G, phi G (ts.foldl (innerStepT s) pt).2 =
        phi G pt.2 + s * (ts.map fun tm ↦ tm.coefficient.2 * G tm.column (ixT P tm.point) tm.twist).sum) ∧
      ∀ Q : Column → ℕ → ℕ → Prop, (∀ y ∈ pt.2.toList, Q y.1 y.2.1 y.2.2.1) →
        (∀ tm ∈ ts, Q tm.column (ixT P tm.point) tm.twist) →
        ∀ y ∈ (ts.foldl (innerStepT s) pt).2.toList, Q y.1 y.2.1 y.2.2.1
  | [], _, _ => ⟨by simp, fun G ↦ by simp, fun _ h _ ↦ h⟩
  | t :: ts, pt, hP' => by
    obtain ⟨p, h1, hle, hget, h2, -⟩ := innerStepT_eq s pt t
    have hpre : PreT (innerStepT s pt t).1 P := (inner_preT s ts (innerStepT s pt t)).1.trans hP'
    have hplt : p < (innerStepT s pt t).1.size := by
      rw [h1]; split_ifs with h
      · exact h
      · simp; omega
    have hpP : p < P.size := lt_of_lt_of_le hplt hpre.1
    have hkey : keyOf P[p]! = keyOf t.point := by rw [hpre.2 p hplt]; exact hget
    have hix : ixT P t.point = p := ixT_eq hP hpP hkey
    obtain ⟨hb, hphi, hsupp⟩ := inner_phiT s P hP ts (innerStepT s pt t) hP'
    refine ⟨fun tm htm ↦ ?_, fun G ↦ ?_, fun Q hQ hts ↦ ?_⟩
    · rcases List.mem_cons.mp htm with rfl | htm
      · rw [hix]; exact ⟨hpP, hkey⟩
      · exact hb tm htm
    · rw [List.foldl_cons, hphi G, h2, mergeTermE_phi]
      simp only [List.map_cons, List.sum_cons, hix]
      ring
    · rw [List.foldl_cons]
      refine hsupp Q ?_ fun tm htm ↦ hts tm (List.mem_cons_of_mem _ htm)
      rw [h2]
      exact mergeTermE_supp Q _ _ _ _ _ hQ (hix ▸ hts t List.mem_cons_self)

/-- `outerStepT` folds the relation's terms, adds its scaled value and advances the power of `ρ`. -/
theorem outerStepT_eq (ρ : E) (acc : TAcc) (r : Relation (ℕ × E)) :
    outerStepT ρ acc r = ((r.terms.foldl (innerStepT acc.2.2.2) (acc.1, acc.2.1)).1,
      (r.terms.foldl (innerStepT acc.2.2.2) (acc.1, acc.2.1)).2, acc.2.2.1 + acc.2.2.2 * r.value.2,
        acc.2.2.2 * ρ) := by
  obtain ⟨a, b, v, s⟩ := acc
  rfl

theorem outer_preT (ρ : E) : ∀ (ms : List (Relation (ℕ × E))) (acc : TAcc),
    PreT acc.1 (ms.foldl (outerStepT ρ) acc).1 ∧ (KNodup acc.1 → KNodup (ms.foldl (outerStepT ρ) acc).1)
  | [], _ => ⟨PreT.refl _, id⟩
  | r :: ms, acc => by
    have h1 := inner_preT acc.2.2.2 r.terms (acc.1, acc.2.1)
    have h2 := outer_preT ρ ms (outerStepT ρ acc r)
    rw [outerStepT_eq] at h2
    exact ⟨h1.1.trans h2.1, fun h ↦ h2.2 (h1.2 h)⟩

/-- `Σ_i ρ^i X(l_i)` from index `n + 1`. -/
theorem zsumT_succ {α : Type} (ρ : E) (X : α → E) : ∀ (l : List α) (n : ℕ),
    ((l.zipIdx (n + 1)).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum = ρ * ((l.zipIdx n).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum
  | [], _ => by simp
  | a :: l, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, zsumT_succ ρ X l (n + 1)]
    ring

theorem zsumT_cons {α : Type} (ρ : E) (X : α → E) (a : α) (l : List α) :
    (((a :: l).zipIdx).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum =
      X a + ρ * ((l.zipIdx).map fun ri ↦ ρ ^ ri.2 * X ri.1).sum := by
  simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, zsumT_succ ρ X l 0]
  simp

theorem outer_valueT (ρ : E) : ∀ (ms : List (Relation (ℕ × E))) (acc : TAcc),
    (ms.foldl (outerStepT ρ) acc).2.2.1 =
      acc.2.2.1 + acc.2.2.2 * ((ms.zipIdx).map fun ri ↦ ρ ^ ri.2 * ri.1.value.2).sum
  | [], _ => by simp
  | r :: ms, acc => by
    rw [List.foldl_cons, outer_valueT ρ ms, outerStepT_eq, zsumT_cons ρ (fun r : Relation (ℕ × E) ↦ r.value.2)]
    ring

theorem outer_phiT (ρ : E) (P : Array TPoint) (hP : KNodup P) :
    ∀ (ms : List (Relation (ℕ × E))) (acc : TAcc), PreT (ms.foldl (outerStepT ρ) acc).1 P →
      (∀ r ∈ ms, ∀ tm ∈ r.terms, ixT P tm.point < P.size ∧ keyOf P[ixT P tm.point]! = keyOf tm.point) ∧
      (∀ G, phi G (ms.foldl (outerStepT ρ) acc).2.1 =
        phi G acc.2.1 + acc.2.2.2 * ((ms.zipIdx).map fun ri ↦ ρ ^ ri.2 *
          (ri.1.terms.map fun tm ↦ tm.coefficient.2 * G tm.column (ixT P tm.point) tm.twist).sum).sum) ∧
      ∀ Q : Column → ℕ → ℕ → Prop, (∀ y ∈ acc.2.1.toList, Q y.1 y.2.1 y.2.2.1) →
        (∀ r ∈ ms, ∀ tm ∈ r.terms, Q tm.column (ixT P tm.point) tm.twist) →
        ∀ y ∈ (ms.foldl (outerStepT ρ) acc).2.1.toList, Q y.1 y.2.1 y.2.2.1
  | [], _, _ => ⟨by simp, fun G ↦ by simp, fun _ h _ ↦ h⟩
  | r :: ms, acc, hP' => by
    rw [List.foldl_cons] at hP' ⊢
    obtain ⟨hb, hphi, hsupp⟩ := outer_phiT ρ P hP ms (outerStepT ρ acc r) hP'
    have hpre := (outer_preT ρ ms (outerStepT ρ acc r)).1.trans hP'
    rw [outerStepT_eq] at hpre
    obtain ⟨hb1, hphi1, hsupp1⟩ := inner_phiT acc.2.2.2 P hP r.terms (acc.1, acc.2.1) hpre
    refine ⟨fun r' hr' ↦ ?_, fun G ↦ ?_, fun Q hQ hts ↦ ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hb1
      · exact hb r' hr'
    · rw [hphi G]
      simp only [outerStepT_eq]
      rw [hphi1 G, zsumT_cons ρ (fun r : Relation (ℕ × E) ↦
        (r.terms.map fun tm ↦ tm.coefficient.2 * G tm.column (ixT P tm.point) tm.twist).sum)]
      ring
    · refine hsupp Q ?_ fun r' hr' ↦ hts r' (List.mem_cons_of_mem _ hr')
      rw [outerStepT_eq]
      exact hsupp1 Q hQ (hts r List.mem_cons_self)

theorem innerStepT_fst (s : E) (pt : Array TPoint × Array TermT) (t : Term (ℕ × E)) :
    (innerStepT s pt t).1 = match pt.1.findIdx? (samePointT · t.point) with
      | some _ => pt.1
      | none => pt.1.push t.point := by
  unfold innerStepT findT
  rcases pt.1.findIdx? (fun x ↦ samePointT x t.point) with _ | p <;> rfl

theorem inner_fstT (s : E) : ∀ (ts : List (Term (ℕ × E))) (pt : Array TPoint × Array TermT),
    (ts.foldl (innerStepT s) pt).1 = ts.foldl (fun points tm ↦
      match points.findIdx? (samePointT · tm.point) with
      | some _ => points
      | none => points.push tm.point) pt.1
  | [], _ => rfl
  | t :: ts, pt => by
    rw [List.foldl_cons, inner_fstT s ts, innerStepT_fst, List.foldl_cons]

theorem outer_fstT (ρ : E) : ∀ (ms : List (Relation (ℕ × E))) (acc : TAcc),
    (ms.foldl (outerStepT ρ) acc).1 = ms.foldl (fun points r ↦ r.terms.foldl (fun points tm ↦
      match points.findIdx? (samePointT · tm.point) with
      | some _ => points
      | none => points.push tm.point) points) acc.1
  | [], _ => rfl
  | r :: ms, acc => by
    rw [List.foldl_cons, outer_fstT ρ ms, outerStepT_eq, List.foldl_cons, inner_fstT]

theorem combinePointsT_eq (ρ : E) (ms : List (Relation (ℕ × E))) :
    combinePointsT ms = (ms.foldl (outerStepT ρ) (#[], #[], 0, 1)).1 := by
  rw [outer_fstT]; rfl

theorem combinePointsT_nodup (ms : List (Relation (ℕ × E))) : KNodup (combinePointsT ms) := by
  rw [combinePointsT_eq 0]
  exact (outer_preT 0 ms _).2 (by simp [KNodup])

/-! ## The longest points -/

/-- The points extending point `p` by tag. -/
def candT (P : Array TPoint) (p : ℕ) : List ℕ :=
  (List.range P.size).filter fun q ↦
    P[q]!.length ≥ P[p]!.length && samePointT (P[q]!.take P[p]!.length) P[p]!

/-- Their largest length. -/
def topT (P : Array TPoint) (p : ℕ) : ℕ := (candT P p).foldl (fun m q ↦ max m P[q]!.length) 0

theorem longestIdxT_def (P : Array TPoint) (p : ℕ) :
    longestIdxT P p = ((candT P p).find? fun q ↦ P[q]!.length == topT P p).getD p := rfl

/-- A point's key is as long as the point. -/
theorem length_keyOf (p : TPoint) : (keyOf p).length = p.length := by simp [keyOf]

theorem mem_candT {P : Array TPoint} {p q : ℕ} : q ∈ candT P p ↔ q < P.size ∧ keyOf P[p]! <+: keyOf P[q]! := by
  unfold candT
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, samePointT_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ List.prefix_iff_eq_take.mpr ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [length_keyOf, ← h.2]
    simp [keyOf, List.map_take]
  · have := h.length_le
    rwa [length_keyOf, length_keyOf] at this
  · have := List.prefix_iff_eq_take.mp h
    rw [length_keyOf] at this
    simp only [keyOf, List.map_take] at this ⊢
    exact this.symm

/-- **The longest point extending point `p` by tag**: a point, extending `p`'s tags, at least as long as any that
does. -/
theorem longestIdxT_spec (P : Array TPoint) {p : ℕ} (hp : p < P.size) :
    longestIdxT P p < P.size ∧ keyOf P[p]! <+: keyOf P[longestIdxT P p]! ∧
      ∀ q < P.size, keyOf P[p]! <+: keyOf P[q]! → P[q]!.length ≤ P[longestIdxT P p]!.length := by
  obtain ⟨h1, -, h3⟩ := foldl_max (fun q ↦ P[q]!.length) (candT P p) 0
  have hpc : p ∈ candT P p := mem_candT.mpr ⟨hp, List.prefix_refl _⟩
  have hex : ∃ q ∈ candT P p, P[q]!.length = topT P p := by
    rcases h3 with h | h
    · exact ⟨p, hpc, le_antisymm ((h1 p hpc).trans_eq h) (Nat.zero_le _) |>.trans h.symm⟩
    · obtain ⟨q, hq, h⟩ := h
      exact ⟨q, hq, h.symm⟩
  rw [longestIdxT_def]
  rcases hf : (candT P p).find? (fun q ↦ P[q]!.length == topT P p) with _ | q
  · obtain ⟨q, hq, hl⟩ := hex
    have := List.find?_eq_none.mp hf q hq
    simp [hl] at this
  · have hq := mem_candT.mp (List.mem_of_find?_eq_some hf)
    have hl : P[q]!.length = topT P p := by simpa using List.find?_some hf
    rw [hf, Option.getD_some]
    refine ⟨hq.1, hq.2, fun q' hq' hpre ↦ ?_⟩
    rw [hl]
    exact h1 q' (mem_candT.mpr ⟨hq', hpre⟩)

theorem eq_of_keyOf {P : Array TPoint} (hP : KNodup P) {i j : ℕ} (hi : i < P.size) (hj : j < P.size)
    (h : keyOf P[i]! = keyOf P[j]!) : i = j := by
  rw [getElem!_pos P i hi, getElem!_pos P j hj] at h
  exact (List.Nodup.getElem_inj_iff hP (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)).mp (by simpa using h)

/-- **The longest point extending a longest point is itself.** -/
theorem longestIdxT_idem {P : Array TPoint} (hP : KNodup P) {p : ℕ} (hp : p < P.size) :
    longestIdxT P (longestIdxT P p) = longestIdxT P p := by
  obtain ⟨hq, hpq, hmax⟩ := longestIdxT_spec P hp
  obtain ⟨hq2, hqq2, -⟩ := longestIdxT_spec P hq
  have hle := hmax _ hq2 (hpq.trans hqq2)
  refine eq_of_keyOf hP hq2 hq (hqq2.eq_of_length (le_antisymm hqq2.length_le ?_)).symm
  rw [length_keyOf, length_keyOf]
  exact hle

/-! ## The claim -/

/-- `combineT` is `none` without a relation on `c`, else the finalized fold over them. -/
theorem combineT_eq (rels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E) :
    combineT rels c ρ = if (mineT rels c).isEmpty then none
      else some (finalizeT (mineT rels c).length ((mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1))) := rfl

theorem longestArrT_get (P : Array TPoint) {p : ℕ} (hp : p < P.size) : (longestArrT P)[p]! = longestIdxT P p := by
  rw [getElem!_pos (longestArrT P) p (by simp [longestArrT, hp])]
  simp [longestArrT]

/-- **A term's renumbered point is its point's longest extension.** -/
theorem renumT_get {P : Array TPoint} (hP : KNodup P) {p : ℕ} (hp : p < P.size) :
    ((keptOfT P).map fun i ↦ valsOf P[i]!).getD (renumT P p) [] = valsOf P[longestIdxT P p]! := by
  have hq := (longestIdxT_spec P hp).1
  have hmem : longestIdxT P p ∈ keptOfT P := by
    unfold keptOfT
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hq, (longestArrT_get P hq).trans (longestIdxT_idem hP hp)⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  unfold renumT
  rw [longestArrT_get P hp, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    List.getElem_idxOf hlt]

/-- The final merge keeps each term's key, renumbered. -/
theorem merge_suppT (ren : ℕ → ℕ) (Q : Column → ℕ → ℕ → Prop) : ∀ (l : List TermT) (acc : Array TermT),
    (∀ y ∈ acc.toList, Q y.1 y.2.1 y.2.2.1) → (∀ y ∈ l, Q y.1 (ren y.2.1) y.2.2.1) →
      ∀ x ∈ (l.foldl (mstep ren) acc).toList, Q x.1 x.2.1 x.2.2.1
  | [], _, h, _ => h
  | y :: l, acc, h, hl => by
    rw [List.foldl_cons]
    refine merge_suppT ren Q l _ ?_ fun y' hy' ↦ hl y' (List.mem_cons_of_mem _ hy')
    obtain ⟨a, b, k, e⟩ := y
    exact mergeTermE_supp Q acc a (ren b) k e h (hl _ List.mem_cons_self)

/-- `mergedPointT` at the fold's points. -/
theorem mergedPointT_eq (ms : List (Relation (ℕ × E))) (p : TPoint) :
    mergedPointT ms p = (combinePointsT ms)[longestIdxT (combinePointsT ms) (ixT (combinePointsT ms) p)]! := rfl

/-- **`combineEqT`**: the bridge `CombineEqT` holds. -/
theorem combineEqT : CombineEqT := by
  intro rels c ρ hne
  have he : ¬ ((mineT rels c).isEmpty = true) := by simpa using hne
  rw [combineT_eq]
  simp only [he]
  have hPR : combinePointsT (mineT rels c) = ((mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1)).1 :=
    combinePointsT_eq ρ _
  have hnd := combinePointsT_nodup (mineT rels c)
  rw [hPR] at hnd
  obtain ⟨hb, hphi, -⟩ := outer_phiT ρ _ hnd (mineT rels c) (#[], #[], 0, 1) (PreT.refl _)
  refine ⟨_, rfl, ?_, rfl, fun F ↦ ?_⟩
  · show ((mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1)).2.2.1 = _
    rw [outer_valueT]
    ring
  · generalize hR : (mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1) = R at hPR hnd hb hphi
    show phi (fun c q tw ↦ F c (((keptOfT R.1).map fun i ↦ valsOf R.1[i]!).getD q []) tw)
      (R.2.1.foldl (mstep (renumT R.1)) #[]) = _
    rw [← Array.foldl_toList, merge_fold, phi_empty, zero_add]
    have : (R.2.1.toList.map fun x ↦ x.2.2.2 * F x.1 (((keptOfT R.1).map fun i ↦ valsOf R.1[i]!).getD
        (renumT R.1 x.2.1) []) x.2.2.1).sum =
        phi (fun c q tw ↦ F c (((keptOfT R.1).map fun i ↦ valsOf R.1[i]!).getD (renumT R.1 q) []) tw) R.2.1 := rfl
    rw [this, hphi, phi_empty, zero_add, one_mul]
    refine congrArg List.sum (List.map_congr_left fun ri hri ↦ ?_)
    refine congrArg (ρ ^ ri.2 * ·) (congrArg List.sum (List.map_congr_left fun tm htm ↦ ?_))
    rw [renumT_get hnd (hb ri.1 (List.fst_mem_of_mem_zipIdx hri) tm htm).1, mergedPointT_eq, hPR]

/-- **Each of the claim's terms is a relation's term's column and twist at its merged point.** -/
theorem combineT_terms (rels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E) {cb : Combined E}
    (h : combineT rels c ρ = some cb) :
    ∀ x ∈ cb.terms, ∃ r ∈ mineT rels c, ∃ tm ∈ r.terms, x.1 = tm.column ∧ x.2.2.1 = tm.twist ∧
      cb.points.getD x.2.1 [] = valsOf (mergedPointT (mineT rels c) tm.point) := by
  rw [combineT_eq] at h
  split at h
  · cases h
  have hPR : combinePointsT (mineT rels c) = ((mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1)).1 :=
    combinePointsT_eq ρ _
  have hnd := combinePointsT_nodup (mineT rels c)
  rw [hPR] at hnd
  obtain ⟨hb, -, hsupp⟩ := outer_phiT ρ _ hnd (mineT rels c) (#[], #[], 0, 1) (PreT.refl _)
  cases h
  generalize hR : (mineT rels c).foldl (outerStepT ρ) (#[], #[], 0, 1) = R at hPR hnd hb hsupp
  let Q : Column → ℕ → ℕ → Prop := fun col q tw ↦ ∃ r ∈ mineT rels c, ∃ tm ∈ r.terms,
    col = tm.column ∧ q = ixT R.1 tm.point ∧ tw = tm.twist
  have h1 : ∀ y ∈ R.2.1.toList, Q y.1 y.2.1 y.2.2.1 :=
    hsupp Q (by simp) fun r hr tm htm ↦ ⟨r, hr, tm, htm, rfl, rfl, rfl⟩
  have h2 := merge_suppT (renumT R.1) (fun col q tw ↦ ∃ r ∈ mineT rels c, ∃ tm ∈ r.terms,
    col = tm.column ∧ q = renumT R.1 (ixT R.1 tm.point) ∧ tw = tm.twist) R.2.1.toList #[] (by simp)
    fun y hy ↦ by
      obtain ⟨r, hr, tm, htm, e1, e2, e3⟩ := h1 y hy
      exact ⟨r, hr, tm, htm, e1, by rw [e2], e3⟩
  intro x hx
  rw [Array.foldl_toList] at h2
  obtain ⟨r, hr, tm, htm, e1, e2, e3⟩ := h2 x hx
  refine ⟨r, hr, tm, htm, e1, e3, ?_⟩
  show ((keptOfT R.1).map fun i ↦ valsOf R.1[i]!).getD x.2.1 [] = _
  rw [e2, renumT_get hnd (hb r hr tm htm).1, mergedPointT_eq, hPR]

/-! ## Every term's merged point -/

/-- **Each term's point has its index and tags in the fold's points.** -/
theorem term_ixT (ms : List (Relation (ℕ × E))) {r : Relation (ℕ × E)} (hr : r ∈ ms) {t : Term (ℕ × E)}
    (ht : t ∈ r.terms) : ixT (combinePointsT ms) t.point < (combinePointsT ms).size ∧
      keyOf (combinePointsT ms)[ixT (combinePointsT ms) t.point]! = keyOf t.point := by
  have hnd := combinePointsT_nodup ms
  rw [combinePointsT_eq 0] at hnd ⊢
  exact (outer_phiT 0 _ hnd ms _ (PreT.refl _)).1 r hr t ht

/-- **A term's merged point is a point of the fold, extending the term's point by tag.** -/
theorem mergedPointT_prefix (ms : List (Relation (ℕ × E))) {r : Relation (ℕ × E)} (hr : r ∈ ms)
    {t : Term (ℕ × E)} (ht : t ∈ r.terms) :
    mergedPointT ms t.point ∈ (combinePointsT ms).toList ∧ keyOf t.point <+: keyOf (mergedPointT ms t.point) := by
  obtain ⟨hi, hk⟩ := term_ixT ms hr ht
  obtain ⟨hq, hpre, -⟩ := longestIdxT_spec (combinePointsT ms) hi
  rw [hk] at hpre
  refine ⟨?_, hpre⟩
  rw [mergedPointT_eq, getElem!_pos (combinePointsT ms) _ hq]
  exact Array.getElem_mem_toList _

/-- **Every point of the fold is a term's point.** -/
theorem combinePointsT_back (ms : List (Relation (ℕ × E))) :
    ∀ x ∈ (combinePointsT ms).toList, ∃ r ∈ ms, ∃ tm ∈ r.terms, tm.point = x := by
  have inner : ∀ (ts : List (Term (ℕ × E))) (P : Array TPoint), ∀ x ∈ (ts.foldl (fun points tm ↦
      match points.findIdx? (samePointT · tm.point) with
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
  have outer : ∀ (ms : List (Relation (ℕ × E))) (P : Array TPoint), ∀ x ∈ (ms.foldl (fun points r ↦
      r.terms.foldl (fun points tm ↦ match points.findIdx? (samePointT · tm.point) with
        | some _ => points
        | none => points.push tm.point) points) P).toList,
      x ∈ P.toList ∨ ∃ r ∈ ms, ∃ tm ∈ r.terms, tm.point = x := by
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

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.combineEqT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineEqT

/-- info: 'Pi1.Hazard.combineT_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_terms

/-- info: 'Pi1.Hazard.mergedPointT_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.mergedPointT_prefix

/-- info: 'Pi1.Hazard.combinePointsT_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pi1.Hazard.combinePointsT_back
