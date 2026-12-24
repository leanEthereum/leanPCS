-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.CombineT
public import Pi1.Hazard.Defs
public import Pi1.Hazard.Safe
public import Pi1.Ids.Weight
public import Pi1.Ids.EvalY
public import Pi1.Ids.EvalShapes
public import Pi1.Ids.Limbs

/-!
# The merges' weights, by tag and by value

`combineT` (the recorder's merge, by tag) and `combineE` (the verifier's, by value) give each commitment a claim; the
batch reads a claim through `weightAtE`. **`weightAtE_combineT`**: where the relations are safe to merge (`MergeSafe`)
and `t` is not a root of `Z_bad`, the two claims have the same weight at every point of at most `64` coordinates; their
values, `isSome` and relation counts are equal without hypothesis (`combineT_value`, `combineT_isSome`,
`combineT_relations`), and every non-slot term of `combineT`'s claim sits at a point at least as long as its column's
variables (`combineT_ring_length`, from `MergeSafe`'s lengths alone).

Route: `weightAtE` is the sum of its terms' contributions (`Pi1.Ids.weightAtE_eq`), and both claims are the
`ρ`-combination of the relations' terms at their merged points (`combineEqT`, `Pi1.Ids.combineEq`). A non-slot term's
contribution reads its point only up to its column's variables (`rowVal_take`), where both merged points agree with the
term's (each extends it: by tag, hence by value when tags determine values, `TagsDetermine`). A slot term reads its
point `y(t)` whole; off `Z_bad`'s roots no point of a `C1` relation strictly extends `y(t)` (`eq_y_of_prefix`), so both
merged points are `y(t)`.
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Ids

/-! ## Tags and values -/

/-- **Tags determine values** on every point coordinate of the relations: each coordinate is `(a, v a)`. -/
def TagsDetermine (v : ℕ → E) (rels : List (Relation (ℕ × E))) : Prop :=
  ∀ r ∈ rels, ∀ tm ∈ r.terms, ∀ x ∈ tm.point, x.2 = v x.1

theorem tagsDetermine_tagRels (v : ℕ → E) (rels : List (Relation ℕ)) : TagsDetermine v (tagRels v rels) := by
  intro r hr tm htm x hx
  obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨tm0, -, rfl⟩ := List.mem_map.mp htm
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- **Relations tagged, read at values**: the relations with every node replaced by its value. -/
theorem projRels_tagRels (v : ℕ → E) (rels : List (Relation ℕ)) :
    projRels (tagRels v rels) =
      rels.map fun r ↦ ⟨r.terms.map fun t ↦ ⟨t.column, t.point.map v, t.twist, v t.coefficient⟩, v r.value⟩ := by
  simp [projRels, tagRels, projRel, tagRel, projTerm, tagTerm, valsOf, tagS, Function.comp_def]

theorem projRel_commitment (r : Relation (ℕ × E)) : (projRel r).commitment = r.commitment := by
  rcases r with ⟨_ | ⟨t, ts⟩, x⟩ <;> rfl

theorem mine_projRels (trels : List (Relation (ℕ × E))) (c : Commitment) :
    mine (projRels trels) c = projRels (mineT trels c) := by
  unfold mine mineT projRels
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply, projRel_commitment]

theorem zipIdx_projRels (ms : List (Relation (ℕ × E))) :
    (projRels ms).zipIdx = ms.zipIdx.map (Prod.map projRel id) := List.zipIdx_map

theorem length_valsOf (p : TPoint) : (valsOf p).length = p.length := by simp [valsOf]

theorem valsOf_eq {v : ℕ → E} {p : TPoint} (hp : ∀ x ∈ p, x.2 = v x.1) : valsOf p = (keyOf p).map v := by
  unfold valsOf keyOf
  rw [List.map_map]
  exact List.map_congr_left fun x hx ↦ hp x hx

theorem valsOf_prefix {v : ℕ → E} {p q : TPoint} (hp : ∀ x ∈ p, x.2 = v x.1) (hq : ∀ x ∈ q, x.2 = v x.1)
    (h : keyOf p <+: keyOf q) : valsOf p <+: valsOf q := by
  rw [valsOf_eq hp, valsOf_eq hq]
  exact h.map v

theorem take_eq_of_prefix {p q : List E} (h : p <+: q) {n : ℕ} (hn : n ≤ p.length) : q.take n = p.take n := by
  rw [List.prefix_iff_eq_take.mp h, List.take_take, Nat.min_eq_left hn]

/-! ## A non-slot term reads its point up to its column's variables -/

theorem sqIter_take (n : ℕ) : ∀ (k : ℕ) (p : List E), sqIter k (p.take n) = (sqIter k p).take n
  | 0, _ => rfl
  | k + 1, p => by simp only [sqIter, sqIter_take n k p, List.map_take]

theorem rowProd_take (r q : List E) (len : ℕ) : rowProd r q len = rowProd r (q.take len) len := by
  unfold rowProd
  refine List.foldl_ext _ _ _ fun a k hk ↦ ?_
  have hkl := List.mem_range.mp hk
  have hk' : (q.take len)[k]! = q[k]! := by
    by_cases hq : k < q.length
    · rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k hq, List.getElem_take]
    · rw [getElem!_neg _ k (by simp; omega), getElem!_neg _ k hq]
  simp only [hk']

theorem rowVal_take (r rm pt : List E) (len tw : ℕ) : rowVal r rm pt len tw = rowVal r rm (pt.take len) len tw := by
  unfold rowVal
  split_ifs
  · rw [List.take_take, Nat.min_self]
  · rw [sqIter_take, rowProd_take r (sqIter tw pt) len]

theorem rowVal_congr {r rm p q : List E} {len tw : ℕ} (h : p.take len = q.take len) :
    rowVal r rm p len tw = rowVal r rm q len tw := by
  rw [rowVal_take r rm p, h, ← rowVal_take]

/-! ## `y(t)` is extended by no point off `Z_bad`'s roots -/

/-- **Off `Z_bad`'s roots, no point of a `C1` relation strictly extends `y(t)`**: the digits start with `t`, Flock's
point with `p_0`, and `Z_bad(t) = (y_0(t) + t)(y_0(t) + p_0)`. -/
theorem eq_y_of_prefix {shape : Shape} {t : E} {fp q : List E} (hκ : 1 ≤ kappa shape)
    (hz : (zBad shape (fp.getD 0 0)).eval t ≠ 0)
    (hq : (∃ k, q = (wOf shape t).take k) ∨ q = yOf shape t ∨ q = fp) (hpre : yOf shape t <+: q) :
    q = yOf shape t := by
  have hyl : 1 ≤ (yOf shape t).length := by rw [yOf_length]; exact hκ
  have hy0 : (yOf shape t).getD 0 0 = q.getD 0 0 := by
    have := congrArg (fun l ↦ l.getD 0 0) (List.prefix_iff_eq_take.mp hpre)
    rw [take_getD _ hyl] at this
    exact this
  have hzt : (zBad shape (fp.getD 0 0)).eval t =
      ((yOf shape t).getD 0 0 + t) * ((yOf shape t).getD 0 0 + fp.getD 0 0) := by
    rw [yOf_getD shape t hκ]
    simp [zBad]
  rcases hq with ⟨k, rfl⟩ | h | rfl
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
  · exact h
  · exfalso
    rw [hy0, CharTwo.add_self_eq_zero, mul_zero] at hzt
    exact hz hzt

/-- **A term's merged point (by value) is a term's point.** -/
theorem mergedPoint_back (ms : List (Relation E)) {r : Relation E} (hr : r ∈ ms) {t : Term E} (ht : t ∈ r.terms) :
    ∃ r' ∈ ms, ∃ tm' ∈ r'.terms, tm'.point = mergedPoint ms t.point := by
  have hmem := mem_combinePoints ms r hr t ht
  have hnd := combinePoints_nodup ms
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hi' : i < (combinePoints ms).size := by simpa using hi
  have hPi : (combinePoints ms)[i]! = t.point := by rw [getElem!_pos _ i hi']; simpa using he
  have hix : ix (combinePoints ms) t.point = i := ix_eq hnd hi' hPi
  obtain ⟨hq, -, -⟩ := longestIdx_spec (combinePoints ms) hi'
  have hm : mergedPoint ms t.point = (combinePoints ms)[longestIdx (combinePoints ms) i]! := by
    rw [← hix]; rfl
  rw [hm]
  exact combinePoints_back ms _ (by rw [getElem!_pos (combinePoints ms) _ hq]; exact Array.getElem_mem_toList _)

/-! ## A term's reading at both merged points -/

/-- A term's weight alone at a point (coefficient `1`). -/
def readC (r rm : List E) (L : StackLayout) (col : Column) (pt : List E) (tw : ℕ) : E := contrib r rm L col pt tw 1

theorem weightAtE_sum (cb : Combined E) (L : StackLayout) (r : List E) (b : ℕ) (rm : List E)
    (hr : r.length ≤ 64) (hL : LimbsSmall L) :
    weightAtE cb L r b rm =
      (cb.terms.map fun tm ↦ tm.2.2.2 * readC r rm L tm.1 (cb.points.getD tm.2.1 []) tm.2.2.1).sum := by
  rw [weightAtE_eq cb L r b rm hr hL]
  exact congrArg List.sum (List.map_congr_left fun tm _ ↦ contrib_linear _ _ _ _ _ _ _)

section Read

variable {shape : Shape} {layouts : List (Commitment × StackLayout)} {t : E} {fp : List E}
  {trels : List (Relation (ℕ × E))} {v : ℕ → E}

/-- **A term reads the same at its merged point by tag and by value.** -/
theorem read_eq (hsafe : MergeSafe shape layouts t fp (projRels trels))
    (hz : (zBad shape (fp.getD 0 0)).eval t ≠ 0) (htag : TagsDetermine v trels) (hκ : 1 ≤ kappa shape)
    {c : Commitment} {rel : Relation (ℕ × E)} (hrel : rel ∈ mineT trels c) {tm : Term (ℕ × E)}
    (htm : tm ∈ rel.terms) (r rm : List E) :
    readC r rm (layoutAt layouts c) tm.column (valsOf (mergedPointT (mineT trels c) tm.point)) tm.twist =
      readC r rm (layoutAt layouts c) tm.column (mergedPoint (projRels (mineT trels c)) (valsOf tm.point))
        tm.twist := by
  have hrelT : rel ∈ trels := (List.mem_filter.mp hrel).1
  have hrc : rel.commitment = c := by simpa using (List.mem_filter.mp hrel).2
  have hprel : projRel rel ∈ projRels trels := List.mem_map_of_mem hrelT
  have hpmine : projRel rel ∈ projRels (mineT trels c) := List.mem_map_of_mem hrel
  have hptm : projTerm tm ∈ (projRel rel).terms := List.mem_map_of_mem htm
  have hmineT : ∀ r' ∈ mineT trels c, r' ∈ trels ∧ r'.commitment = c := fun r' hr' ↦
    ⟨(List.mem_filter.mp hr').1, by simpa using (List.mem_filter.mp hr').2⟩
  -- by tag: the merged point is a term's point, extending `tm`'s by value
  obtain ⟨hmem, hkey⟩ := mergedPointT_prefix _ hrel htm
  obtain ⟨r', hr', tm', htm', hpt'⟩ := combinePointsT_back _ _ hmem
  have hvT : valsOf tm.point <+: valsOf (mergedPointT (mineT trels c) tm.point) :=
    valsOf_prefix (htag rel hrelT tm htm) (by rw [← hpt']; exact htag r' (hmineT r' hr').1 tm' htm') hkey
  -- by value
  have hvE : valsOf tm.point <+: mergedPoint (projRels (mineT trels c)) (valsOf tm.point) :=
    List.prefix_iff_eq_take.mpr (mergedPoint_take _ (projRel rel) hpmine (projTerm tm) hptm).symm
  have hsf := hsafe.2 (projRel rel) hprel (projTerm tm) hptm
  have hcc : tm.column.commitment = c := hsf.1.trans ((projRel_commitment rel).trans hrc)
  by_cases hs : ∃ j, tm.column = .qflockSlot j
  · obtain ⟨j, hj⟩ := hs
    have hk := (hsafe.1 (projRel rel) hprel).2 (projTerm tm) hptm j hj
    have hc1 : c = .c1 := by rw [← hrc, ← projRel_commitment]; exact hk.2
    have hy : valsOf tm.point = yOf shape t := hk.1
    have hkind : ∀ r0 ∈ mineT trels c, ∀ t0 ∈ r0.terms,
        (∃ k, valsOf t0.point = (wOf shape t).take k) ∨ valsOf t0.point = yOf shape t ∨ valsOf t0.point = fp :=
      fun r0 hr0 t0 ht0 ↦ (hsafe.1 (projRel r0) (List.mem_map_of_mem (hmineT r0 hr0).1)).1
        (by rw [projRel_commitment, (hmineT r0 hr0).2, hc1]) (projTerm t0) (List.mem_map_of_mem ht0)
    have hT : valsOf (mergedPointT (mineT trels c) tm.point) = yOf shape t := by
      rw [← hpt']
      exact eq_y_of_prefix hκ hz (hkind r' hr' tm' htm') (by rw [hpt', ← hy]; exact hvT)
    have hE : mergedPoint (projRels (mineT trels c)) (valsOf tm.point) = yOf shape t := by
      obtain ⟨r'', hr'', tm'', htm'', hpt''⟩ := mergedPoint_back _ hpmine hptm
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr''
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp htm''
      have hpt0 : valsOf t0.point = mergedPoint (projRels (mineT trels c)) (valsOf tm.point) := hpt''
      rw [← hpt0]
      exact eq_y_of_prefix hκ hz (hkind r0 hr0 t0 ht0) (by rw [hpt0, ← hy]; exact hvE)
    rw [hT, hE]
  · have hs' : ∀ j, tm.column ≠ .qflockSlot j := fun j hj ↦ hs ⟨j, hj⟩
    have hlen : lv (layoutAt layouts c) tm.column ≤ (valsOf tm.point).length := by
      have h2 : colVars layouts tm.column ≤ (valsOf tm.point).length := hsf.2 hs'
      unfold colVars at h2
      rw [hcc] at h2
      exact h2
    unfold readC
    rw [contrib_row _ _ _ _ _ _ _ hs', contrib_row _ _ _ _ _ _ _ hs', rowVal_congr (take_eq_of_prefix hvT hlen),
      rowVal_congr (take_eq_of_prefix hvE hlen)]

end Read

/-! ## The claims -/

theorem combineT_none {trels : List (Relation (ℕ × E))} {c : Commitment} (hm : mineT trels c = []) (ρ : E) :
    combineT trels c ρ = none ∧ combineE (projRels trels) c ρ = none := by
  refine ⟨?_, ?_⟩
  · rw [combineT_eq, hm]; rfl
  · rw [combineE_eq, mine_projRels, hm]; rfl

theorem mine_ne {trels : List (Relation (ℕ × E))} {c : Commitment} (hm : mineT trels c ≠ []) :
    mine (projRels trels) c ≠ [] := by
  rw [mine_projRels]; simpa [projRels] using hm

/-- **The claims' values are equal.** -/
theorem combineT_value (trels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E) :
    ((combineT trels c ρ).getD zeroClaim).value = ((combineE (projRels trels) c ρ).getD zeroClaim).value := by
  by_cases hm : mineT trels c = []
  · rw [(combineT_none hm ρ).1, (combineT_none hm ρ).2]
  · obtain ⟨cbT, hT, hvT, -⟩ := combineEqT trels c ρ hm
    obtain ⟨cbE, hE, hvE, -⟩ := combineEq (projRels trels) c ρ (mine_ne hm)
    rw [hT, hE, Option.getD_some, Option.getD_some, hvT, hvE, mine_projRels, zipIdx_projRels, List.map_map]
    rfl

/-- **Both claims exist or neither.** -/
theorem combineT_isSome (trels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E) :
    (combineT trels c ρ).isSome = (combineE (projRels trels) c ρ).isSome := by
  by_cases hm : mineT trels c = []
  · rw [(combineT_none hm ρ).1, (combineT_none hm ρ).2]
  · obtain ⟨cbT, hT, -⟩ := combineEqT trels c ρ hm
    obtain ⟨cbE, hE, -⟩ := combineEq (projRels trels) c ρ (mine_ne hm)
    rw [hT, hE]; rfl

/-- **The claims combine as many relations.** -/
theorem combineT_relations (trels : List (Relation (ℕ × E))) (c : Commitment) (ρ : E) :
    ((combineT trels c ρ).getD zeroClaim).relations =
      ((combineE (projRels trels) c ρ).getD zeroClaim).relations := by
  by_cases hm : mineT trels c = []
  · rw [(combineT_none hm ρ).1, (combineT_none hm ρ).2]
  · have he : ¬ ((mineT trels c).isEmpty = true) := by simpa using hm
    have he' : ¬ ((mine (projRels trels) c).isEmpty = true) := by simpa using mine_ne hm
    rw [combineT_eq, combineE_eq]
    simp only [he, he']
    show (mineT trels c).length = (mine (projRels trels) c).length
    rw [mine_projRels, projRels, List.length_map]

/-- **Every non-slot term of `combineT`'s claim sits at a point at least as long as its column's variables**: a merge
by tag only lengthens points. From `MergeSafe`'s lengths alone (no `Z_bad` hypothesis). -/
theorem combineT_ring_length {shape : Shape} {layouts : List (Commitment × StackLayout)} {t : E} {fp : List E}
    {trels : List (Relation (ℕ × E))} (hsafe : MergeSafe shape layouts t fp (projRels trels)) (c : Commitment)
    (ρ : E) :
    ∀ x ∈ ((combineT trels c ρ).getD zeroClaim).terms, (∀ j, x.1 ≠ .qflockSlot j) →
      colVars layouts x.1 ≤ (((combineT trels c ρ).getD zeroClaim).points.getD x.2.1 []).length := by
  rcases h : combineT trels c ρ with _ | cb
  · intro x hx; simp [zeroClaim] at hx
  · intro x hx hs
    simp only [Option.getD_some] at hx ⊢
    obtain ⟨rel, hrel, tm, htm, e1, -, e3⟩ := combineT_terms trels c ρ h x hx
    rw [e3, e1, length_valsOf]
    have hsf := (hsafe.2 (projRel rel) (List.mem_map_of_mem (List.mem_filter.mp hrel).1) (projTerm tm)
      (List.mem_map_of_mem htm)).2 (fun j hj ↦ hs j (e1.trans hj))
    have hl := (mergedPointT_prefix _ hrel htm).2.length_le
    rw [length_keyOf, length_keyOf] at hl
    have hp : (projTerm tm).point.length = tm.point.length := length_valsOf _
    exact (hp ▸ hsf).trans hl

/-- **The claims have the same weight**, by tag and by value: where the relations are safe to merge, `t` is not a root
of `Z_bad`, tags determine values, `SHA3`'s height is positive and the commitment's limbs are small, at every point of
at most `64` coordinates. -/
theorem weightAtE_combineT {shape : Shape} {layouts : List (Commitment × StackLayout)} {t : E} {fp : List E}
    {trels : List (Relation (ℕ × E))} {v : ℕ → E} (hsafe : MergeSafe shape layouts t fp (projRels trels))
    (hz : (zBad shape (fp.getD 0 0)).eval t ≠ 0) (htag : TagsDetermine v trels) (hκ : 1 ≤ kappa shape)
    (c : Commitment) (hL : LimbsSmall (layoutAt layouts c)) (ρ : E) (r : List E) (b : ℕ) (rm : List E)
    (hr : r.length ≤ 64) :
    weightAtE ((combineT trels c ρ).getD zeroClaim) (layoutAt layouts c) r b rm =
      weightAtE ((combineE (projRels trels) c ρ).getD zeroClaim) (layoutAt layouts c) r b rm := by
  by_cases hm : mineT trels c = []
  · rw [(combineT_none hm ρ).1, (combineT_none hm ρ).2]
  · obtain ⟨cbT, hT, -, -, hFT⟩ := combineEqT trels c ρ hm
    obtain ⟨cbE, hE, -, hFE⟩ := combineEq (projRels trels) c ρ (mine_ne hm)
    rw [hT, hE, Option.getD_some, Option.getD_some, weightAtE_sum _ _ _ _ _ hr hL, weightAtE_sum _ _ _ _ _ hr hL,
      hFT (readC r rm (layoutAt layouts c)), hFE (readC r rm (layoutAt layouts c)), mine_projRels,
      zipIdx_projRels, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ri hri ↦ ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    congr 1
    rw [show (projRel ri.1).terms = ri.1.terms.map projTerm from rfl, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun tm htm ↦ ?_)
    exact congrArg (tm.coefficient.2 * ·)
      (read_eq hsafe hz htag hκ (List.fst_mem_of_mem_zipIdx hri) htm r rm)

/-- `SHA3`'s height is positive at the reference shapes. -/
theorem kappa_of_shapes {shape : Shape} (hS : shape ∈ Security.Pi1.shapes) : 1 ≤ kappa shape :=
  (evalShape_of ⟨shape, default⟩ hS).kappa

/-- The prefix's layouts' limbs are small at the reference shapes. -/
theorem limbsSmall_layoutsOf {shape : Shape} (hS : shape ∈ Security.Pi1.shapes) (c : Commitment) :
    LimbsSmall (layoutAt (layoutsOf shape) c) :=
  limbsSmall_of shape (evalShape_of ⟨shape, default⟩ hS).batch c

/-- **`weightAtE_combineT` at the prefix's output**: the facts the prefix gives (`PrefixFacts`) and `t` not a root of
`Z_bad` (`zbAt`), for tagged relations whose values are the prefix's. -/
theorem weightAtE_combineT_out {shape : Shape} {out : RelsOut E} (hf : PrefixFacts shape out)
    {trels : List (Relation (ℕ × E))} {v : ℕ → E} (hrels : out.relations.toList = projRels trels)
    (hz : zbAt shape out ≠ 0) (htag : TagsDetermine v trels) (c : Commitment) (ρ : E) (r : List E) (b : ℕ)
    (rm : List E) (hr : r.length ≤ 64) :
    weightAtE ((combineT trels c ρ).getD zeroClaim) (layoutAt out.layouts c) r b rm =
      weightAtE ((combineE out.relations.toList c ρ).getD zeroClaim) (layoutAt out.layouts c) r b rm := by
  have hsafe := hf.safe
  rw [hrels] at hsafe ⊢
  exact weightAtE_combineT hsafe hz htag hf.kappa c (hf.limbs c) ρ r b rm hr

/-- **`combineT_ring_length` at the prefix's output.** -/
theorem combineT_ring_length_out {shape : Shape} {out : RelsOut E} (hf : PrefixFacts shape out)
    {trels : List (Relation (ℕ × E))} (hrels : out.relations.toList = projRels trels) (c : Commitment) (ρ : E) :
    ∀ x ∈ ((combineT trels c ρ).getD zeroClaim).terms, (∀ j, x.1 ≠ .qflockSlot j) →
      colVars out.layouts x.1 ≤ (((combineT trels c ρ).getD zeroClaim).points.getD x.2.1 []).length := by
  have hsafe := hf.safe
  rw [hrels] at hsafe
  exact combineT_ring_length hsafe c ρ

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.weightAtE_combineT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.weightAtE_combineT

/-- info: 'Pi1.Hazard.combineT_ring_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_ring_length

/-- info: 'Pi1.Hazard.combineT_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_value

/-- info: 'Pi1.Hazard.combineT_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_isSome

/-- info: 'Pi1.Hazard.combineT_relations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_relations

/-- info: 'Pi1.Hazard.weightAtE_combineT_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.weightAtE_combineT_out

/-- info: 'Pi1.Hazard.combineT_ring_length_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineT_ring_length_out
