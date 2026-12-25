-- New here: the honest relations' combined claims' terms are read as written.
module

public import Pi1.Complete.Core.Batch.Good.Combine
public import Pi1.Complete.Core.Batch.Good.Twist
public import Pi1.Complete.Core.Batch.Weights.Entry
public import Pi1.Complete.Core.Rel.Statement
public import Pi1.Ids.EvalShapes

/-!
# `TermGood` for the honest relations

The honest relations (`relationsWith`, the glue's `honestRels` without Flock's relation) are, each:

* untwisted, their slots below `2^11` (`TwSl`);
* their `q_flock` slot terms at `y(t)` on `C1` relations;
* a `C1` relation's points prefixes of `t`'s digits or `y(t)`

(**`relationsWith_good`**, walked as `Pi1.Ids.relsAt_kinds`). With Flock's ring-switch relation at a point of
`11 + h_SHA3` coordinates, and `y_0(t)` neither `t` nor that point's first coordinate (`Z_bad`'s roots), every term of
their combined claims is `TermGood` (**`termGood_honest`**): the glue's `TermsGood`, given those two facts.
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Ids Pi1.Sound.Code
  Pi1.Complete.Core Pi1.Complete.Weights

/-- **An honest relation at `t`**, as the combined claims read it. -/
structure HGood (w y : List E) (r : Relation E) : Prop where
  twsl : ∀ tm ∈ r.terms, TwSl tm
  slot : ∀ tm ∈ r.terms, ∀ j, tm.column = .qflockSlot j → tm.point = y ∧ r.commitment = .c1
  points : r.commitment = .c1 → ∀ tm ∈ r.terms, (∃ k, tm.point = w.take k) ∨ tm.point = y

theorem hgood_pts {w y : List E} {r : Relation E}
    (h : ∀ tm ∈ r.terms, tm.twist = 0 ∧ (∃ k, tm.point = w.take k) ∧ ∀ j, tm.column ≠ .qflockSlot j) : HGood w y r :=
  ⟨fun tm htm ↦ ⟨(h tm htm).1, fun j hj ↦ absurd hj ((h tm htm).2.2 j)⟩,
    fun tm htm j hj ↦ absurd hj ((h tm htm).2.2 j), fun _ tm htm ↦ Or.inl (h tm htm).2.1⟩

theorem hgood_other {w y : List E} {r : Relation E} {c : Commitment} (hc : c ≠ .c1)
    (h : ∀ tm ∈ r.terms, tm.twist = 0 ∧ tm.column.commitment = c) : HGood w y r := by
  have hk := kind_of_other (w := w) (y := y) (fp := []) hc fun tm htm ↦ (h tm htm).2
  refine ⟨fun tm htm ↦ ⟨(h tm htm).1, fun j hj ↦ ?_⟩, hk.2, fun h1 tm htm ↦ ?_⟩
  · have := (h tm htm).2; rw [hj] at this; exact absurd this.symm hc
  · exact absurd ((h tm htm).2.symm.trans ((commitment_of (fun tm htm ↦ (h tm htm).2) tm htm).trans h1)) hc

/-- **Every honest relation at `t`**, by kind. -/
theorem relationsWith_good (hc : slotsCheck = true) (S : Shape) (pi : Bytes) (alphas : List E) (beta gamma t : E)
    (vals : List E) : ∀ r ∈ relationsWith S pi alphas beta gamma t vals, HGood (digitsAt S t) (yOf S t) r := by
  intro r hr
  unfold relationsWith at hr
  dsimp only at hr
  rw [Array.mem_toList_iff] at hr
  rcases heapRelationsE_back _ _ _ _ _ _ _ r hr with hm | rfl | rfl | rfl | rfl | ⟨bi, -, rfl⟩
  · unfold mainRelsE at hm
    dsimp only at hm
    simp only [Array.mem_push] at hm
    rcases hm with (((((hm | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · rcases mfold_back _ _ _ _ _ _ _ r hm with hm | ⟨tab, -, v, hv⟩
      · simp at hm
      · exact hgood_pts fun tm htm ↦ by
          obtain ⟨c, k, rfl⟩ := tablePartE_terms _ _ _ _ _ _ r hv tm htm
          exact ⟨rfl, ⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact hgood_pts fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨rfl, ⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact hgood_other (c := .setup) (by decide) fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨rfl, rfl⟩
    · exact hgood_pts fun tm htm ↦ by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp htm; exact ⟨rfl, ⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact hgood_pts fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨rfl, ⟨_, rfl⟩, fun _ h ↦ by cases h⟩
    · exact hgood_other (c := .setup) (by decide) fun tm htm ↦ by
        simp only [List.mem_singleton] at htm; subst htm; exact ⟨rfl, rfl⟩
    · refine ⟨constraintRelationE_twsl hc _ _ _ _ _ _ _, fun tm htm j hj ↦ ?_, fun _ tm htm ↦ ?_⟩
      · obtain ⟨-, -, ⟨k, -, h⟩ | ⟨j', -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
        · exact absurd hj (h j)
        · exact ⟨h, (commitment_of (fun tm htm ↦ (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1) tm
            htm).symm.trans (constraintRelationE_cterms _ _ _ _ _ _ _ tm htm).2.1⟩
      · obtain ⟨-, -, h | ⟨j, -, h⟩⟩ := constraintRelationE_cterms _ _ _ _ _ _ _ tm htm
        · exact Or.inl ⟨h.choose, h.choose_spec.1⟩
        · exact Or.inr h
  · exact hgood_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [heapValRel, List.mem_singleton] at htm; subst htm; exact ⟨rfl, rfl⟩
  · exact hgood_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [treeRel, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · exact hgood_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [rootRel, List.mem_singleton] at htm; subst htm; exact ⟨rfl, rfl⟩
  · exact hgood_other (c := .c2) (by decide) fun tm htm ↦ by
      simp only [cqRel, quotientTermsE_eq] at htm
      obtain ⟨i, -, h1, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
      exact ⟨h3, by rw [h1]; rfl⟩
  · exact hgood_other (c := .c2) (by decide) fun tm htm ↦ by
      rw [blockRelE_eq] at htm
      rcases List.mem_cons.mp htm with rfl | htm
      · exact ⟨rfl, rfl⟩
      · obtain ⟨i, -, h1, -, h3⟩ := mem_qTermsR _ _ _ _ _ tm htm
        exact ⟨h3, by rw [h1]; rfl⟩

/-- A nonempty prefix of `P` has the same entry `0` as `P`. -/
theorem getD_zero_of_prefix {y P : List E} (h : y <+: P) (hy : y ≠ []) : P.getD 0 0 = y.getD 0 0 := by
  obtain ⟨u, rfl⟩ := h
  rcases y with _ | ⟨a, y⟩
  · exact absurd rfl hy
  · rfl

/-- Taking `k ≠ 0` entries keeps entry `0`. -/
theorem take_getD_zero (w : List E) (k : ℕ) (hk : k ≠ 0) : (w.take k).getD 0 0 = w.getD 0 0 := by
  rcases k with _ | k
  · exact absurd rfl hk
  · rcases w with _ | ⟨a, w⟩ <;> rfl

/-- **A slot term's point is its own merged point**: no other `C1` point extends `y(t)`, the main relations' points
starting with `t`'s digit and Flock's with its point's first coordinate, which `y_0(t)` is neither. -/
theorem mergedPoint_yOf (hc : slotsCheck = true) (S : Shape) (hκ : 1 ≤ S.heights.getD opSha3 0) (pi : Bytes)
    (alphas : List E) (beta gamma t : E) (vals point slices ringMap : List E)
    (hy : (yOf S t).getD 0 0 ≠ t ∧ (yOf S t).getD 0 0 ≠ point.getD 0 0) {r : Relation E}
    (hr : r ∈ mine (relationsWith S pi alphas beta gamma t vals ++
      [⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩]) .c1) {t' : Term E} (ht' : t' ∈ r.terms)
    (hyp : t'.point = yOf S t) :
    mergedPoint (mine (relationsWith S pi alphas beta gamma t vals ++
      [⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩]) .c1) t'.point = t'.point := by
  have hyl : (yOf S t).length = S.heights.getD opSha3 0 := yOf_length S t
  have hyne : yOf S t ≠ [] := fun h ↦ by
    have h2 := hyl; rw [h, List.length_nil] at h2; omega
  refine mergedPoint_self _ r hr t' ht' fun r' hr' tm' htm' hpre ↦ ?_
  rw [hyp] at hpre ⊢
  obtain ⟨hrel', hrc''⟩ := List.mem_filter.mp hr'
  have hr1 : r'.commitment = .c1 := by simpa using hrc''
  rcases List.mem_append.mp hrel' with h | h
  · rcases (relationsWith_good hc S pi alphas beta gamma t vals r' h).points hr1 tm' htm' with ⟨k, hk⟩ | hk
    · exfalso
      rw [hk] at hpre
      have hk0 : k ≠ 0 := fun h0 ↦ by
        rw [h0, List.take_zero] at hpre
        exact hyne (List.prefix_nil.mp hpre)
      have := getD_zero_of_prefix hpre hyne
      rw [take_getD_zero _ _ hk0, digitsAt, digitsE_getD _ _ 0 (by omega)] at this
      exact hy.1 (by rw [← this]; simp [digitP])
    · exact hk
  · rw [List.mem_singleton] at h
    subst h
    simp only [List.mem_singleton] at htm'
    subst htm'
    exfalso
    exact hy.2 (getD_zero_of_prefix hpre hyne).symm

/-- **Every term of the honest relations' combined claims is read as written** (`TermGood`), Flock's
relation at a point of `11 + h_SHA3` coordinates, `y_0(t)` neither `t` nor that point's first coordinate. -/
theorem termGood_honest (hc : slotsCheck = true) (S : Shape) (hκ : 1 ≤ S.heights.getD opSha3 0) (pi : Bytes)
    (alphas : List E) (beta gamma t : E) (vals point slices ringMap : List E) (ρ : E)
    (hpt : point.length = 11 + S.heights.getD opSha3 0)
    (hy : (yOf S t).getD 0 0 ≠ t ∧ (yOf S t).getD 0 0 ≠ point.getD 0 0) :
    ∀ x ∈ commitments.filterMap (fun c ↦ (combineE (relationsWith S pi alphas beta gamma t vals ++
        [⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩]) c ρ).map (c, ·)),
      ∀ tm ∈ x.2.terms, TermGood x.2 (Pi1.Complete.layoutOf (layoutsOf S) x.1) tm := by
  set rels := relationsWith S pi alphas beta gamma t vals ++
    [(⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩ : Relation E)] with hrels
  set D : Dep := ⟨S, default⟩
  have hDκ : D.κ = S.heights.getD opSha3 0 := rfl
  have hlv : lv (Pi1.Ids.layoutOf S .c1) .qflock = _root_.KeccakVm.kWords + D.κ := by
    simp [lv, (qfBlock D).limbs, D]
  intro x hx
  obtain ⟨c, -, hcx⟩ := List.mem_filterMap.mp hx
  rcases hcb : combineE rels c ρ with _ | cb
  · rw [hcb] at hcx; exact absurd hcx (by simp)
  rw [hcb] at hcx
  simp only [Option.map_some, Option.some.injEq] at hcx
  subst hcx
  intro tm htm
  obtain ⟨r, hr, t', ht', hcol, htw, hpt'⟩ := combineE_originT _ c ρ cb hcb tm htm
  obtain ⟨hrel, hrc⟩ := List.mem_filter.mp hr
  have hrc' : r.commitment = c := by simpa using hrc
  have hcases : r ∈ relationsWith S pi alphas beta gamma t vals ∨
      r = ⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩ := by
    rcases List.mem_append.mp hrel with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  refine ⟨fun hns htwr ↦ ?_, fun j hj ↦ ?_⟩
  · -- Flock's ring-switch term.
    rcases hcases with hm | rfl
    · have h0 := ((relationsWith_good hc S pi alphas beta gamma t vals r hm).twsl t' ht').1
      rw [← htw, htwr] at h0
      exact absurd h0 (by decide)
    · simp only [List.mem_singleton] at ht'
      subst ht'
      have hc1 : c = .c1 := hrc'.symm
      subst hc1
      show lv (Pi1.Ids.layoutOf S .c1) tm.1 ≤ _
      rw [hcol, hlv, hpt']
      show _root_.KeccakVm.kWords + D.κ ≤ (mergedPoint (mine rels .c1) point).length
      have htake : (mergedPoint (mine rels .c1) point).take point.length = point :=
        mergedPoint_take (mine rels .c1) _ hr ⟨.qflock, point, ringTwist, 1⟩ (by simp)
      have := congrArg List.length htake
      rw [List.length_take] at this
      rw [hDκ, show _root_.KeccakVm.kWords = 11 from rfl]
      omega
  · -- A `q_flock` slot term.
    rw [hcol] at hj
    rcases hcases with hm | rfl
    · have hG := relationsWith_good hc S pi alphas beta gamma t vals r hm
      obtain ⟨hyp, hrc1⟩ := hG.slot t' ht' j hj
      have hc1 : c = .c1 := hrc'.symm.trans hrc1
      subst hc1
      have hjlt : j < 2 ^ 11 := (hG.twsl t' ht').2 j hj
      have hyl : (yOf S t).length = S.heights.getD opSha3 0 := yOf_length S t
      have hmy : mergedPoint (mine rels .c1) t'.point = t'.point :=
        mergedPoint_yOf hc S hκ pi alphas beta gamma t vals point slices ringMap hy hr ht' hyp
      refine ⟨qfOff S, ?_, ?_, ?_⟩
      · show (Pi1.Ids.layoutOf S .c1).limbs .qflock =
          [(0, lv (Pi1.Ids.layoutOf S .c1) .qflock, qfOff S)]
        rw [(qfBlock D).limbs, hlv]
      · show _ ≤ lv (Pi1.Ids.layoutOf S .c1) .qflock
        rw [hpt', hmy, hyp, hyl, hlv, hDκ]
        omega
      · show j < 2 ^ (lv (Pi1.Ids.layoutOf S .c1) .qflock - _)
        rw [hpt', hmy, hyp, hyl, hlv, hDκ, show _root_.KeccakVm.kWords + S.heights.getD opSha3 0 -
          S.heights.getD opSha3 0 = 11 by simp [_root_.KeccakVm.kWords]]
        exact hjlt
    · simp only [List.mem_singleton] at ht'
      subst ht'
      cases hj

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.termGood_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.termGood_honest
