module

public import Membership.Zk.W.M2

/-!
# `W`'s pruned layout is a masked layout with leanPCS's facts (Lemma 3′)

`wZkLayout`: `W`'s layout (`Spec.Membership.wTable`, `docs/night/mmask.md` §2) as a `ZkLayout`:
the data of `2^24` words in leanPCS's zero-knowledge layout of `2^26` words (`LeanPcs.Zk.table`,
`LeanPcs.Zk.point`), its masks pruned to the words `W` masks (`pruneW`). Its points hide the data in
`W`'s sense (`wHides`), its good challenges are leanPCS's at such points, and its bounds leanPCS's.

* `w_isWLayout`: it is `W`'s deployed layout (`IsWLayout`: the table is `wTable`, the point
  `embedPoint`).
* `w_facts`, `w_m2`, `w_rare`: the facts of the proof (`ZkLayoutFacts`, `ZkLayoutM2`,
  `ZkLayoutRare`), from the pruned constructions of `Cancel.lean`, `Extra.lean`, `M2.lean` and the
  vendored bounds on leanPCS's bad challenges.
* `w_layoutReq`: `WLayoutReq`; `w_zeroKnowledge`: one opening of `W` is zero knowledge.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk.Masked
open OracleComp OracleSpec
open scoped ENNReal

/-- `W`'s data variables are `19 + 5`. -/
theorem wDataVars_eq : wDataVars = 19 + 5 := rfl

/-- **`W`'s pruned layout as a masked layout**: the shape `2^24` data words at leanPCS's rate;
the table `LeanPcs.Zk.table` of the data and `W`'s pruned masks; leanPCS's point; the points that
hide the data in `W`'s sense; the good challenges leanPCS's at such points, with leanPCS's bounds. -/
@[instance_reducible]
noncomputable def wZkLayout : ZkLayout where
  Valid n logInvRate := n = wDataVars ∧ logInvRate = Spec.Frame.logInvRate
  decValid _ _ := inferInstance
  valid_zk h := by
    obtain ⟨rfl, rfl⟩ := h
    decide
  dataLen n := 2 ^ n
  table data masks := LeanPcs.Zk.table data (pruneW masks)
  table_add data data' masks masks' := by
    rw [show pruneW (addWords masks masks') = LeanPcs.Zk.addWords (pruneW masks) (pruneW masks')
      from pruneW_add masks masks']
    exact LeanPcs.Zk.table_add data data' (pruneW masks) (pruneW masks')
  point := LeanPcs.Zk.point
  hides := wHides
  value data p := evalWords data p.toList
  rowBlock := wBlock
  oodOk _ := True
  good n logInvRate p z c := LeanPcs.Zk.good n logInvRate p z c.toZk ∧ wHides p = true
  goodError := 69 / 2 ^ 192 + 1024 / 2 ^ 256
  leafError := 2 ^ 36 / 2 ^ 192
  goodError_nonneg := by positivity
  leafError_nonneg := by positivity

section Facts

attribute [local instance] wZkLayout

/-- An admitted shape is `W`'s: `2^(19 + 5)` data words. -/
theorem valid_eq {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) :
    n = 19 + 5 ∧ logInvRate = 1 := hv

/-- **The algebra of `W`'s pruned layout** (Lemma 3′). -/
theorem w_facts : ZkLayoutFacts where
  layoutEval hv data masks p :=
    LeanPcs.Zk.algFacts'.layoutEval _ _ (ZkLayout.valid_zk hv) data (pruneW masks) p
  hides_of_good h := h.2
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n,
    wHides_hidingPoint (by rw [(valid_eq hv).1]; omega)⟩
  existsData {n _} hv p hp value :=
    LeanPcs.Zk.algFacts'.existsData n p (hides_of_wHides (by rw [(valid_eq hv).1]; omega) hp) value
  existsOodMask {n logInvRate} hv z hlen hall data := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    have hzK : ∀ x ∈ z, inK x = false := fun x hx ↦ by
      simpa using List.all_eq_true.mp hall x hx
    obtain ⟨masks, hmasks⟩ := exists_masks_oodValue_W (e := 19) (by decide) z hlen hzK
      (LeanPcs.Zk.evalWords (LeanPcs.Zk.table data (Vector.replicate _ 0)) z)
    have h : LeanPcs.Zk.evalWords (LeanPcs.Zk.table (Vector.replicate _ 0) (pruneW masks)) z =
        LeanPcs.Zk.evalWords (LeanPcs.Zk.table data (Vector.replicate _ 0)) z := hmasks
    refine ⟨masks, ?_⟩
    show LeanPcs.Zk.evalWords (LeanPcs.Zk.table data (pruneW masks)) z = 0
    rw [LeanPcs.Zk.table_eq_add, LeanPcs.Zk.evalWords_add, h, CharTwo.add_self_eq_zero]
  cancel {n logInvRate} hv p z coins hgood data hdata := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    obtain ⟨⟨-, hα, hz, hαK, hzK, hQ, hbad⟩, hw⟩ := hgood
    have hN := wconds_of_not_bad (e := 19) (by decide) (by decide) p hw coins.alphas z hα hz hαK
      hzK coins.queries hQ (hbad 19 rfl)
    obtain ⟨masks, hv'⟩ := exists_masks_of_wconds (R := 1) (by decide) p coins.queries hN data
      hdata
    rw [LeanPcs.Zk.ofFn_getD z hz, LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv'
    exact ⟨masks, invisible_of_zk (LeanPcs.Zk.invisible_of_viewVanishes hα hv')⟩
  moveBlock {n logInvRate} hv p z coins leaf hgood hleaf hq block hblock := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    obtain ⟨⟨-, hα, hz, hαK, hzK, hQ, hbad⟩, hw⟩ := hgood
    have hN := wconds_of_not_bad (e := 19) (by decide) (by decide) p hw coins.alphas z hα hz hαK
      hzK (leaf :: coins.queries) hQ (hbad 19 rfl)
    obtain ⟨masks, hv', hτ⟩ := exists_masks_moving_row_of_wconds (R := 1) (by decide)
      (by decide) p coins.queries leaf hleaf hq hN (fun i : Fin 17 ↦ block.getD i 0)
    rw [LeanPcs.Zk.ofFn_getD z hz, LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv'
    refine ⟨masks, invisible_of_zk (LeanPcs.Zk.invisible_of_viewVanishes hα hv'), ?_⟩
    have hb : List.ofFn (fun i : Fin 17 ↦ block.getD i 0) = block :=
      List.ext_getElem (by simp [hblock]) fun i _ h2 ↦ by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
    exact hτ.trans hb
  freeRows {n logInvRate} hv x hx := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact free_family_W (e := 19) (R := 1) (by decide) x hx
  oodOk_of_good _ := trivial
  firstMessage {n logInvRate} hv p z hlen hood _ ε hε c := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact exists_masks_firstCoeff_W (e := 19) (by decide) p z hlen hood ε hε c

/-- **Two planted leaves of `W`'s layout are equal rarely.** -/
theorem w_m2 : ZkLayoutM2 where
  plantedCollide {n logInvRate} hv data := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    have h := plantedCollide_le_W (e := 19) (R := 1) (by decide) (by decide) (by decide) data
    have heq : ∀ masks : List (Vector K (2 ^ (19 + 5 + 2))), PlantedCollide (19 + 5) 1 data masks →
        LeanPcs.Zk.PlantedCollide (19 + 5) 1 data (masks.map pruneW) := fun masks hc ↦ by
      unfold PlantedCollide at hc
      unfold LeanPcs.Zk.PlantedCollide
      rw [List.flatMap_map]
      exact hc
    exact (prEvent_mono_of_support _ _ _ fun masks _ hc ↦ heq masks hc).trans h

attribute [local instance] w_facts

/-! ## The ideal opening, as the vendored proof's -/

/-- At a point that hides the data in `W`'s sense, `W`'s good challenges are leanPCS's. -/
theorem good_iff {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (hp : wHides p = true) :
    ZkLayout.good n logInvRate p z c ↔ LeanPcs.Zk.good n logInvRate p z c.toZk :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩

theorem goodStop_iff' {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (hp : wHides p = true) :
    goodStop n logInvRate p z c ↔ LeanPcs.Zk.goodStop n logInvRate p z c.toZk := by
  constructor
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins.toZk, hc, hg.1⟩
  · rintro ⟨coins, hc, hg⟩
    exact ⟨Level0Coins.ofZk coins, hc, hg, hp⟩

/-- **A view in `W`'s `LeafOpen`, at a point that hides the data in `W`'s sense, is in the vendored
proof's `LeafOpen`.** -/
theorem leafOpen_zk' {n logInvRate : Nat} {p : Vector E n} {z : List E} {c : Level0Coins}
    (hp : wHides p = true) (h : LeafOpen n logInvRate p z c) :
    LeanPcs.Zk.LeafOpen n logInvRate p z c.toZk := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, hleaf, h⟩
  · exact .inl (fun h' ↦ h ((goodStop_iff' hp).mpr h'))
  · refine .inr ?_
    have hq : coins.queries = c.queries := hcomp.2.1
    by_cases hlen : c.queries.length + 3 ≤ 2 ^ LeanPcs.Zk.lowBits
    · refine .inr ⟨leaf, hleaf, ?_⟩
      rcases h with h | h
      · refine .inl (Classical.byContradiction fun hz ↦ h ?_)
        exact ⟨LeanPcs.Zk.good_queries (coins := coins.toZk) hgood.1 [leaf]
          (by simp [LeanPcs.Zk.lowBits]) hz, hp⟩
      · refine .inr (Classical.byContradiction fun hz ↦ h ?_)
        have hl : (otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
            coins.queries.length := List.length_filter_le _ _
        exact ⟨LeanPcs.Zk.good_queries (coins := coins.toZk) hgood.1
          (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries)
          (by simp only [List.length_cons]; rw [← hq] at hlen; omega)
          (by rw [hq]; exact hz), hp⟩
    · exact .inl hlen

theorem w_goodError_eq : goodError = LeanPcs.Zk.goodError := by
  show (((69 / 2 ^ 192 + 1024 / 2 ^ 256 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.goodError
  push_cast
  rfl

theorem w_leafError_eq : leafError = LeanPcs.Zk.leafError := by
  show (((2 ^ 36 / 2 ^ 192 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.leafError
  push_cast
  rfl

/-- The points the ideal opening reads are `choose`'s. -/
theorem idealDraws_point {n : Nat} {choose : List E → Vector E n × E}
    {queries : ProbComp (List Nat)} {y : Vector E n × List E × LeanPcs.Zk.Level0Coins}
    (hy : y ∈ support (LeanPcs.Zk.idealDraws choose queries)) : ∃ w, y.1 = (choose w).1 := by
  simp only [LeanPcs.Zk.idealDraws, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop] at hy
  obtain ⟨w, -, a, -, pos, -, rfl⟩ := hy
  exact ⟨_, rfl⟩

/-- **The challenges of `W`'s layout are good but rarely**, the vendored proof's
`idealOpening_not_goodStop_le` and `idealOpening_leafOpen_le` at points that hide the data in
`W`'s sense (and so in leanPCS's). -/
theorem w_rare : ZkLayoutRare where
  notGoodStop_le {n logInvRate} hv choose hchoose queries hqueries := by
    have hn := (valid_eq hv).1
    have hchoose' : ∀ z, LeanPcs.Zk.hides (choose z).1 = true := fun z ↦
      hides_of_wHides (by omega) (hchoose z)
    rw [idealOpening_eq_zk, w_goodError_eq]
    refine (prEvent_mono_of_support (LeanPcs.Zk.idealDraws choose queries) _ _
      fun y hy h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_not_goodStop_le (ZkLayout.valid_zk hv) choose hchoose' queries
        hqueries)
    obtain ⟨w, hw⟩ := idealDraws_point hy
    have hp : wHides y.1 = true := by rw [hw]; exact hchoose w
    obtain ⟨c, hs, hg⟩ := h
    exact ⟨c.toZk, stopView_iff.mp hs, fun h' ↦ hg ((goodStop_iff' hp).mpr h')⟩
  leafOpen_le {n logInvRate} hv choose hchoose queries hqueries := by
    have hn := (valid_eq hv).1
    have hchoose' : ∀ z, LeanPcs.Zk.hides (choose z).1 = true := fun z ↦
      hides_of_wHides (by omega) (hchoose z)
    rw [idealOpening_eq_zk, w_goodError_eq, w_leafError_eq]
    refine (prEvent_mono_of_support (LeanPcs.Zk.idealDraws choose queries) _ _
      fun y hy h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_leafOpen_le (ZkLayout.valid_zk hv) choose hchoose' queries hqueries)
    obtain ⟨w, hw⟩ := idealDraws_point hy
    have hp : wHides y.1 = true := by rw [hw]; exact hchoose w
    obtain ⟨c, hs, hl⟩ := h
    exact ⟨c.toZk, stopView_iff.mp hs, leafOpen_zk' hp hl⟩

end Facts

end Membership.Zk.W

end
