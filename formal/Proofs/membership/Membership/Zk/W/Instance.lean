module

public import Membership.Zk.W.M2

/-!
# `W`'s pruned layout is a masked layout with leanPCS's facts (Lemma 3′)

`wZkLayout`: `W`'s layout (`Spec.Membership.wTable`, `docs/membership.md` §6.4) as a `ZkLayout`:
the data of `2^24` words in leanPCS's zero-knowledge layout of `2^26` words (`Spec.LeanPcs.Zk.table`,
`Spec.LeanPcs.Zk.point`), its masks pruned to the words `W` masks (`pruneW`). Its points hide the data in
`W`'s sense (`wHides`), its good challenges are leanPCS's at such points, and its bounds leanPCS's.

* `w_facts`, `w_m2`, `w_rare`: the facts of the proof (`ZkLayoutFacts`, `ZkLayoutM2`,
  `ZkLayoutRare`), from the pruned constructions of `Cancel.lean`, `Extra.lean`, `M2.lean` and the
  bounds on leanPCS's bad challenges (`LeanPcs.Zk`).

`Deployed.lean` shows it is `W`'s deployed layout (`w_isWLayout`, `w_layoutReq`).
-/

@[expose] public section

namespace Membership.Zk.W

open LeanPcs Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanPcs.Protocol.Whir
  LeanVM.Protocol LeanVM.Protocol.Whir
  LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked
open LeanPcs.Zk (Level0Coins addWords evalWords otherRows)
open OracleComp OracleSpec
open scoped ENNReal

/-- **`W`'s pruned layout as a masked layout**: the shape `2^24` data words at leanPCS's rate;
the table `Spec.LeanPcs.Zk.table` of the data and `W`'s pruned masks; leanPCS's point; the points that
hide the data in `W`'s sense; the good challenges leanPCS's at such points, with leanPCS's bounds. -/
@[instance_reducible]
noncomputable def wZkLayout : ZkLayout where
  Valid n logInvRate := n = wDataVars ∧ logInvRate = Spec.Frame.logInvRate
  decValid _ _ := inferInstance
  valid_zk h := by
    obtain ⟨rfl, rfl⟩ := h
    decide
  dataLen n := 2 ^ n
  table data masks := Spec.LeanPcs.Zk.table data (pruneW masks)
  table_add data data' masks masks' := by
    rw [show pruneW (addWords masks masks') = LeanPcs.Zk.addWords (pruneW masks) (pruneW masks')
      from pruneW_add masks masks']
    exact LeanPcs.Zk.table_add data data' (pruneW masks) (pruneW masks')
  point := Spec.LeanPcs.Zk.point
  hides := wHides
  value data p := evalWords data p.toList
  rowBlock := wBlock
  good n logInvRate p c := LeanPcs.Zk.good n logInvRate p c ∧ wHides p = true
  goodError := 15 / 2 ^ 192
  goodError_nonneg := by positivity

section Facts

/-- An admitted shape is `W`'s: `2^(19 + 5)` data words. -/
theorem valid_eq {n logInvRate : Nat} (hv : wZkLayout.Valid n logInvRate) :
    n = 19 + 5 ∧ logInvRate = 1 := hv

/-- **The algebra of `W`'s pruned layout** (Lemma 3′). -/
instance w_facts : ZkLayoutFacts wZkLayout where
  layoutEval hv data masks p :=
    LeanPcs.Zk.algFacts'.layoutEval _ _ (wZkLayout.valid_zk hv) data (pruneW masks) p
  hides_of_good h := h.2
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n,
    wHides_hidingPoint (by rw [(valid_eq hv).1]; omega)⟩
  existsData {n _} hv p hp value :=
    LeanPcs.Zk.algFacts'.existsData n p (hides_of_wHides (by rw [(valid_eq hv).1]; omega) hp) value
  cancel {n logInvRate} hv p coins hgood data hdata := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    obtain ⟨⟨-, hα, hαK, hQ, hbad⟩, hw⟩ := hgood
    have hN := wconds_of_not_bad (e := 19) (by decide) (by decide) p hw coins.alphas hα hαK
      coins.queries hQ (hbad 19 rfl)
    obtain ⟨masks, hv'⟩ := exists_masks_of_wconds (R := 1) (by decide) p coins.queries hN data
      hdata
    rw [LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv'
    exact ⟨masks, LeanPcs.Zk.invisible_of_viewVanishes hα hv'⟩
  moveBlock {n logInvRate} hv p coins leaf hgood hleaf hq block hblock := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    obtain ⟨⟨-, hα, hαK, hQ, hbad⟩, hw⟩ := hgood
    have hN := wconds_of_not_bad (e := 19) (by decide) (by decide) p hw coins.alphas hα hαK
      (leaf :: coins.queries) hQ (hbad 19 rfl)
    obtain ⟨masks, hv', hτ⟩ := exists_masks_moving_row_of_wconds (R := 1) (by decide)
      (by decide) p coins.queries leaf hleaf hq hN (fun i : Fin 17 ↦ block.getD i 0)
    rw [LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv'
    refine ⟨masks, LeanPcs.Zk.invisible_of_viewVanishes hα hv', ?_⟩
    have hb : List.ofFn (fun i : Fin 17 ↦ block.getD i 0) = block :=
      List.ext_getElem (by simp [hblock]) fun i _ h2 ↦ by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
    exact hτ.trans hb
  freeRows {n logInvRate} hv x hx := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact free_family_W (e := 19) (R := 1) (by decide) x hx
  firstMessage {n logInvRate} hv p hp c := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact exists_masks_firstCoeff_W (e := 19) (by decide) p hp c

/-- **Two planted leaves of `W`'s layout are equal rarely.** -/
instance w_m2 : ZkLayoutM2 wZkLayout where
  plantedCollide {n logInvRate} hv data := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    have h := plantedCollide_le_W (e := 19) (R := 1) (by decide) (by decide) (by decide) data
    have heq : ∀ masks : Vector K (2 ^ (19 + 5 + 2)), PlantedCollide wZkLayout (19 + 5) 1 data masks →
        LeanPcs.Zk.PlantedCollide (19 + 5) 1 data (pruneW masks) := fun masks hc ↦ hc
    exact (prEvent_mono_of_support _ _ _ fun masks _ hc ↦ heq masks hc).trans h

/-! ## The ideal opening, as leanPCS's -/

theorem goodStop_iff' {n logInvRate : Nat} {p : Vector E n} {c : Level0Coins} (hp : wHides p = true) :
    goodStop wZkLayout n logInvRate p c ↔ LeanPcs.Zk.goodStop n logInvRate p c := by
  constructor
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins, hc, hg.1⟩
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins, hc, hg, hp⟩

/-- **A view in `W`'s `LeafOpen`, at a point that hides the data in `W`'s sense, is in leanPCS's
`LeafOpen`.** -/
theorem leafOpen_zk' {n logInvRate : Nat} {p : Vector E n} {c : Level0Coins}
    (hp : wHides p = true) (h : LeafOpen wZkLayout n logInvRate p c) :
    LeanPcs.Zk.LeafOpen n logInvRate p c := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, hleaf, h⟩
  · exact .inl (fun h' ↦ h ((goodStop_iff' hp).mpr h'))
  · refine .inr fun hlen ↦ ?_
    have hq : coins.queries = c.queries := hcomp.1
    have hl : (otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
        coins.queries.length := List.length_filter_le _ _
    exact h ⟨LeanPcs.Zk.good_queries (coins := coins) hgood.1
      (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries)
      (by simp only [List.length_cons]; rw [← hq] at hlen; omega), hp⟩

theorem w_goodError_eq : goodError wZkLayout = LeanPcs.Zk.goodError := by
  show (((15 / 2 ^ 192 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.goodError
  push_cast
  rfl

/-- **The challenges of `W`'s layout are good but rarely**, leanPCS's
`idealOpening_not_goodStop_le` and `idealOpening_leafOpen_le` at points that hide the data in
`W`'s sense (and so in leanPCS's). -/
instance w_rare : ZkLayoutRare wZkLayout where
  notGoodStop_le {n logInvRate} hv p hp queries hqueries := by
    have hn := (valid_eq hv).1
    rw [w_goodError_eq]
    refine (prEvent_mono_of_support (LeanPcs.Zk.idealDraws queries) _ _ fun c _ h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_not_goodStop_le (wZkLayout.valid_zk hv) p (hides_of_wHides (by omega) hp) queries
        hqueries)
    obtain ⟨c', hs, hg⟩ := h
    exact ⟨c', hs, fun h' ↦ hg ((goodStop_iff' hp).mpr h')⟩
  leafOpen_le {n logInvRate} hv p hp queries hqueries := by
    have hn := (valid_eq hv).1
    rw [w_goodError_eq]
    refine (prEvent_mono_of_support (LeanPcs.Zk.idealDraws queries) _ _ fun c _ h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_leafOpen_le (wZkLayout.valid_zk hv) p (hides_of_wHides (by omega) hp) queries
        hqueries)
    obtain ⟨c', hs, hl⟩ := h
    exact ⟨c', hs, leafOpen_zk' hp hl⟩

end Facts

end Membership.Zk.W

end
