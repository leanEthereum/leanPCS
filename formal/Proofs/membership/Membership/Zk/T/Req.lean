module

public import Membership.Zk.T.M2

/-!
# `tZkLayout` is `T`'s deployed layout, with leanPCS's facts (Lemma 6′)

* `t_facts`: the algebra of `T`'s pruned layout (`ZkLayoutFacts`), from `Facts.lean`.
* `t_rare`: `T`'s good challenges are leanPCS's at the shuffled point (`tShuffleN`): the ideal
  opening misses them with leanPCS's bounds.
* `t_isTLayout`: `tZkLayout` is `IsTLayout` (`PcsUse.Zk.Layouts`): its table is
  `Spec.Membership.tTable` of the data (`tDataOf`) and of masks read at their positions
  (`tMaskWords`), its point `tEmbedPoint`.
* `t_layoutReq : TLayoutReq`.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanPcs Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol
  LeanPcs.Protocol.Whir LeanPcs.Field LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk.Masked Membership.Zk.W Spec.Membership
open LeanPcs.Zk (Level0Coins idealDraws otherRows)
open OracleComp OracleSpec
open scoped ENNReal

section Req

/-! ## The algebra -/

/-- **The algebra of `T`'s pruned layout** (Lemma 6′). -/
instance t_facts : ZkLayoutFacts tZkLayout where
  layoutEval {n logInvRate} hv data masks p := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    dsimp only [tZkLayout]
    exact t_layoutEval data masks p
  hides_of_good h := h.2
  existsHiding {n _} hv := ⟨LeanPcs.Zk.hidingPoint n,
    wHides_hidingPoint (by rw [(valid_eq hv).1]; omega)⟩
  existsData {n logInvRate} hv p hp value := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    dsimp only [tZkLayout] at hp ⊢
    exact t_existsData p hp value
  cancel {n logInvRate} hv p coins hgood data hdata := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_cancel p coins hgood data hdata
  moveBlock {n logInvRate} hv p coins leaf hgood hleaf hq block hblock := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_moveBlock p coins leaf hgood hleaf hq block hblock
  freeRows {n logInvRate} hv x hx := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_freeRows x hx
  firstMessage {n logInvRate} hv p hp c := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    exact t_firstMessage p hp c

/-! ## The ideal opening at the shuffled point -/

/-- The shuffle keeps the first six coordinates. -/
theorem take_tShuffleN (p : Vector E (20 + 6)) :
    (tShuffleN p).toList.take 6 = p.toList.take 6 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 6 := by simpa using h1
  simp only [List.getElem_take, tShuffleN, Vector.toList_ofFn, List.getElem_ofFn]
  rw [ite_eq_left (by omega), List.getD_eq_getElem _ _ (by simp; omega)]

/-- **A point that hides the data in `W`'s sense hides it in leanPCS's once shuffled.** -/
theorem hides_tShuffleN {p : Vector E (20 + 6)} (h : wHides p = true) :
    Spec.LeanPcs.Zk.hides (tShuffleN p) = true := by
  have h1 : 2 ≤ ((p.toList.take 6).filter fun x ↦ !inK x).length := by
    simp only [wHides, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  rw [← take_tShuffleN] at h1
  simp only [Spec.LeanPcs.Zk.hides, decide_eq_true_eq]
  refine le_trans h1 (List.Sublist.length_le (List.Sublist.filter _ ?_))
  exact List.take_sublist_take_left (by omega)

/-! ## The bad challenges -/

/-- **At a point that hides the data in `W`'s sense, `T`'s challenges complete to good ones exactly when leanPCS's
do at the shuffled point.** -/
theorem goodStop_iffT {n logInvRate : Nat} {p : Vector E n} {c : Level0Coins} (hp : wHides p = true) :
    goodStop tZkLayout n logInvRate p c ↔ LeanPcs.Zk.goodStop n logInvRate (tShuffleN p) c := by
  constructor
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins, hc, hg.1⟩
  · rintro ⟨coins, hc, hg⟩
    exact ⟨coins, hc, hg, hp⟩

/-- **A view in `T`'s `LeafOpen`**, at such a point, is in leanPCS's `LeafOpen` at the shuffled point. -/
theorem leafOpen_zkT {n logInvRate : Nat} {p : Vector E n} {c : Level0Coins} (hp : wHides p = true)
    (h : LeafOpen tZkLayout n logInvRate p c) : LeanPcs.Zk.LeafOpen n logInvRate (tShuffleN p) c := by
  rcases h with h | ⟨coins, hcomp, hgood, leaf, hleaf, h⟩
  · exact .inl (fun h' ↦ h ((goodStop_iffT hp).mpr h'))
  · refine .inr fun hlen ↦ ?_
    have hq : coins.queries = c.queries := hcomp.1
    have hl : (otherRows (n - 4 + logInvRate) leaf coins.queries).length ≤
        coins.queries.length := List.length_filter_le _ _
    exact h ⟨LeanPcs.Zk.good_queries (coins := coins) hgood.1
      (leaf :: otherRows (n - 4 + logInvRate) leaf coins.queries)
      (by simp only [List.length_cons]; rw [← hq] at hlen; omega), hp⟩

theorem t_goodError_eq : goodError tZkLayout = LeanPcs.Zk.goodError := by
  show (((15 / 2 ^ 192 : ℚ)) : ℝ) = _
  unfold LeanPcs.Zk.goodError
  push_cast
  rfl

/-- **The challenges of `T`'s layout are good but rarely**: leanPCS's `idealOpening_not_goodStop_le` and
`idealOpening_leafOpen_le` at the shuffled points (which hide the data in leanPCS's sense, `hides_tShuffleN`). -/
instance t_rare : ZkLayoutRare tZkLayout where
  notGoodStop_le {n logInvRate} hv p hp queries hqueries := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    rw [t_goodError_eq]
    refine (prEvent_mono_of_support (idealDraws queries) _ _ fun c _ h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_not_goodStop_le (tZkLayout.valid_zk hv) (tShuffleN p) (hides_tShuffleN hp)
        queries hqueries)
    obtain ⟨c', hs, hg⟩ := h
    exact ⟨c', hs, fun h' ↦ hg ((goodStop_iffT hp).mpr h')⟩
  leafOpen_le {n logInvRate} hv p hp queries hqueries := by
    obtain ⟨rfl, rfl⟩ := valid_eq hv
    rw [t_goodError_eq]
    refine (prEvent_mono_of_support (idealDraws queries) _ _ fun c _ h ↦ ?_).trans
      (LeanPcs.Zk.idealOpening_leafOpen_le (tZkLayout.valid_zk hv) (tShuffleN p) (hides_tShuffleN hp)
        queries hqueries)
    obtain ⟨c', hs, hl⟩ := h
    exact ⟨c', hs, leafOpen_zkT hp hl⟩

/-! ## `T`'s deployed layout -/

/-- **`T`'s table is `tTable`** of the data and of the masks read at their positions. -/
theorem t_table (data : Vector K tDataLen) (masks : Vector K (2 ^ (tDataVars + 2))) :
    (tTab (n := tDataVars) data masks).toArray =
      tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray) := by
  have hs : (tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray)).size =
      2 ^ (tDataVars + 2) := by simp [tTable]; rfl
  apply Array.ext (by rw [hs]; simp)
  intro i h1 h2
  simp only [tTab, Vector.toArray_ofFn, Array.getElem_ofFn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]

/-- **`T`'s point is `tEmbedPoint`**, which has `28` coordinates at `T`'s size. -/
theorem t_point (p : Vector E tDataVars) : (tPt p).toList = tEmbedPoint p.toList := by
  have hl : p.toList.length = 26 := by rw [Vector.length_toList]; rfl
  have hlen : (tEmbedPoint p.toList).length = 28 := by
    simp [tEmbedPoint, kernelBits_t, hl]
  apply List.ext_getElem (by rw [hlen]; simp; rfl)
  intro i h1 h2
  simp only [tPt, Vector.toList_ofFn, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2]

/-- **`tZkLayout` is `T`'s deployed layout.** -/
theorem t_isTLayout : IsTLayout tZkLayout where
  valid _ _ := Iff.rfl
  dataLen := rfl
  table data masks := t_table data masks
  point p := t_point p

/-- **`T`'s bad challenges' bound**: leanPCS's, `15 / 2^192`, below `2^-188`. -/
theorem t_errors : MembershipErrors tZkLayout := by
  show (15 / 2 ^ 192 : ℚ) ≤ 1 / 2 ^ 188
  norm_num

/-- **What `T`'s layout must satisfy holds** (Lemma 6′): `tZkLayout` is `T`'s deployed layout,
with the facts of leanPCS's zero-knowledge proof and the bounds. -/
theorem t_layoutReq : TLayoutReq tZkLayout :=
  ⟨t_isTLayout, t_facts, t_m2, t_rare, t_errors⟩

end Req

end Membership.Zk.T

end
