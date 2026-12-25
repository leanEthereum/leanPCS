module

public import Membership.Zk.T.Table

/-!
# `T`'s pruned layout as a masked layout

`tZkLayout`: `T`'s layout (`Spec.Membership.tTable`) as a `ZkLayout`: data of `tDataLen` words, the
table `tTable` of the data and of masks read at their positions (`tTab`), the point
`tEmbedPoint`, the points that hide the data in `W`'s sense, the good challenges leanPCS's at the
shuffled point (`tShuffleN`) with the out-of-domain point reading the `κ`-masks.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk.Masked Membership.Zk.W Spec.Membership
open LeanPcs.Zk (evalWords)
open OracleComp OracleSpec
open scoped ENNReal

/-- `T`'s data point shuffled for leanPCS's statements, at any size: the first `n − 6`
coordinates, the last, then the five before it. -/
def tShuffleN {n : ℕ} (p : Vector E n) : Vector E n :=
  Vector.ofFn fun i ↦ if i.val < n - 6 then p.toList.getD i 0
    else if i.val = n - 6 then p.toList.getD (n - 1) 0 else p.toList.getD (i.val - 1) 0

/-- At `T`'s size, the shuffle is `tShuffle`. -/
theorem tShuffleN_eq (p : Vector E (20 + 6)) : tShuffleN p = tShuffle (d := 20) p := by
  refine Vector.ext fun i hi ↦ ?_
  simp only [tShuffleN, tShuffle, Vector.getElem_ofFn]
  have h1 : (20 + 6 : ℕ) - 6 = 20 := rfl
  rw [h1]
  split_ifs with ha hb
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [List.getD_eq_getElem _ _ (by simp)]; simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp

/-- `T`'s point at any size: `tEmbedPoint`, read to `n + 2` coordinates. -/
def tPt {n : ℕ} (p : Vector E n) : Vector E (n + 2) :=
  Vector.ofFn fun i ↦ (tEmbedPoint p.toList).getD i.val 0

/-- **`T`'s pruned layout as a masked layout.** -/
@[instance_reducible]
noncomputable def tZkLayout : ZkLayout where
  Valid n logInvRate := n = tDataVars ∧ logInvRate = Spec.Frame.logInvRate
  decValid _ _ := inferInstance
  valid_zk h := by
    obtain ⟨rfl, rfl⟩ := h
    decide
  dataLen _ := tDataLen
  table data masks := tTab data masks
  table_add data data' masks masks' := tTab_add data data' masks masks'
  point := tPt
  hides := wHides
  value {n} data p := evalWords (tTab (n := n) data (Vector.replicate _ 0)) (tPt p).toList
  rowBlock := tBlock
  oodOk z := eKap (z.getD 20 0) (z.getD 21 0) ≠ 0
  good n logInvRate p z c := LeanPcs.Zk.good n logInvRate (tShuffleN p) z c ∧
    wHides p = true ∧ eKap (z.getD 20 0) (z.getD 21 0) ≠ 0
  goodError := 69 / 2 ^ 192 + 1024 / 2 ^ 256 + 2 / 2 ^ 192
  leafError := 2 ^ 36 / 2 ^ 192
  goodError_nonneg := by positivity
  leafError_nonneg := by positivity

end Membership.Zk.T

end
