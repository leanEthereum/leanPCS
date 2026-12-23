module

public import Membership.Zk.T.Instance

/-!
# The algebra of `T`'s pruned layout (Lemma 6′)

`ZkLayoutFacts` for `tZkLayout`, from `T`'s cells (`Cells.lean`), its conditions outside leanPCS's
bad challenges (`Conds.lean`), its constructions (`Cancel.lean`) and the masks that realize them
(`Table.lean`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk LeanPcs.ZkAlg LeanPcs.Zk.Masked Membership.Zk.W Spec.Membership

section Facts

attribute [local instance] tZkLayout

/-- `T`'s data point as a function. -/
def qOf (p : Vector E (20 + 6)) : Fin (20 + 6) → E := fun k ↦ p.toList.getD k 0

/-- **`T`'s point is `tPointFn`** at `T`'s slot constants. -/
theorem tPt_toList (p : Vector E (20 + 6)) :
    (tPt p).toList = List.ofFn (tPointFn (d := 20) c₁T c₂T (qOf p)) := by
  have hl : p.toList.length = 26 := by simp
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 28 := by simpa using h1
  simp only [tPt, Vector.toList_ofFn, List.getElem_ofFn, tEmbedPoint, kernelBits_t, tPointFn, qOf]
  rcases lt_or_ge i 20 with h | h
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left, hl]
    rw [Vector.getElem?_eq_getElem (by omega)]; rfl
  · rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ 23 ≤ i by omega) with rfl | rfl | rfl | h'
    · simp [List.getD_eq_getElem?_getD, hl, c₁T]
    · simp [List.getD_eq_getElem?_getD, hl, c₂T]
    · simp [List.getD_eq_getElem?_getD, hl]
    · simp only [show ¬ i < 20 by omega, show ¬ i = 20 by omega, show ¬ i = 20 + 1 by omega,
        show ¬ i = 20 + 2 by omega, ↓reduceDIte, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hl]; omega)]
      simp only [List.length_append, List.length_take, hl, List.length_cons, List.length_nil,
        List.getElem?_take, List.getElem?_drop]
      have : i - (min 20 26 + (2 + 1)) < 25 - 20 := by omega
      simp only [this, ↓reduceIte]
      congr 2
      omega

/-- `T`'s table by cells. -/
theorem cells_tTab (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (x : Fin (20 + 1) → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (tTab (n := 20 + 1 + 5) data masks) x h u =
      tCells (tD (tDataOf data.toArray)) (tS masks.toArray) (tA masks.toArray) x h u := by
  rw [cell_tTab, tWord_eq]

/-- **The claim reads the data alone**: `T`'s table at its point is the data's lanes `a = 0`. -/
theorem eval_tTab_point (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (p : Vector E (20 + 6)) :
    Masked.evalWords (tTab (n := 20 + 1 + 5) data masks) (tPt p).toList =
      ∑ u : Fin 6 → Bool, cubeEq (fun b ↦ tPointFn (d := 20) c₁T c₂T (qOf p) (laneC b)) u *
        (if u 0 = false then dsAt (tD (tDataOf data.toArray)) (fun _ _ _ _ ↦ 0) u
          (tPointFn (d := 20) c₁T c₂T (qOf p)) else 0) := by
  rw [tPt_toList]
  show multilinearEval _ _ = _
  rw [multilinearEval_toList, tableEval_tCells _ _ _ _ (cells_tTab data masks), tPointFn_d,
    tPointFn_hC, eKap_limb]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  cases hu : u 0
  · simp [dsAt, dsPart, hu]
  · have : cubeEq (fun b ↦ tPointFn (d := 20) c₁T c₂T (qOf p) (laneC b)) u = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hu, tPointFn_laneC_zero])
    simp [this]

end Facts

end Membership.Zk.T

end
