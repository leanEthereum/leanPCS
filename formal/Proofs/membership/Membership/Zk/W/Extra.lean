module

public import Membership.Zk.W.Conds
public import PcsUse.Zk.Layouts
public import Membership.Zk.W.Basic
public import LeanPcs.Zk.Masked.AlgInterface
import LeanPcs.Field
import LeanPcs.Zk.FirstMessage
import LeanVM.Protocol.EndToEnd.Complete.Gkr
import LeanPcs.Zk.Alg.Lines
import LeanPcs.Zk.Alg.Cancel
public import LeanPcs.Protocol.Compile.Prover

/-!
# `W`'s masks set the first round message

As `FirstMessage.lean` (`exists_masks_firstCoeff`), with the masks on the half `h = 1` of a partner lane of a group
of `D`, which `W`'s pruned layout masks densely (`wSupp`): at a point that hides the data in `W`'s sense, masks alone
give the first round message of level `0` any coefficient of `X²` (`exists_masks_firstCoeff_W`), on the partner lane
of group `0` (no coordinate of the point is `1`).
-/

@[expose] public section

namespace Membership.Zk.W

open LeanPcs Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol LeanVM.Protocol.EndToEnd
open LeanPcs.Protocol.Whir LeanPcs.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete LeanPcs LeanPcs.Zk
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete
open Spec.LeanPcs.Zk LeanPcs.ZkAlg
open LeanVM.Prover (prodRound basisTableA stackTableA)

variable {e : ℕ}

/-- **`W`'s masks set the first round message's coefficient of `X²`**, for data of `2^(e+5)` words at a point that
hides the data in `W`'s sense: masks `A` on the half `h = 1` of a partner lane of a group of `D`, at which `eq` of the
point's group coordinates is not zero: group `0`, since no coordinate of the point is `1`. -/
theorem exists_masks_firstCoeff_W (he : 6 ≤ e) (p : Vector E (e + 5)) (hp : wHides p = true) (c : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (prodRound (level0Fold (point p).toList (table (Vector.replicate _ 0) (pruneW ρ)) [])).getD 2 0 = c := by
  set v : Fin 5 → Bool := fun _ ↦ false with hv
  have hvD : inD v = true := by simp [hv, inD, gD, bitsToNat]
  have hD : cubeEq (pB (dataFn p)) v ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ ↦ by
    have h1 : p.toList.getD (e + b.val) 0 ≠ 1 := ne_one_of_wHides hp (List.getD_mem (by simp))
    simpa [hv, pB, dataFn] using sub_ne_zero.2 (Ne.symm h1)
  generalize hDdef : cubeEq (pB (dataFn p)) v = D at hD
  obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK p (hides_of_wHides (by omega) hp)
  obtain ⟨A, hA⟩ := mleK_surjective_of_two (pLo (dataFn p)) hb h₁ h₂ (c / D)
  have hA' : mleK A (pLo (dataFn p)) = c / D := hA
  set u₁ : Fin 6 → Bool := Fin.cons true v with hu₁
  have hM : ∀ x h u, ¬ (h = true ∧ u 0 = false) → wSupp x h u = false →
      (if h = true ∧ u = u₁ then A x else 0) = 0 := by
    intro x h u _ hs
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1
      simp [wSupp, hu₁, hvD] at hs
    · rfl
  obtain ⟨ρ, hρ⟩ := exists_masks_W (e := e) (fun x h u ↦ if h = true ∧ u = u₁ then A x else 0) hM
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x h u =
      if h = true ∧ u = u₁ then A x else 0 := fun x h u ↦ by
    rw [cell_table]
    by_cases h1 : h = true ∧ u 0 = false
    · have hne : u ≠ u₁ := fun he ↦ by
        have := congrFun he 0
        simp [hu₁, h1.2] at this
      simp only [h1, and_self, ↓reduceIte, hne, and_false]
      exact dcell_replicate_zero x _
    · simp only [h1, ↓reduceIte]
      exact hρ x h u h1
  have hn : 6 ≤ e + 7 := by omega
  set t := table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ) with ht
  refine ⟨ρ, ?_⟩
  rw [toList_point]
  show (prodRound (basisTableA (e + 7) [1] [.ood (List.ofFn (pointFn p)) 0],
    stackTableA (e + 7) t.toArray)).getD 2 0 = c
  refine getD_two_prodRound _ _ ?_ c fun X ↦ ?_
  · rw [← Array.length_toList, ← Array.length_toList, toList_basisTableA_ood,
      toList_stackTableA_toArray, weight₀, basisTable, length_tableOf, stack₀, length_stackTable]
  · rw [toList_basisTableA_ood, toList_stackTableA_toArray, dot_foldPairs_weight₀ hn]
    have h0 : (whirPt (pointFn p)).getD 0 0 = 0 := (whirPt_getD hn (pointFn p) 0).trans
      ((congrArg (pointFn p) (Fin.ext (show e + 7 - 6 + 0 = e + 1 + 0 by omega))).trans
        (pointFn_laneC_zero p))
    have hline : multilinearEval (stack₀ t) (X :: (whirPt (pointFn p)).drop 1) =
        tableEval t (linePoint (fun _ ↦ X) (pointFn p) 1) := by
      rw [eval_eq_multilinearEval_stack hn, whirPt_linePoint hn _ (pointFn p) (by norm_num : 1 ≤ 6)]
      rfl
    have hlo : (fun b ↦ linePoint (fun _ ↦ X) (pointFn p) 1 (lo b)) = pLo (dataFn p) :=
      funext fun b ↦ (linePoint_one_of_ne X (pointFn p) (lo b)
        (by have := b.isLt; show b.val ≠ e + 1; omega)).trans (pointFn_lo p b)
    have hB : (αB fun b ↦ pointFn p (laneC b)) = pB (dataFn p) :=
      funext fun b ↦ pointFn_laneC_succ p b
    simp only [List.map_cons, List.map_nil, dot_cons, dot_nil_left, add_zero, one_mul, h0,
      hline]
    rw [tableEval_one_lane t A u₁ hcell, linePoint_one_of_ne X (pointFn p) hC
      (by show e ≠ e + 1; omega), pointFn_hC, hu₁, cubeEq_linePoint_one, hB, hDdef, hlo, hA',
      eqb_true]
    field_simp

end Membership.Zk.W

end
