-- New here: the batch's target from each combined claim's inner product with its stack.
module

public import Pi1.Complete.Core.Batch.End

/-!
# The batch's target, claim by claim

**`htarget_of_inner`**: the batch's target (`batchTargetE`, `Σ_k λ^k v_k`) is the sum of products the prover's tables
start from (`prodOf`'s `T []`) when each claim's weight on the cube (`WeightsOnCube`) summed against its stack
zero-extended (`stE`) is its value (`InnerHolds`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids

/-- An array's words as a stack (`0` past its end). -/
def stkOf (a : Array K) : ℕ → K := fun i ↦ a.getD i 0

theorem stE_wordsOf (a : Array K) (n : ℕ) (h : a.size = 2 ^ n) :
    stE (Pi1.Piop.stk (wordsOf a n h)) n = stE (stkOf a) n := by
  funext u
  unfold stE Pi1.Piop.stk wordsOf stkOf
  by_cases hu : u < 2 ^ n
  · simp [hu, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show u < a.size by omega)]
  · simp [hu]

/-- **A combined claim's weight against its stack is its value**: `Σ_u W(u) C(u) = v` over the batch's cube. -/
def InnerHolds (V : ℕ) (L : StackLayout) (ringMap : List E) (claim : Combined E) (a : Array K) : Prop :=
  ∑ u ∈ range (2 ^ V), weightAtE claim L (bitsE u V) 0 ringMap * stE (stkOf a) L.vars u = claim.value

/-- `batchTargetE`'s fold from index `j`. -/
theorem foldl_target (lambda : E) : ∀ (l : List (Commitment × Combined E)) (j : ℕ) (a : E),
    (l.foldl (fun (acc : E × E) (x : Commitment × Combined E) ↦ (acc.1 + acc.2 * x.2.value, acc.2 * lambda))
      (a, lambda ^ j)).1 = a + ∑ i ∈ range l.length, lambda ^ (j + i) * (l.getD i default).2.value
  | [], _, a => by simp
  | x :: l, j, a => by
    rw [List.foldl_cons, show lambda ^ j * lambda = lambda ^ (j + 1) by rw [pow_succ],
      foldl_target lambda l (j + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [show j + 1 + i = j + (i + 1) by omega]]
    ring

/-- **`batchTargetE` is `Σ_k λ^k v_k`.** -/
theorem batchTargetE_eq (combined : List (Commitment × Combined E)) (lambda : E) :
    batchTargetE combined lambda =
      ∑ k ∈ range combined.length, lambda ^ k * (combined.getD k default).2.value := by
  unfold batchTargetE
  rw [show ((0 : E), (1 : E)) = (0, lambda ^ 0) by simp, foldl_target lambda combined 0 0, zero_add]
  simp

section Batch

variable (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
  (ringMap : List E) (lambda : E) (stk : Commitment → Array K)

/-- **The batch's target is the sum of products** when each claim's inner product holds. -/
theorem htarget_of_inner (hsize : ∀ x ∈ combined, (stk x.1).size = 2 ^ (layoutOf layouts x.1).vars)
    (hW : WeightsOnCube combined layouts ringMap lambda stk)
    (hin : ∀ x ∈ combined, InnerHolds (batchVarsOf layouts) (layoutOf layouts x.1) ringMap x.2 (stk x.1)) :
    batchTargetE combined lambda = (prodOf combined layouts ringMap lambda stk).T [] := by
  rw [batchTargetE_eq]
  unfold ProdSum.T
  simp only [List.length_nil, Nat.sub_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hP : (prodOf combined layouts ringMap lambda stk).coef k = lambda ^ k := rfl
  rw [hP]
  congr 1
  have hx : combined.getD k default = combined.get ⟨k, hk'⟩ := by
    rw [List.getD_eq_getElem _ _ hk']; rfl
  rw [hx, ← hin _ (List.get_mem _ _)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.mp hu
  show _ = (prodOf combined layouts ringMap lambda stk).A k u * (prodOf combined layouts ringMap lambda stk).B k u
  rw [hW k hk' u hu', B_eq_stE combined layouts ringMap lambda stk hsize k hk', stE_wordsOf]

end Batch

end Pi1.Complete

end

/-- info: 'Pi1.Complete.htarget_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.htarget_of_inner
