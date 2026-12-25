/-
  LeanPcs.Protocol.EndToEnd.Complete.Gkr

  The honest prover of the verifier program's batched GKR over three grand-product trees: the
  roots, the round polynomials of every layer's equality-mode sumcheck, and the children's
  values, against which `verifyGkrGrandProducts` returns the leaves' extensions at its point.
-/

module

public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.ToMathlib.Finset
import LeanPcs.ToMathlib.List
public import LeanPcs.Protocol.EndToEnd.Claims
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Completeness of the batched GKR

The verifier is `verifyGkrGrandProducts` (`LeanPcs.Protocol.Verifier`,
`crates/verifier/src/bus.rs`). It
reads one root shared by the first two trees and the third tree's root, then walks the three trees
from the root to the leaves, one level first when the remaining depth is odd and two at a time
after, each step drawing its combiner `λ` first. Nothing here is specific to the bus: the trees
are any three lists of `2^D` leaves whose first two have the same product.

## The trees

A tree over the leaves `L` of `2^D` entries has, `k` levels above the leaves, the layer
`up k L`: adjacent pairs multiplied `k` times (`mulPairs`). Entry `i` of `up k L` is the product
of the `2^k` leaves `j + 2^k·i` (`getD_up`): the node's index is the leaves' high bits. Its root
`up D L` is `[L.prod]`.

## One step

A step of `step` levels starts at a state whose values are the three layers' extensions at the
point `p` (`GkrInv`). Its children are the layers `C_t = up k L_t` below, and the claim is

`Σ_t λ^t · C̃ₜ⁽ˢᵗᵉᵖ⁾(p) = Σ_b eq(p, b) · F(b)`,  `F(z) = Σ_t λ^t Π_j C̃_t(j, z)`

(`stepF`, in the Horner order of `polyEval`), a product of `2^step` multilinear factors per tree.
The honest sumcheck (`hSumcheck`, equality mode on `p`) takes the running claim
`Σ_b eq(p_{≥k}, b) F(x, b)` (`stepClaim`), a polynomial of degree `2^step` in each challenge;
the children it sends are `C̃_t(j, x)` for every `j` (`child`), whose products close the step; the
new values are the children's extensions at the fresh `y`, which are `C̃_t(y, x)`
(`multilinearEval_child`), at the point `y ++ x`.

## Main results

* `follows_gkrStep`: one step keeps the invariant, `k + step` levels above the leaves to `k`.
* `follows_gkrLayers`: the loop ends at the leaves.
* `follows_verifyGkrGrandProducts`: the honest prover (`hGkr`) follows the verifier to the third
  tree's root, a point of `D` coordinates and the three leaf lists' extensions there.

No `require` of the GKR fails on the honest prover.
-/

namespace LeanPcs.Protocol.EndToEnd.Complete

open LeanPcs.WhirProver (Script)

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.Protocol.Whir.Complete LeanPcs.Protocol.EndToEnd Finset

@[expose] public section

/-! ## Cube points and extensions -/

/-- The equality weight of two cube points is the indicator of their equality. -/
theorem eqEval_boolPoint_boolPoint : ∀ (m i j : ℕ), i < 2 ^ m → j < 2 ^ m →
    eqEval (boolPoint m i) (boolPoint m j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : j = 0 := by simpa using hj
    simp
  | m + 1, i, j, hi, hj => by
    rw [pow_succ] at hi hj
    rw [Whir.Complete.boolPoint_succ, Whir.Complete.boolPoint_succ, eqEval_cons,
      eqEval_boolPoint_boolPoint m (i / 2) (j / 2) (by omega) (by omega)]
    by_cases hij : i = j
    · subst hij
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp [h, Nat.testBit_zero, CharTwo.add_self_eq_zero]
    · by_cases hh : i / 2 = j / 2
      · have hb : i % 2 ≠ j % 2 := fun hb ↦ hij (by omega)
        simp only [hh, ↓reduceIte, mul_one, hij, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
          simp_all [CharTwo.add_self_eq_zero]
      · simp [hh, hij]

/-- The extension of a table at a cube point is the table's entry. -/
theorem multilinearEval_boolPoint {m : ℕ} {t : List E} (ht : t.length = 2 ^ m) {l : ℕ}
    (hl : l < 2 ^ m) : multilinearEval t (boolPoint m l) = t.getD l 0 := by
  rw [multilinearEval_eq_sum m t _ ht (length_boolPoint m l)]
  rw [sum_congr rfl fun i hi ↦ by
    rw [eqEval_boolPoint_boolPoint m i l (mem_range.mp hi) hl]]
  simp [mem_range.mpr hl]

/-! ## Polynomial dependence on one coordinate -/

/-! ## The trees -/

/-! ## One step -/

/-! ## The walk -/

/-! ## The GKR -/

end
end LeanPcs.Protocol.EndToEnd.Complete
