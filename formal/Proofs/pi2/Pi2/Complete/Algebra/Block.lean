module

public import Pi2.Complete.Algebra.Claims
public import Pi2.Piop.Block
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# π2's algebra on the block fold: the honest stage

The honest block stage (`Spec.Pi2.blockStage`) sends `P`'s four coefficients (`blockCoefficients`), draws `x`, sends
the half row `b(x)` (`blockHalf`), draws `ρ`. Here:

* `blockHalf_eq`: the half row is the line of the true fold values (`Pi2.Piop.bArray`) at `w_(r−1) + μ`;
* `blockCubicAt_eq`: the prover's `P(μ)` is the true cubic's value (`Pi2.Piop.lineValue`) at `σ(t)` the true one;
* `lastOf_lagrange`: four values interpolated at distinct points (characteristic two) give back the values there;
* `blockCoefficients_cubic`: so the coefficients are the true cubic's (`Pi2.Piop.cubicOf … = blockPoly …`); on them
  the deployed tail (`Pi2.Piop.blockTail`) solves `σ(t)` back (`Pi2.Complete.Algebra.BlockBad`,
  `Pi2.Complete.Algebra.BlockClaims`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial Spec.Field LeanPcs.Semantics LeanPcs.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop LeanPcs.Field

/-! ## Lagrange interpolation at four points -/

/-- The points other than the `i`-th (`blockCoefficients`' `others`). -/
def othersOf (xs : List E) (i : Nat) : List E := (List.range 4).filter (· ≠ i) |>.map (xs.getD · 0)

/-- The `i`-th value's scale: over its point's distances to the others. -/
def scaleOf (xs : List E) (f : E → E) (i : Nat) : E :=
  f (xs.getD i 0) * ((othersOf xs i).foldl (fun acc o ↦ acc * (xs.getD i 0 + o)) 1)⁻¹

/-- **One step of the interpolation** (`blockCoefficients`' body). -/
def lagStep (xs : List E) (f : E → E) (c : List E) (i : Nat) : List E :=
  let xi := xs.getD i 0
  let others := (List.range 4).filter (· ≠ i) |>.map (xs.getD · 0)
  let scale := f xi * (others.foldl (fun acc o ↦ acc * (xi + o)) 1)⁻¹
  let (u, v, w) := (others.getD 0 0, others.getD 1 0, others.getD 2 0)
  [c.getD 0 0 + scale * (u * v * w), c.getD 1 0 + scale * (u * v + u * w + v * w), c.getD 2 0 + scale * (u + v + w),
    c.getD 3 0 + scale]

/-- The block fold's four points `0, 1, g, g + 1`. -/
def blockNodes : List E := [0, 1, ⟨K.ofBits 2, 0, 0⟩, ⟨K.ofBits 2, 0, 0⟩ + 1]

/-- `blockCoefficients` is Lagrange interpolation of `P` at the four block nodes. -/
theorem blockCoefficients_eq_fold (x : FoldInputs) (y : BlockInputs) :
    blockCoefficients x y = [0, 1, 2, 3].foldl (lagStep blockNodes (blockCubicAt x y)) [0, 0, 0, 0] := rfl

theorem lastOf_lagStep (xs : List E) (f : E → E) (c : List E) (i : Nat) (z : E) :
    lastOf (lagStep xs f c i) z = lastOf c z + scaleOf xs f i *
      ((z + (othersOf xs i).getD 0 0) * (z + (othersOf xs i).getD 1 0) * (z + (othersOf xs i).getD 2 0)) := by
  unfold lagStep lastOf scaleOf othersOf
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem othersOf_0 (xs : List E) : othersOf xs 0 = [xs.getD 1 0, xs.getD 2 0, xs.getD 3 0] := rfl
theorem othersOf_1 (xs : List E) : othersOf xs 1 = [xs.getD 0 0, xs.getD 2 0, xs.getD 3 0] := rfl
theorem othersOf_2 (xs : List E) : othersOf xs 2 = [xs.getD 0 0, xs.getD 1 0, xs.getD 3 0] := rfl
theorem othersOf_3 (xs : List E) : othersOf xs 3 = [xs.getD 0 0, xs.getD 1 0, xs.getD 2 0] := rfl

theorem lastOf_zero (z : E) : lastOf [0, 0, 0, 0] z = 0 := by
  simp [lastOf]

/-- **Interpolation recovers the values** (characteristic two): with distinct points, `P(x_j)` from the four
interpolated coefficients is `f(x_j)`. -/
theorem lastOf_lagrange (x0 x1 x2 x3 : E) (f : E → E)
    (h01 : x0 + x1 ≠ 0) (h02 : x0 + x2 ≠ 0) (h03 : x0 + x3 ≠ 0) (h12 : x1 + x2 ≠ 0) (h13 : x1 + x3 ≠ 0)
    (h23 : x2 + x3 ≠ 0) (j : Nat) (hj : j < 4) :
    lastOf ([0, 1, 2, 3].foldl (lagStep [x0, x1, x2, x3] f) [0, 0, 0, 0]) ([x0, x1, x2, x3].getD j 0) =
      f ([x0, x1, x2, x3].getD j 0) := by
  have hz : ∀ a : E, a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
  have hc : ∀ a b : E, a + b = b + a := fun a b ↦ add_comm a b
  simp only [List.foldl_cons, List.foldl_nil, lastOf_lagStep, lastOf_zero, zero_add, othersOf_0, othersOf_1,
    othersOf_2, othersOf_3, scaleOf]
  simp only [List.getD_cons_zero, List.getD_cons_succ, one_mul]
  interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ, hz, mul_zero, zero_mul, add_zero, zero_add]
  · rw [inv_mul_cancel_right₀ (by simp [h01, h02, h03])]
  · rw [hc x1 x0, inv_mul_cancel_right₀ (by simp [h01, h12, h13])]
  · rw [hc x2 x0, hc x2 x1, inv_mul_cancel_right₀ (by simp [h02, h12, h23])]
  · rw [hc x3 x0, hc x3 x1, hc x3 x2, inv_mul_cancel_right₀ (by simp [h03, h13, h23])]

theorem blockNodes_distinct : ∀ i < 4, ∀ j < 4, i ≠ j → blockNodes.getD i 0 ≠ blockNodes.getD j 0 := by decide

/-- **The coefficients are the cubic's**: four values of a polynomial of degree at most `3`, interpolated at the
block fold's points (`blockCoefficients`), are its coefficients. -/
theorem blockCoefficients_cubic (x : FoldInputs) (y : BlockInputs) {P : E[X]} (hP : P.natDegree ≤ 3)
    (hv : ∀ μ, blockCubicAt x y μ = P.eval μ) : cubicOf (blockCoefficients x y) = P := by
  have hz : ∀ a b : E, a ≠ b → a + b ≠ 0 := fun a b hab h ↦ hab (by
    have := congrArg (· + b) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this)
  have hd := blockNodes_distinct
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun i : Fin 4 ↦ blockNodes.getD i 0) Finset.univ
    (fun i _ j _ h ↦ Fin.ext (by_contra fun hij ↦ hd i i.2 j j.2 hij h)) ?_ ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le (cubicOf_natDegree _)).trans_lt (by exact_mod_cast (by norm_num : 3 < 4))
  · rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast (by norm_num : 3 < 4))
  · intro i _
    rw [cubicOf_eval, ← hv]
    have hl := lastOf_lagrange 0 1 ⟨K.ofBits 2, 0, 0⟩ (⟨K.ofBits 2, 0, 0⟩ + 1) (blockCubicAt x y)
      (hz _ _ (hd 0 (by omega) 1 (by omega) (by omega))) (hz _ _ (hd 0 (by omega) 2 (by omega) (by omega)))
      (hz _ _ (hd 0 (by omega) 3 (by omega) (by omega))) (hz _ _ (hd 1 (by omega) 2 (by omega) (by omega)))
      (hz _ _ (hd 1 (by omega) 3 (by omega) (by omega))) (hz _ _ (hd 2 (by omega) 3 (by omega) (by omega))) i i.2
    rw [blockCoefficients_eq_fold]
    exact hl

/-! ## The honest stage on the line -/

/-- The head the block stage's inputs give the tail (the scalars, `α, γ, t`; the rest the tail does not read). -/
def blockHead (y : BlockInputs) : Head := ⟨y.scalars.toList, [], [], [], [], 0, 0, y.alpha, y.gamma, y.t⟩

/-- **The honest half row is the line** of the true fold values at `w_(r−1) + μ`. -/
theorem blockHalf_eq (x : FoldInputs) (y : BlockInputs) (μ : E) :
    blockHalf x y μ = bArray (at! (foldValues x).toArray) (2 ^ (x.logRow - 1))
      (at! (digits y.t y.spec.logN) (x.logRow - 1) + μ) := rfl

/-- **The honest `P(μ)` is the true cubic's value** (`Pi2.Piop.lineValue`) at `σ(t)` the setup's at `t`. -/
theorem blockCubicAt_eq (x : FoldInputs) (y : BlockInputs) (hr : x.logRow = y.spec.logRow) (μ : E) :
    blockCubicAt x y μ = lineValue y.spec (blockHead y) (at! (foldValues x).toArray) (sigmaAt x) μ := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  unfold blockCubicAt lineValue lineTail BlockTail.xCoefficient BlockTail.p0
  rw [blockHalf_eq, hr]
  simp only [BlockTail.of, blockHead, Array.toArray_toList]
  linear_combination (y.t * (atT y.spec y.scalars y.alpha y.gamma y.t).cDen *
    (pushesWeighted y.spec (atT y.spec y.scalars y.alpha y.gamma y.t)
      (blockAtoms (blockCells (atT y.spec y.scalars y.alpha y.gamma y.t).w
        (bArray (at! (foldValues x).toArray) (2 ^ (y.spec.logRow - 1))
          (at! (digits y.t y.spec.logN) (y.spec.logRow - 1) + μ)) y.spec.logRow) μ).1
      (blockCells (atT y.spec y.scalars y.alpha y.gamma y.t).w
        (bArray (at! (foldValues x).toArray) (2 ^ (y.spec.logRow - 1))
          (at! (digits y.t y.spec.logN) (y.spec.logRow - 1) + μ)) y.spec.logRow)
      (blockAtoms (blockCells (atT y.spec y.scalars y.alpha y.gamma y.t).w
        (bArray (at! (foldValues x).toArray) (2 ^ (y.spec.logRow - 1))
          (at! (digits y.t y.spec.logN) (y.spec.logRow - 1) + μ)) y.spec.logRow) μ).2).2 *
    y.alpha * at! (blockAtoms (blockCells (atT y.spec y.scalars y.alpha y.gamma y.t).w
        (bArray (at! (foldValues x).toArray) (2 ^ (y.spec.logRow - 1))
          (at! (digits y.t y.spec.logN) (y.spec.logRow - 1) + μ)) y.spec.logRow) μ).1 0) * h2

end Pi2.Complete.Alg

end
