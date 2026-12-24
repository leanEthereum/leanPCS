-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Poly.lean: the digits read off `Pi1.Sound.Code.digitsE` (Spec's `digits`).
module

public import Pi1.Sound.Code.Pure
public import Pi1.Rounds.FlockInterface

@[expose] public section

/-!
# The univariate identities' polynomials: digits, claims at polynomial points

A column of `2^r` rows is committed as its coefficients `c_x` in the basis `B_x = Π_{l<r} (w_l if x_l else 1 + w_l)`,
`w_0 = X`, `w_{l+1} = w_l² + w_l` (`digitP`), so its value at `t` is the multilinear extension of the coefficients at
the digits `(w_0(t), …, w_{r−1}(t))` (`digitsE_getD`). A claim at a point whose coordinates are polynomials in `t` is
the value at `t` of `mlP f n pt = Σ_{x<2^n} f(x) Π_l (pt_l if x_l else 1 + pt_l)` (`eval_mlP`).
-/

namespace Pi1.Ids

open Polynomial Finset LeanVM.Parameters UniSound

/-! ## Digits -/

/-- **The digit `w_l` as a polynomial**: `w_0 = X`, `w_{l+1} = w_l² + w_l`. -/
noncomputable def digitP : ℕ → Polynomial E
  | 0 => X
  | l + 1 => digitP l * digitP l + digitP l

/-- `s(x) = x² + x`. -/
def sqE (x : E) : E := x * x + x

theorem eval_digitP (l : ℕ) (t : E) : (digitP l).eval t = sqE^[l] t := by
  induction l generalizing t with
  | zero => simp [digitP]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp [digitP, sqE]

/-- `successors(first, next).take(count)`'s `l`-th: `next^l first`. -/
theorem successorsTakeE_getD (first : E) (next : E → E) (count l : ℕ) (hl : l < count) :
    (Pi1.Sound.Code.successorsTakeE first next count).getD l 0 = next^[l] first := by
  have key : ∀ m, (List.range m).foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, next acc.2))
      ((#[] : Array E), first) = (((List.range m).map fun k ↦ next^[k] first).toArray, next^[m] first) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.map_append,
        Function.iterate_succ_apply']
      simp
  unfold Pi1.Sound.Code.successorsTakeE
  simp only [show count ≠ 0 by omega, ↓reduceIte, key, List.getD_eq_getElem?_getD]
  simp [hl]

/-- **The verifier's digits are the digit polynomials' values**: `(digitsE t n)[l] = w_l(t)`, `l < n`. -/
theorem digitsE_getD (t : E) (n l : ℕ) (hl : l < n) :
    (Pi1.Sound.Code.digitsE t n).getD l 0 = (digitP l).eval t := by
  rw [eval_digitP]
  exact successorsTakeE_getD _ _ _ _ hl

/-- In characteristic two `w_l' = 1`. -/
theorem derivative_digitP (l : ℕ) : derivative (digitP l) = 1 := by
  induction l with
  | zero => simp only [digitP, derivative_X]
  | succ l ih =>
    simp only [digitP, derivative_add, derivative_mul, ih, mul_one, one_mul]
    have h2 : (2 : Polynomial E) = 0 := CharTwo.two_eq_zero
    linear_combination (digitP l) * h2

theorem natDegree_digitP (l : ℕ) : (digitP l).natDegree ≤ 2 ^ l := by
  induction l with
  | zero => simp [digitP]
  | succ l ih =>
    simp only [digitP]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (ih.trans ?_))
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

/-! ## Claims at polynomial points -/

/-- The factor of a basis element on one coordinate: `p` if the bit is set, else `1 + p`. -/
noncomputable def bFac (b : Bool) (p : Polynomial E) : Polynomial E := if b then p else 1 + p

/-- **A multilinear claim at a polynomial point**: `Σ_{x<2^n} f(x) Π_{l<n} (pt_l if x_l else 1 + pt_l)`. -/
noncomputable def mlP (f : ℕ → E) (n : ℕ) (pt : ℕ → Polynomial E) : Polynomial E :=
  ∑ x ∈ range (2 ^ n), C (f x) * ∏ l ∈ range n, bFac (x.testBit l) (pt l)

theorem eval_bFac (b : Bool) (p : Polynomial E) (t : E) :
    (bFac b p).eval t = 1 + p.eval t + if b then 1 else 0 := by
  cases b
  · simp [bFac]
  · simp only [bFac, ite_true]
    have : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [add_right_comm, this, zero_add]

/-- **The claim's value**: `(mlP f n pt)(t) = Σ_x eq(pt(t), x) f(x)` (`cubeEq`). -/
theorem eval_mlP (f : ℕ → E) (n : ℕ) (pt : ℕ → Polynomial E) (t : E) (p : List E)
    (hp : ∀ l < n, (pt l).eval t = p.getD l 0) :
    (mlP f n pt).eval t = ∑ x ∈ range (2 ^ n), cubeEq p n x * f x := by
  unfold mlP cubeEq
  rw [eval_finsetSum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.eval_mul, eval_C, eval_prod, mul_comm]
  congr 1
  refine prod_congr rfl fun l hl ↦ ?_
  rw [eval_bFac, hp l (mem_range.mp hl)]

theorem natDegree_bFac (b : Bool) (p : Polynomial E) : (bFac b p).natDegree ≤ p.natDegree := by
  cases b
  · simp only [bFac]
    exact (natDegree_add_le _ _).trans (max_le (by simp) le_rfl)
  · simp [bFac]

/-- A claim's polynomial has degree at most the sum of its coordinates'. -/
theorem natDegree_mlP_le (f : ℕ → E) (n : ℕ) (pt : ℕ → Polynomial E) :
    (mlP f n pt).natDegree ≤ ∑ l ∈ range n, (pt l).natDegree := by
  unfold mlP
  refine natDegree_sum_le_of_forall_le _ _ fun x _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact sum_le_sum fun l _ ↦ natDegree_bFac _ _

theorem sum_two_pow_lt (n : ℕ) : ∑ l ∈ range n, 2 ^ l < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

/-- A claim at the digits has degree below `2^n`. -/
theorem natDegree_mlP_digits_lt (f : ℕ → E) (n : ℕ) : (mlP f n digitP).natDegree < 2 ^ n :=
  lt_of_le_of_lt ((natDegree_mlP_le f n digitP).trans (sum_le_sum fun l _ ↦ natDegree_digitP l))
    (sum_two_pow_lt n)

end Pi1.Ids

end
