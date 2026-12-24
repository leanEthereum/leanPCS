-- Ported from b928045d:formal/legacy/EndToEnd/Bridge/Ntt.lean: leanVM module style, on `Spec.Membership`'s `layer`, `chain`,
-- `sMap`, `point` (the legacy `Domain.stage`, `S`); the basis facts from `Membership.F0`.
module

public import Membership.F0.Basis
public import Membership.Claims.Cube
public import Base.Ntt.Transform

/-!
# The additive transform is the novel-basis evaluation

`Spec.Membership.values m offset c` (`domain.rs`, `values`) takes the `2^m` novel-basis coefficients `c` of a
polynomial to its values at `offset + point i`, one butterfly layer per basis vector, and `coefficients` undoes it:

* `values_coefficients_K` (and `_E`): on `2^m` entries `values` undoes `coefficients`, at any offset;
* `values_getD_K`: entry `p < 2^m` of `values m offset c` is `Σ_j c_j X_j(offset + point p)`
  (`X_j = ∏_{bit t of j} w_t`, `w_t = S^t`) for `m ≤ 36` (the basis is a Cantor basis, `Base.Ntt.isCantorBasis`);
* `tablePoly_coefficients`: the table `coefficients m offset v` holds the polynomial taking the value `v[p]` at
  `offset + point p`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open LeanVM.Parameters Spec.Membership QuotientSecurity Finset

namespace Membership.Claims

open Base.Ntt

namespace Ntt

open Base.Ntt

/-! ## One layer, on sequences -/

section Core

variable {M : Type} [CommRing M] [Algebra K M] [CharP M 2]

/-- **The layer undoes the inverse layer.** -/
theorem stageF_false_true (lam : ℕ → K) (k : ℕ) (a : ℕ → M) :
    stageF false lam k (stageF true lam k a) = a := by
  funext p
  rw [← pos_decomp k p]
  generalize p / (2 * 2 ^ k) = Q
  have hr : p % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt _ (two_pow_pos' k)
  generalize p % (2 * 2 ^ k) = r at hr ⊢
  have hh : 0 < 2 ^ k := by positivity
  have h1 : r % 2 ^ k < 2 * 2 ^ k := by have := Nat.mod_lt r hh; omega
  have h2 : r % 2 ^ k + 2 ^ k < 2 * 2 ^ k := by have := Nat.mod_lt r hh; omega
  have e1 := stageF_at true lam k a Q (r % 2 ^ k) h1
  have e2 := stageF_at true lam k a Q (r % 2 ^ k + 2 ^ k) h2
  rw [stageF_at false lam k _ Q r hr]
  simp only [Nat.mod_mod, Nat.mod_lt r hh, Nat.add_mod_right, Bool.false_eq_true,
    ↓reduceIte] at e1 e2 ⊢
  rw [← add_assoc] at e2
  have hn : ¬ (r % 2 ^ k + 2 ^ k < 2 ^ k) := by omega
  rw [ite_eq_right hn] at e2
  rw [e1, e2]
  have h2' := two_eq_zero_M (M := M)
  by_cases hrh : r < 2 ^ k
  · rw [ite_eq_left hrh, Nat.mod_eq_of_lt hrh]
    linear_combination (algebraMap K M (lam Q) *
      (a (2 * 2 ^ k * Q + r) + a (2 * 2 ^ k * Q + r + 2 ^ k) +
        algebraMap K M (lam Q) * a (2 * 2 ^ k * Q + r + 2 ^ k))) * h2'
  · rw [ite_eq_right hrh]
    have hrm : r % 2 ^ k = r - 2 ^ k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have he : 2 * 2 ^ k * Q + r % 2 ^ k + 2 ^ k = 2 * 2 ^ k * Q + r := by rw [hrm]; omega
    rw [he]
    linear_combination (a (2 * 2 ^ k * Q + r % 2 ^ k) + algebraMap K M (lam Q) *
      a (2 * 2 ^ k * Q + r)) * h2'

/-! ## The transforms, on sequences -/

theorem coefficientsF_valuesF (lamOf : ℕ → ℕ → K) :
    ∀ (m : ℕ) (c : ℕ → M), coefficientsF lamOf m (valuesF lamOf m c) = c
  | 0, _ => rfl
  | m + 1, c => by
    rw [valuesF_succ, coefficientsF_succ, coefficientsF_valuesF lamOf m, stageF_false_true]

end Core

/-! ## Only the entries below `2^m` matter -/

section Congr

variable {M : Type} [CommRing M] [Algebra K M] [CharP M 2]

end Congr

/-! ## The arrays: `layer`, `values`, `coefficients` -/

/-! ### The folds, for `K` -/

/-! ### The folds, for `E` -/

/-! ## The points, the digits, the Cantor basis -/

/-! ## The novel basis -/

section Eval

variable {M : Type} [CommRing M] [Algebra K M] [CharP M 2]

end Eval

/-! ## On arrays, and as F1's tables -/

/-- A sum over the first `2^m` numbers is a sum over the cube, a number its bits (`cubeIdx`). -/
theorem sum_range_eq_sum_cube {m : ℕ} (f : ℕ → K) :
    ∑ j ∈ range (2 ^ m), f j = ∑ b : Fin m → Bool, f (cubeIdx b) := by
  refine Finset.sum_bij' (fun j _ ↦ Base.Ntt.bitsOf m j) (fun b _ ↦ cubeIdx b)
    (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ Finset.mem_range.mpr (cubeIdx_lt b))
    (fun j hj ↦ cubeIdx_bitsOf m j (Finset.mem_range.mp hj))
    (fun b _ ↦ bitsOf_cubeIdx b) (fun j hj ↦ ?_)
  rw [cubeIdx_bitsOf m j (Finset.mem_range.mp hj)]

/-- `X_{idx b}` is the product of `b`'s digits, as F1's `digitsEval` weighs entry `b`. -/
theorem X_idx {m : ℕ} (b : Fin m → Bool) (x : K) :
    X m (cubeIdx b) x = ∏ k : Fin m, if b k then QuotientSecurity.sq^[(k : ℕ)] x else 1 := by
  rw [X, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [testBit_cubeIdx]
  rfl

/-- **The novel-basis sum is F1's `tablePoly`** of the table `b ↦ c[idx b]`. -/
theorem sum_X_eq_tablePoly {m : ℕ} (c : ℕ → K) (x : K) :
    ∑ j ∈ range (2 ^ m), X m j x * c j =
      (tablePoly (fun b : Fin m → Bool ↦ c (cubeIdx b))).eval x := by
  rw [tablePoly_eval, digitsEval, sum_range_eq_sum_cube]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [X_idx, mul_comm]

/-- **`values` evaluates F1's table polynomial**: entry `p < 2^m` of `values m offset c` is the
`tablePoly` of the table `b ↦ c[idx b]` at `offset + B(p)`. -/
theorem values_getD_tablePoly {m : ℕ} (hB : CantorUpTo m) (hm : m ≤ basisSize) (offset : K)
    (c : Array K) (hc : c.size = 2 ^ m) {p : ℕ} (hp : p < 2 ^ m) :
    (values m offset c).getD p 0 =
      (tablePoly (fun b : Fin m → Bool ↦ c.getD (cubeIdx b) 0)).eval (offset + point p) := by
  rw [values_getD_K hB hm offset c hc hp, sum_X_eq_tablePoly]

/-- **`coefficients` gives F1's table of the values**: the table `coefficients m offset v` holds the
polynomial whose value at `offset + B(p)` is `v[p]`, for every `p < 2^m`. -/
theorem tablePoly_coefficients {m : ℕ} (hB : CantorUpTo m) (hm : m ≤ basisSize) (offset : K)
    (v : Array K) (hv : v.size = 2 ^ m) {p : ℕ} (hp : p < 2 ^ m) :
    (tablePoly (fun b : Fin m → Bool ↦ (coefficients m offset v).getD (cubeIdx b) 0)).eval
        (offset + point p) = v.getD p 0 := by
  rw [← values_getD_tablePoly hB hm offset _ (by rw [coefficients_size, hv]) hp,
    values_coefficients_K m offset v hv]

end Ntt

end Membership.Claims

/-! ## Axioms -/

/-- info: 'Membership.Claims.Ntt.values_getD_tablePoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.Ntt.values_getD_tablePoly

/-- info: 'Membership.Claims.Ntt.tablePoly_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.Ntt.tablePoly_coefficients

end
