-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The method is legacy
-- `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsNum/Functionals15.lean`'s (`FunctionalsCorrect`), with the
-- functionals checked against their values at once.
module

public import Pi1.Ids.Points
public import Pi1.Ids.Degrees
public import Pi1.Ids.ZbNe
public import Pi1.Ids.FunctionalsData

@[expose] public section

/-!
# The coordinate functionals at `SHA3`'s heights

`coordinateFunctionals r` (`Spec.Pi1`: Gauss–Jordan on the transposed Moore matrix `M[k][m] = β_k^(2^m)`) at the
reference shapes' `SHA3` heights `r = 15` and `11`: the kernel checks its values (`cf15_eq`, `cf11_eq`) and that they
invert the Moore matrix (`cfCheck`), so **`y_l(ω_x) = x_l`** (`eval_yP_pointE`): the coordinate functional `y_l` reads
bit `l` of a point of the domain of `2^r` rows.
-/

namespace Pi1.Ids

open LeanVM.Parameters Spec Spec.Pi1 Spec.KeccakVm Polynomial Finset

/-- **The functionals at `r` are correct**: `r` of them, inverting the Moore matrix. -/
def FunctionalsCorrect (r : ℕ) : Prop :=
  (coordinateFunctionals r).size = r ∧ cfCheck r (coordinateFunctionals r) = true

theorem functionalsCorrect_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) :
    FunctionalsCorrect (S.heights.getD opSha3 0) := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl
  · show FunctionalsCorrect 15
    exact ⟨size_coordinateFunctionals 15, by rw [cf15_eq]; exact cfCheck15⟩
  · show FunctionalsCorrect 11
    exact ⟨size_coordinateFunctionals 11, by rw [cf11_eq]; exact cfCheck11⟩

theorem ofK_pow' (a : K) (n : ℕ) : ofK (a ^ n) = ofK a ^ n := map_pow (algebraMap K E) a n

theorem frobK_eq (x : K) : ∀ m, frobK x m = x ^ 2 ^ m
  | 0 => by simp [frobK]
  | m + 1 => by
    rw [frobK, frobK_eq (x * x) m, ← sq, ← pow_mul, pow_succ', mul_comm]

theorem cfCheck_iff {r : ℕ} {A : Array (Array K)} (h : cfCheck r A = true) (l k : ℕ) (hl : l < r) (hk : k < r) :
    ∑ m ∈ range r, (A.getD l #[]).getD m 0 * (beta.getD k 0) ^ 2 ^ m = if l = k then 1 else 0 := by
  unfold cfCheck at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h l hl k hk
  rw [listSum_map_range] at this
  rw [← this]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [frobK_eq]

/-- `ω_x` in `K`, for `x < 2^r`, from the basis's first `r` vectors. -/
theorem point_eq_sum_lt {r x : ℕ} (hr : r ≤ 32) (hx : x < 2 ^ r) :
    point x = ∑ k ∈ range r, if x.testBit k then beta.getD k 0 else 0 := by
  rw [point_eq_sum, show range 32 = range (r + (32 - r)) by congr 1; omega, Finset.sum_range_add]
  have hz : ∑ k ∈ range (32 - r), (if x.testBit (r + k) then beta.getD (r + k) 0 else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  rw [hz, add_zero]

/-- **`y_l(ω_x) = x_l`**: the coordinate functional `y_l` at a point of the domain of `2^r` rows is its bit `l`. -/
theorem eval_yP_pointE {r : ℕ} (hf : FunctionalsCorrect r) (hr : r ≤ 32) {l x : ℕ} (hl : l < r) (hx : x < 2 ^ r) :
    (yP (coordinateFunctionals r) l).eval (pointE x) = if x.testBit l then 1 else 0 := by
  obtain ⟨hsz, hc⟩ := hf
  unfold yP
  rw [hsz, eval_listSum, List.map_map, listSum_map_range]
  simp only [Function.comp_apply, Polynomial.eval_mul, eval_C, eval_pow, eval_X]
  unfold pointE
  simp only [← ofK_pow', ← LeanVM.Parameters.ofK_mul]
  rw [← ofK_sum']
  have key : ∑ m ∈ range r, ((coordinateFunctionals r).getD l #[]).getD m 0 * point x ^ 2 ^ m =
      if x.testBit l then 1 else 0 := by
    rw [point_eq_sum_lt hr hx]
    simp only [sum_pow_char_pow, ite_pow, zero_pow (pow_ne_zero _ two_ne_zero), Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ k ∈ range r, ∑ m ∈ range r, ((coordinateFunctionals r).getD l #[]).getD m 0 *
        (if x.testBit k then beta.getD k 0 ^ 2 ^ m else 0) =
          if x.testBit k then (if l = k then 1 else 0) else 0 := by
      intro k hk
      by_cases hb : x.testBit k
      · simp only [hb, ↓reduceIte]
        exact cfCheck_iff hc l k hl (Finset.mem_range.mp hk)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_eq_single l (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_range.mpr hl) h)]
    simp
  rw [key]
  split_ifs <;> simp

end Pi1.Ids

end

/-- info: 'Pi1.Ids.eval_yP_pointE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.eval_yP_pointE
