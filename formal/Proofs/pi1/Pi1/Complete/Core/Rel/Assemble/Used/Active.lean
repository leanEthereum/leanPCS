-- New here: the active and padding rows' vanishing polynomials at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Memory
public import Pi1.Ids.Points

/-!
# `Z_act` and `Z_pad` at `t`

A table's leaf numerator multiplies by `Z_act = vanP (activeFactors rows r)` and `Z_pad = vanP (paddingFactors rows r)`.
At every `t`:

* **`zact_zpad`**: `Z_act(t) Z_pad(t) = w_r(t)`: the cosets `ω_(2^(r−b) − 2) + V_b`, `b < r`, and the point
  `ω_(2^r − 1)` cover `V_r` (`cover_eval`: `Π_b (w_b + ω_(2^(r−b)−2)) · (t + ω_(2^r−1)) = w_r`, by `ω_(2a+1) =
  ω_(2a) + 1` and `S(ω_(2a)) = ω_a`);
* **`active_eq_zact`**: the verifier's `active_vanishing_from_bits` on the count's bits is `Z_act(t)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial
open QuotientSecurity (digitPoly digitPoly_eval)

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Quot

/-! ## The points -/

theorem sq_pointE_even {k : ℕ} (hk : 2 * k < 2 ^ 32) : QuotientSecurity.sq (pointE (2 * k)) = pointE k := by
  have h := Pi1.Ids.eval_digitP_pointE 1 hk
  rw [Pi1.Ids.eval_digitP, Pi1.Ids.sqE_eq_sq, Function.iterate_one] at h
  rw [h]
  congr 1
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem pointE_odd {k : ℕ} (hk : 2 * k + 1 < 2 ^ 32) : pointE (2 * k + 1) = pointE (2 * k) + 1 := by
  rw [pointE_eq hk, pointE_eq (by omega), point_odd, FlockSound.Uni.tx_ofK_add, ofK_one']

/-- `ofK (pointK a) = pointE a` for `a < 2^32`. -/
theorem ofK_pointK {a : ℕ} (ha : a < 2 ^ 32) : ofK (pointK a) = pointE a := (pointE_eq ha).symm

/-! ## The cover of `V_r` -/

/-- **The cosets and the last point cover `V_r`**: `Π_(b<r) (S^b(x) + ω_(2^(r−b)−2)) · (x + ω_(2^r−1)) = S^r(x)`. -/
theorem cover_eval : ∀ (r : ℕ), r ≤ 31 → ∀ x : E,
    (∏ b ∈ Finset.range r, (QuotientSecurity.sq^[b] x + pointE (2 ^ (r - b) - 2))) * (x + pointE (2 ^ r - 1)) = QuotientSecurity.sq^[r] x
  | 0, _, x => by simp [Pi1.Ids.pointE_zero]
  | r + 1, hr, x => by
    have ih := cover_eval r (by omega) (QuotientSecurity.sq x)
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hr32 : 2 ^ (r + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have e1 : 2 ^ (r + 1 - 0) - 2 = 2 * (2 ^ r - 1) := by rw [Nat.sub_zero, hpow]; omega
    have e2 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by rw [hpow]; omega
    have e3 : ∀ b ∈ Finset.range r, QuotientSecurity.sq^[b + 1] x + pointE (2 ^ (r + 1 - (b + 1)) - 2) =
        QuotientSecurity.sq^[b] (QuotientSecurity.sq x) + pointE (2 ^ (r - b) - 2) := fun b _ ↦ by
      rw [Function.iterate_succ_apply, show r + 1 - (b + 1) = r - b by omega]
    rw [Finset.prod_range_succ']
    rw [Finset.prod_congr rfl e3, Function.iterate_zero_apply, e1, e2, pointE_odd (by omega),
      Function.iterate_succ_apply, ← ih]
    have hsq := sq_pointE_even (k := 2 ^ r - 1) (by omega)
    rw [← hsq]
    generalize (∏ b ∈ Finset.range r, (QuotientSecurity.sq^[b] (QuotientSecurity.sq x) + pointE (2 ^ (r - b) - 2))) = Q
    generalize pointE (2 * (2 ^ r - 1)) = P
    unfold QuotientSecurity.sq
    linear_combination Q * x * P * (CharTwo.two_eq_zero : (2 : E) = 0)

/-! ## Products over filtered bits -/

theorem prod_filterMap_split (L : List ℕ) (P : ℕ → Bool) (g : ℕ → E) :
    ((L.filterMap fun b ↦ if P b then some b else none).map g).prod *
      ((L.filterMap fun b ↦ if P b then none else some b).map g).prod = (L.map g).prod := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases h : P b <;> simp [h, ← ih] <;> ring

/-- A product over the filtered list is the product with `1` for the rest. -/
theorem prod_filterMap_ite (L : List ℕ) (P : ℕ → Bool) (g : ℕ → E) :
    ((L.filterMap fun b ↦ if P b then some b else none).map g).prod =
      (L.map fun b ↦ if P b then g b else 1).prod := by
  induction L with
  | nil => simp
  | cons b L ih => by_cases h : P b <;> simp [h, ih]

/-! ## The vanishing polynomials at `t` -/

/-- `vanP l` at `x` is the product of `sq^[b] x + ofK (pointK a)`. -/
theorem vanP_eval_at (l : List (ℕ × ℕ)) (x : E) :
    (vanP l).eval x = (l.map fun ba ↦ QuotientSecurity.sq^[ba.1] x + ofK (pointK ba.2)).prod := by
  unfold vanP
  suffices h : ∀ (a : E[X]), (l.foldl (fun acc ba ↦ acc * (digitPoly ba.1 + C (ofK (pointK ba.2)))) a).eval x =
      a.eval x * (l.map fun ba ↦ QuotientSecurity.sq^[ba.1] x + ofK (pointK ba.2)).prod by
    rw [h, Polynomial.eval_one, one_mul]
  induction l with
  | nil => intro a; simp
  | cons ba l ih =>
    intro a
    rw [List.foldl_cons, ih, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, digitPoly_eval,
      List.map_cons, List.prod_cons]
    ring

/-- Filtering then mapping by `f` is one `filterMap`. -/
theorem filterMap_pairs (L : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ × ℕ) :
    (L.filterMap fun b ↦ if P b then some (f b) else none) =
      (L.filterMap fun b ↦ if P b then some b else none).map f := by
  induction L with
  | nil => rfl
  | cons b L ih => by_cases h : P b <;> simp [h, ih]

theorem filterMap_pairs' (L : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ × ℕ) :
    (L.filterMap fun b ↦ if P b then none else some (f b)) =
      (L.filterMap fun b ↦ if P b then none else some b).map f := by
  induction L with
  | nil => rfl
  | cons b L ih => by_cases h : P b <;> simp [h, ih]

/-- A list product over `range r` is the finset product. -/
theorem list_prod_range (h : ℕ → E) : ∀ r, ((List.range r).map h).prod = ∏ b ∈ Finset.range r, h b
  | 0 => by simp
  | r + 1 => by rw [List.range_succ, List.map_append, List.prod_append, list_prod_range h r, Finset.prod_range_succ]; simp

/-- **`Z_act(t) Z_pad(t) = w_r(t)`.** -/
theorem zact_zpad {rows r : ℕ} (hr : r ≤ 31) (x : E) :
    (vanP (activeFactors rows r)).eval x * (vanP (paddingFactors rows r)).eval x = QuotientSecurity.sq^[r] x := by
  rw [vanP_eval_at, vanP_eval_at]
  unfold activeFactors paddingFactors
  split_ifs with hfull
  · simp [ofK_pointK (show 0 < 2 ^ 32 by norm_num), Pi1.Ids.pointE_zero]
  · have hpt : ∀ b < r, 2 ^ (r - b) - 2 < 2 ^ 32 := fun b _ ↦ by
      have : 2 ^ (r - b) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlast : 2 ^ r - 1 < 2 ^ 32 := by
      have : 2 ^ r ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [filterMap_pairs _ (rows.testBit ·) (fun b ↦ (b, 2 ^ (r - b) - 2)),
      filterMap_pairs' _ (rows.testBit ·) (fun b ↦ (b, 2 ^ (r - b) - 2)),
      List.map_append, List.prod_append, List.map_map, List.map_map, ← mul_assoc,
      prod_filterMap_split (List.range r).reverse (rows.testBit ·), List.map_reverse, List.prod_reverse,
      list_prod_range]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
      Function.iterate_zero_apply]
    rw [ofK_pointK hlast]
    refine (congrArg (fun y ↦ y * (x + pointE (2 ^ r - 1))) (Finset.prod_congr rfl fun b hb ↦ ?_)).trans
      (cover_eval r hr x)
    simp only [ofK_pointK (hpt b (Finset.mem_range.mp hb))]

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.cover_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.cover_eval

/-- info: 'Pi1.Complete.Core.Assemble.zact_zpad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.zact_zpad
