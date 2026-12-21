-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I).
import PlainZkTable.Theorems

/-!
# The Merkle part of the bound, in numbers

At `N ≤ 2^23` leaves (`W`: `2^21`, `T`: `2^23`): `leafBound N ≤ 2^-1041`, `β ≤ 2^-1063`, so
`2 · merkleTerm ≤ 2^-1040 + (Q + Qp) · 2^-1062` (`two_merkleTerm_le`). Theorems 1 and 5 are thus within
`2^-1040 + (Q + Qp) 2^-1062 + εc Q`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

theorem two_pow_ne_zero' (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)

theorem two_pow_ne_top' (k : ℕ) : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)

/-- `2^a · 2^-b = 2^-(b − a)` for `a ≤ b`. -/
theorem two_pow_mul_inv {a b : ℕ} (h : a ≤ b) : (2 : ℝ≥0∞) ^ a * (2 ^ b)⁻¹ = (2 ^ (b - a))⁻¹ := by
  have hb : (2 : ℝ≥0∞) ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hb, ENNReal.mul_inv (Or.inl (two_pow_ne_zero' a)) (Or.inl (two_pow_ne_top' a)), ← mul_assoc,
    ENNReal.mul_inv_cancel (two_pow_ne_zero' a) (two_pow_ne_top' a), one_mul]

/-- `2^-b ≤ 2^-a` for `a ≤ b`. -/
theorem two_pow_inv_le {a b : ℕ} (h : a ≤ b) : ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 ^ a)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) h)

/-- `2 · 2^-b = 2^-(b − 1)`. -/
theorem two_mul_two_pow_inv {b : ℕ} (h : 1 ≤ b) : (2 : ℝ≥0∞) * (2 ^ b)⁻¹ = (2 ^ (b - 1))⁻¹ := by
  simpa using two_pow_mul_inv (a := 1) h

theorem natCast_le_two_pow {N k : ℕ} (h : N ≤ 2 ^ k) : (N : ℝ≥0∞) ≤ 2 ^ k := by
  exact_mod_cast h

/-- **The leaves' collisions** at `N ≤ 2^23` leaves: at most `2^-1041`. -/
theorem leafBound_le {N : ℕ} (hN : N ≤ 2 ^ 23) : leafBound N ≤ (2 ^ 1041)⁻¹ := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ 23 := natCast_le_two_pow hN
  have h4 : ((N * (3 + 1) : ℕ) : ℝ≥0∞) ≤ 2 ^ 25 := natCast_le_two_pow (by
    calc N * (3 + 1) ≤ 2 ^ 23 * 4 := Nat.mul_le_mul_right _ hN
      _ = 2 ^ 25 := by norm_num)
  have h4' : ((0 + N * (3 + 1) : ℕ) : ℝ≥0∞) ≤ 2 ^ 25 := by rw [zero_add]; exact h4
  unfold leafBound pBlock
  calc (N : ℝ≥0∞) ^ 2 * (2 ^ 1088)⁻¹ + 2 * ((N * (3 + 1) : ℕ) : ℝ≥0∞) * ((0 + N * (3 + 1) : ℕ) : ℝ≥0∞) / 2 ^ 1600
      ≤ (2 ^ 23) ^ 2 * (2 ^ 1088)⁻¹ + 2 * 2 ^ 25 * 2 ^ 25 / 2 ^ 1600 := by gcongr
    _ = (2 ^ 1042)⁻¹ + (2 ^ 1549)⁻¹ := by
        have e1 : ((2 : ℝ≥0∞) ^ 23) ^ 2 * (2 ^ 1088)⁻¹ = (2 ^ 1042)⁻¹ := by
          rw [← pow_mul, two_pow_mul_inv (a := 23 * 2) (b := 1088) (by norm_num)]
        have e2 : (2 : ℝ≥0∞) * 2 ^ 25 * 2 ^ 25 / 2 ^ 1600 = (2 ^ 1549)⁻¹ := by
          rw [div_eq_mul_inv, show (2 : ℝ≥0∞) * 2 ^ 25 * 2 ^ 25 = 2 ^ 51 by ring,
            two_pow_mul_inv (a := 51) (b := 1600) (by norm_num)]
        rw [e1, e2]
    _ ≤ (2 ^ 1042)⁻¹ + (2 ^ 1042)⁻¹ := add_le_add le_rfl (two_pow_inv_le (a := 1042) (b := 1549) (by norm_num))
    _ = (2 ^ 1041)⁻¹ := by rw [← two_mul, two_mul_two_pow_inv (b := 1042) (by norm_num)]

/-- **WP-H's cost a call** at `N ≤ 2^23` leaves and `pBlock`: at most `2^-1063`. -/
theorem hybBeta_le {N : ℕ} (hN : N ≤ 2 ^ 23) [Fintype KeccakState] :
    hybBeta KeccakState N 3 pBlock (2 ^ 1344) ≤ (2 ^ 1063)⁻¹ := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ 23 := natCast_le_two_pow hN
  have h3 : (3 : ℝ≥0∞) * (2 ^ 1600)⁻¹ ≤ (2 ^ 1088)⁻¹ :=
    calc (3 : ℝ≥0∞) * (2 ^ 1600)⁻¹ ≤ 2 ^ 2 * (2 ^ 1600)⁻¹ := by gcongr; norm_num
      _ = (2 ^ 1598)⁻¹ := two_pow_mul_inv (a := 2) (b := 1600) (by norm_num)
      _ ≤ (2 ^ 1088)⁻¹ := two_pow_inv_le (a := 1088) (b := 1598) (by norm_num)
  have hF : (((2 ^ 1344 : ℕ) : ℝ≥0∞))⁻¹ ≤ (2 ^ 1088)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact two_pow_inv_le (a := 1088) (b := 1344) (by norm_num)
  unfold hybBeta pBlock
  rw [card_keccakState, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  calc (N : ℝ≥0∞) * ((2 ^ 1088)⁻¹ + 3 * (2 ^ 1600)⁻¹) + N * (3 * (2 ^ 1600)⁻¹ + (((2 ^ 1344 : ℕ) : ℝ≥0∞))⁻¹)
      ≤ 2 ^ 23 * ((2 ^ 1088)⁻¹ + (2 ^ 1088)⁻¹) + 2 ^ 23 * ((2 ^ 1088)⁻¹ + (2 ^ 1088)⁻¹) := by gcongr
    _ = 2 ^ 25 * (2 ^ 1088)⁻¹ := by ring
    _ = (2 ^ 1063)⁻¹ := two_pow_mul_inv (a := 25) (b := 1088) (by norm_num)

/-- **The Merkle part of Theorems 1 and 5 in numbers**: at `N ≤ 2^23` leaves,
`2 · merkleTerm ≤ 2^-1040 + (Q + Qp) · 2^-1062`. -/
theorem two_merkleTerm_le (L : Layout) (hN : nLeaves L ≤ 2 ^ 23) (Qp Q : ℕ) :
    2 * merkleTerm L (leafBound (nLeaves L)) pBlock Qp Q ≤
      (2 ^ 1040)⁻¹ + ((Q + Qp : ℕ) : ℝ≥0∞) * (2 ^ 1062)⁻¹ := by
  unfold merkleTerm
  calc 2 * (leafBound (nLeaves L) + ((Q + Qp : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pBlock (2 ^ 1344))
      ≤ 2 * ((2 ^ 1041)⁻¹ + ((Q + Qp : ℕ) : ℝ≥0∞) * (2 ^ 1063)⁻¹) := by
        gcongr
        · exact leafBound_le hN
        · exact hybBeta_le hN
    _ = 2 * (2 ^ 1041)⁻¹ + ((Q + Qp : ℕ) : ℝ≥0∞) * (2 * (2 ^ 1063)⁻¹) := by ring
    _ = (2 ^ 1040)⁻¹ + ((Q + Qp : ℕ) : ℝ≥0∞) * (2 ^ 1062)⁻¹ := by
        rw [two_mul_two_pow_inv (b := 1041) (by norm_num), two_mul_two_pow_inv (b := 1063) (by norm_num)]

theorem nLeaves_wLayout : nLeaves wLayout = 2 ^ 21 := rfl

theorem nLeaves_tLayout : nLeaves tLayout = 2 ^ 23 := rfl

end

end V5zCore.PlainZkTable
