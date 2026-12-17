-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): `deployedBound5` evaluated.
import SoundPcs5.Final5

/-!
# `deployedBound5`, evaluated

**`deployedBound5_le`**: for `N = Q + 2^21 ≤ 2^100`, `deployedBound5 Q ≤ N · 2^-126`. Each opening term is at most
`N (2^-128 + 5 · 2^-156)`, each binding term `N (δc + 2 · 2^-156)` (`δc 26 ≤ 2^-166`, `δc 28 ≤ 2^-169`), the chain
`N (2^-164 + 8 · 2^-156)`; the sum of the constants is below `4 · 2^-128`. As `Q/ε`: about `126.4` bits (the three
opening terms, `2^-128` a query each, dominate; `N ≈ Q` for `Q ≫ 2^21`).
-/

open NNReal
open scoped ENNReal

namespace SoundPcs5

open SoundPcs WhirBridge WhirBridge.Pcs

/-- An inverse power of two, as a non-negative real. -/
theorem inv_two_pow_eq (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ k = ((1 / 2 ^ k : ℝ≥0) : ℝ≥0∞) := by
  rw [one_div, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_two, ENNReal.inv_pow]

theorem div_two_pow_eq (c : ℕ) (k : ℕ) : (c : ℝ≥0∞) / 2 ^ k = (((c : ℝ≥0) / 2 ^ k : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_two, ENNReal.coe_natCast]

set_option maxRecDepth 100000 in
/-- **`deployedBound5`, evaluated**: at most `N · 2^-126` for `N = Q + 2^21 ≤ 2^100`. -/
theorem deployedBound5_le (Q : ℕ) (hN : Q + 2 ^ 21 ≤ 2 ^ 100) :
    deployedBound5 Q ≤ ((Q + 2 ^ 21 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 := by
  set y : ℝ≥0∞ := ((Q + 2 ^ 21 : ℕ) : ℝ≥0∞) with hy
  have hle : ∀ m : ℕ, m ≤ Q + 2 ^ 21 → ((m : ℕ) : ℝ≥0∞) ≤ y := fun m hm => by rw [hy]; exact Nat.cast_le.mpr hm
  have hle100 : ∀ m : ℕ, m ≤ Q + 2 ^ 21 → ((m : ℕ) : ℝ≥0∞) ≤ ((2 ^ 100 : ℕ) : ℝ≥0∞) := fun m hm =>
    Nat.cast_le.mpr (hm.trans hN)
  -- One opening term.
  have hop : ∀ x : ℕ, x + 10122 ≤ Q + 2 ^ 21 →
      openingBound x ≤ y * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((5 * 2 ^ 100 : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    intro x hx
    unfold openingBound
    gcongr
    · exact hle _ hx
    · have h : x + 10122 ≤ 2 ^ 100 := by omega
      exact Nat.cast_le.mpr h
  -- One binding term.
  have hNall : Nall Q ≤ Q + 2 ^ 21 := by simp only [Nall, N₀]; omega
  have hbind : ∀ n : ℕ, ∀ c : ℝ≥0∞, δc n ≤ c →
      bindTerm n Q ≤ y * (c + ((2 * 2 ^ 100 : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    intro n c hc
    unfold bindTerm
    rw [mul_add y c]
    gcongr
    · exact hle _ hNall
    · rw [Nat.cast_mul, mul_div_assoc]
      gcongr
      · exact hle _ hNall
      · have h : Nall Q + 1 ≤ 2 * 2 ^ 100 := by omega
        exact Nat.cast_le.mpr h
  have hchain : ((Nall Q : ℕ) : ℝ≥0∞) * (((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞) + 8 * ((Nall Q : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      y * (((1 / 2 ^ 164 : ℝ≥0) : ℝ≥0∞) + ((8 * 2 ^ 100 : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    gcongr
    · exact hle _ hNall
    · have := hle100 _ hNall
      calc 8 * ((Nall Q : ℕ) : ℝ≥0∞) ≤ 8 * ((2 ^ 100 : ℕ) : ℝ≥0∞) := by gcongr
        _ = ((8 * 2 ^ 100 : ℕ) : ℝ≥0∞) := by push_cast; ring
  have h26 := hbind 26 _ δc_26
  have h28 := hbind 28 _ δc_28
  have ho1 := hop (N₀ Q) (by simp only [N₀]; omega)
  have ho2 := hop (N₀ Q + 10150) (by simp only [N₀]; omega)
  have ho3 := hop (N₀ Q + 10150 + 10150) (by simp only [N₀]; omega)
  unfold deployedBound5
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ho1 ho2) ho3) h26) h28) hchain).trans ?_
  simp only [← mul_add]
  gcongr
  -- The constants.
  simp only [inv_two_pow_eq, div_two_pow_eq, ← ENNReal.coe_add]
  exact_mod_cast (show ((1 / 2 ^ 128 + (5 * 2 ^ 100 : ℕ) / 2 ^ 256 : ℝ≥0) +
      (1 / 2 ^ 128 + (5 * 2 ^ 100 : ℕ) / 2 ^ 256) + (1 / 2 ^ 128 + (5 * 2 ^ 100 : ℕ) / 2 ^ 256) +
      (1 / 2 ^ 166 + (2 * 2 ^ 100 : ℕ) / 2 ^ 256) + (1 / 2 ^ 169 + (2 * 2 ^ 100 : ℕ) / 2 ^ 256) +
      (1 / 2 ^ 164 + (8 * 2 ^ 100 : ℕ) / 2 ^ 256) : ℝ≥0) ≤ 1 / 2 ^ 126 by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num)

end SoundPcs5
