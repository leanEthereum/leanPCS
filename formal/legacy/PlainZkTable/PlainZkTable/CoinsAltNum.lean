-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the numbers).
import PlainZkTable.CoinsAltCost
import PlainZkTable.CoinsAltFail

/-!
# The coins' cost at the deployed sizes

* **`εmid_add_εtail_le`**: at most `2^28` edges and `n ≤ 28` variables (`q0 n ≤ 256`), the middle's and the tail's
  costs are at most `2^-150` (every term at most `2^28 · 2^-192` times a small count, the capacity terms far
  smaller).
* **`q0_26`, `q0_28`**: level 0's query counts at `2^26` and `2^28` words, `224` and `225`.
* **`fail_add_le`**: with the failed proof of work, `2^-149`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Protocol
open PcsQuotient WhirView
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

noncomputable section

theorem inv_two_pow_le {b c : ℕ} (h : c ≤ b) : ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ c)⁻¹ :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) h)

/-- The unit: `2^28 · 2^-192 = 2^-164`. -/
abbrev t0 : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 164)⁻¹

theorem cast_lb : (((2 ^ 28 : ℕ)) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 28 := by rw [Nat.cast_pow, Nat.cast_ofNat]

theorem lb_pmax : (((2 ^ 28 : ℕ)) : ℝ≥0∞) * pmax = t0 := by
  rw [cast_lb, pmax_eq, show (192 : ℕ) = 28 + 164 by norm_num, two_pow_mul_inv]

theorem lb_nInv : (((2 ^ 28 : ℕ)) : ℝ≥0∞) * nInv ≤ t0 := by
  rw [← lb_pmax]; gcongr; exact nInv_le_pmax

theorem δq_lb : δq (2 ^ 28) ≤ 2 * t0 := by
  unfold δq
  calc _ ≤ t0 + t0 := add_le_add lb_pmax.le lb_nInv
    _ = 2 * t0 := by ring

/-- The capacity terms: `(2^28 + 1) 2^-576 + 2^28 · 2^-1600 ≤ 2^-546`. -/
theorem cap_lb : ((((2 ^ 28 : ℕ)) : ℝ≥0∞) + 1) * pcap + (((2 ^ 28 : ℕ)) : ℝ≥0∞) * nInv ≤ ((2 : ℝ≥0∞) ^ 546)⁻¹ := by
  have h1 : ((((2 ^ 28 : ℕ)) : ℝ≥0∞) + 1) * pcap ≤ ((2 : ℝ≥0∞) ^ 547)⁻¹ := by
    calc _ ≤ (2 : ℝ≥0∞) ^ 29 * ((2 : ℝ≥0∞) ^ (29 + 547))⁻¹ := by
          rw [pcap]
          gcongr
          rw [show (2 : ℝ≥0∞) ^ 29 = ((2 ^ 29 : ℕ) : ℝ≥0∞) by rw [Nat.cast_pow, Nat.cast_ofNat], ← Nat.cast_succ]
          exact_mod_cast (by norm_num : 2 ^ 28 + 1 ≤ 2 ^ 29)
      _ = _ := two_pow_mul_inv _ _
  have h2 : (((2 ^ 28 : ℕ)) : ℝ≥0∞) * nInv ≤ ((2 : ℝ≥0∞) ^ 547)⁻¹ := by
    calc _ = (2 : ℝ≥0∞) ^ 28 * ((2 : ℝ≥0∞) ^ (28 + 1572))⁻¹ := by rw [cast_lb, nInv_eq]
      _ = ((2 : ℝ≥0∞) ^ 1572)⁻¹ := two_pow_mul_inv _ _
      _ ≤ _ := inv_two_pow_le (by norm_num)
  calc _ ≤ ((2 : ℝ≥0∞) ^ 547)⁻¹ + ((2 : ℝ≥0∞) ^ 547)⁻¹ := add_le_add h1 h2
    _ = (2 : ℝ≥0∞) ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 546))⁻¹ := by rw [pow_one, two_mul]
    _ = _ := two_pow_mul_inv _ _

/-- **The middle's and the tail's costs at `2^28` edges**: at most `2^-150`. -/
theorem εmid_add_εtail_le (n : ℕ) (hn : n ≤ 28) (hq0 : q0 n ≤ 256) :
    εmid n (2 ^ 28) + εtail n (2 ^ 28) ≤ ((2 : ℝ≥0∞) ^ 150)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≤ 28 := by exact_mod_cast hn
  have hr : ((82 + 24 * n) / KeccakHash.rate + 1 : ℕ) ≤ 7 := by
    have : (82 + 24 * n) / KeccakHash.rate ≤ 6 := by unfold KeccakHash.rate; omega
    omega
  have hr' : (((82 + 24 * n) / KeccakHash.rate + 1 : ℕ) : ℝ≥0∞) ≤ 7 := by exact_mod_cast hr
  have hc : (((n - 6) + q0 n : ℕ) : ℝ≥0∞) ≤ 278 := by exact_mod_cast (by omega : (n - 6) + q0 n ≤ 278)
  have hcap := cap_lb
  have h17 : (2 : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 546)⁻¹ ≤ t0 := by
    rw [show (546 : ℕ) = 17 + 529 by norm_num, two_pow_mul_inv]
    exact inv_two_pow_le (by norm_num)
  have hcap0 : ((2 : ℝ≥0∞) ^ 546)⁻¹ ≤ t0 := inv_two_pow_le (by norm_num)
  have hmid : εmid n (2 ^ 28) ≤ 28 * t0 + 28 * t0 + (t0 + t0 + (7 * (2 * t0) + 7 * (2 * t0))) := by
    unfold εmid
    gcongr
    all_goals first | exact lb_pmax.le | exact lb_nInv | exact δq_lb
  have htail : εtail n (2 ^ 28) ≤ 278 * (2 * t0) + t0 + t0 := by
    unfold εtail
    gcongr
    · exact δq_lb
    · exact (mul_le_mul' le_rfl hcap).trans h17
    · exact hcap.trans hcap0
  calc _ ≤ (28 * t0 + 28 * t0 + (t0 + t0 + (7 * (2 * t0) + 7 * (2 * t0)))) + (278 * (2 * t0) + t0 + t0) :=
        add_le_add hmid htail
    _ = 644 * t0 := by ring
    _ ≤ 2 ^ 10 * t0 := by gcongr; norm_num
    _ = ((2 : ℝ≥0∞) ^ 154)⁻¹ := by rw [t0, show (164 : ℕ) = 10 + 154 by norm_num, two_pow_mul_inv]
    _ ≤ _ := inv_two_pow_le (by norm_num)

/-- Level 0's query count at `2^26` words. -/
theorem q0_26 : q0 26 = 224 := by decide

/-- Level 0's query count at `2^28` words. -/
theorem q0_28 : q0 28 = 225 := by decide

/-- **With the failed proof of work**: `2^-149`. -/
theorem fail_add_le (n : ℕ) (hn : n ≤ 28) (hq0 : q0 n ≤ 256) (ε0 ε1 : ℝ≥0∞) :
    δfail + (ε0 + ε1 + (εmid n (2 ^ 28) + εtail n (2 ^ 28))) ≤ ε0 + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹ := by
  calc _ = ε0 + ε1 + (δfail + (εmid n (2 ^ 28) + εtail n (2 ^ 28))) := by ring
    _ ≤ ε0 + ε1 + (((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹) := by
        gcongr
        · exact δfail_le.trans (inv_two_pow_le (by norm_num))
        · exact εmid_add_εtail_le n hn hq0
    _ = _ := by
        have h2 : ((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ = ((2 : ℝ≥0∞) ^ 149)⁻¹ := by
          rw [← two_mul, ← two_pow_mul_inv 1 149, pow_one]
        rw [h2]

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.fail_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fail_add_le

end V5zCore.PlainZkTable.CoinsAlt
