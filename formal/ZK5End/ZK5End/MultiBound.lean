-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the chain's error in closed form, and zero knowledge for several proofs given a
-- bound on one simulated proof's bad programming.
import ZK5End.MultiChain

/-!
# The error in closed form

For `k` requests and `Q` calls with `N = 2 Q + k · 2^32 ≤ 2^64`:

* the emulation's error `eD k Q β ≤ 2^-111` once `β ≤ 2^-300` (`eD_le`): a fresh answer on a programmed output,
  `(Q + k Csim) · k Pmax / (2^1600 − Lmx) ≤ 2^-1400`, and the flag, `(Q + k (Csim + Pmax)) β`;
* each step's pre-proof error `ζPre (Q + i Creal) (Q + k Csim)` at most `ζPre`'s closed form at `N` (`ζPre_le`,
  `Creal + Csim < 2^32`);
* **`ζMulti k Q = k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`** (and `1` past `N ≤ 2^64`).

**`zeroKnowledgeMulti_of_flag`**: given `WiringCheck5` and a bound `βf N ≤ 2^-300` on one simulated proof's bad
programming from states of at most `N ≤ 2^127` edges (`FlagCall`), `ZeroKnowledgeMulti5 … ζMulti`.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Assemble (hw inv_two_pow hw_le two_pow_mul_hw' c_mul_hw_le)
open V5zCore.PlainZkTable.Emulate (cInv)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The error for several proofs**: `k` times the pre-proof theorem's closed form at `N = 2 Q + k · 2^32`, its
`2^-109` raised to `2^-108` for the emulation; `1` when `N > 2^64`. -/
def ζMulti (k Q : ℕ) : ℝ≥0∞ :=
  if 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64 then
    (k : ℝ≥0∞) * ((((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
      (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 108)⁻¹)
  else 1

theorem nums : Creal = 1266385798 ∧ Csim = 1224442758 ∧ Pmax = 41943040 := ⟨Creal_eq, Csim_eq, Pmax_eq⟩

theorem Lmx_le {k Q : ℕ} (h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64) : Lmx k Q ≤ 2 ^ 100 := by
  obtain ⟨h1, h2, h3⟩ := nums
  unfold Lmx L0 Qd Cm
  rw [h1, h2, h3]
  omega

theorem N_le {k Q : ℕ} (h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64) : L0 k Q + (Q + (Csim + Pmax) * k) ≤ 2 ^ 100 := by
  obtain ⟨h1, h2, h3⟩ := nums
  unfold L0 Cm
  rw [h1, h2, h3]
  omega

theorem Lmx_lt {k Q : ℕ} (h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64) : Lmx k Q < Fintype.card KeccakState := by
  rw [MerkleHide.KeccakLeaf.card_keccakState]
  have := Lmx_le h
  omega

theorem cInv_le {L : ℕ} (hL : L ≤ 2 ^ 100) : cInv KeccakState L ≤ hw ^ 1599 := by
  rw [← inv_two_pow]
  refine ENNReal.inv_le_inv.2 ?_
  rw [MerkleHide.KeccakLeaf.card_keccakState]
  have : 2 ^ 1599 ≤ 2 ^ 1600 - L := by omega
  exact_mod_cast this

/-- **The emulation's error** is at most `2^-111`. -/
theorem eD_le {k Q : ℕ} (h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64) {β : ℝ≥0∞} (hβ : β ≤ hw ^ 300) :
    eD k Q β ≤ hw ^ 111 := by
  obtain ⟨h1, h2, h3⟩ := nums
  have hQd : ((Qd k Q : ℕ) : ℝ≥0∞) ≤ 2 ^ 65 := by
    unfold Qd; rw [h2]; exact_mod_cast (show Q + k * 1224442758 ≤ 2 ^ 65 by omega)
  have hKP : ((k * Pmax : ℕ) : ℝ≥0∞) ≤ 2 ^ 58 := by
    rw [h3]; exact_mod_cast (show k * 41943040 ≤ 2 ^ 58 by omega)
  have hF : ((Q + (Csim + Pmax) * k : ℕ) : ℝ≥0∞) ≤ 2 ^ 65 := by
    rw [h2, h3]; exact_mod_cast (show Q + (1224442758 + 41943040) * k ≤ 2 ^ 65 by omega)
  have hc := cInv_le (Lmx_le h)
  unfold eD
  have t1 : ((Qd k Q : ℕ) : ℝ≥0∞) * (((k * Pmax : ℕ) : ℝ≥0∞) * cInv KeccakState (Lmx k Q)) ≤ hw ^ 112 :=
    calc _ ≤ 2 ^ 65 * (2 ^ 58 * hw ^ (1476 + 123)) := mul_le_mul' hQd (mul_le_mul' hKP hc)
      _ = 2 ^ 123 * hw ^ (1476 + 123) := by ring
      _ = hw ^ 1476 := two_pow_mul_hw' 1476 123
      _ ≤ hw ^ 112 := hw_le (by norm_num)
  have t2 : ((Q + (Csim + Pmax) * k : ℕ) : ℝ≥0∞) * β ≤ hw ^ 112 :=
    calc _ ≤ 2 ^ 65 * hw ^ (235 + 65) := mul_le_mul' hF hβ
      _ = hw ^ 235 := two_pow_mul_hw' 235 65
      _ ≤ hw ^ 112 := hw_le (by norm_num)
  calc _ ≤ hw ^ 112 + hw ^ 112 := add_le_add t1 t2
    _ = 2 ^ 1 * hw ^ (111 + 1) := by ring
    _ = hw ^ 111 := two_pow_mul_hw' 111 1

/-- The pre-proof closed form, monotone. -/
def Bpre (M : ℕ) : ℝ≥0∞ :=
  ((M : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ + ((M : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ +
    ((2 : ℝ≥0∞) ^ 109)⁻¹

theorem Bpre_mono {M M' : ℕ} (h : M ≤ M') : Bpre M ≤ Bpre M' := by
  unfold Bpre
  have : (M : ℝ≥0∞) ≤ M' := by exact_mod_cast h
  gcongr

/-- **One step's error** at most the closed form at `N = 2 Q + k · 2^32`, `2^-109` raised to `2^-108`. -/
theorem stepErr_le (hW : C5.WiringCheck5) {k Q : ℕ} (h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64) {β : ℝ≥0∞}
    (hβ : β ≤ hw ^ 300) {i : ℕ} (hi : i < k) :
    stepErr k Q β i ≤ (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
      (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 108)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := nums
  have hM : Qd k Q + (Q + i * Creal) ≤ 2 * Q + k * 2 ^ 32 := by
    unfold Qd
    rw [h1, h2]
    have : i * 1266385798 ≤ k * 1266385798 := Nat.mul_le_mul_right _ hi.le
    omega
  have hz := V5z.ζPre_le hW (Q + i * Creal) (Qd k Q) (hM.trans h)
  have hz' : V5z.ζPre (Q + i * Creal) (Qd k Q) ≤ Bpre (2 * Q + k * 2 ^ 32) :=
    hz.trans (Bpre_mono hM)
  have he := eD_le h hβ
  unfold stepErr
  unfold Bpre at hz'
  rw [inv_two_pow, inv_two_pow, inv_two_pow] at hz' ⊢
  set A := (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) * hw ^ 119 +
    (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * hw ^ 195
  calc eD k Q β + V5z.ζPre (Q + i * Creal) (Qd k Q) + eD k Q β ≤ hw ^ 111 + (A + hw ^ 109) + hw ^ 111 :=
        add_le_add (add_le_add he hz') he
    _ = A + (hw ^ 109 + 2 ^ 1 * hw ^ (110 + 1)) := by ring
    _ = A + (hw ^ 109 + hw ^ 110) := by rw [two_pow_mul_hw']
    _ ≤ A + (hw ^ 109 + hw ^ 109) := add_le_add_right (add_le_add_right (hw_le (by norm_num)) _) _
    _ = A + 2 ^ 1 * hw ^ (108 + 1) := by ring
    _ = A + hw ^ 108 := by rw [two_pow_mul_hw']

/-- **Zero knowledge for several proofs, given a bound on one simulated proof's bad programming.** -/
theorem zeroKnowledgeMulti_of_flag [SampleableType (Fin wLayout.maskDim → K)]
    [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (hW : C5.WiringCheck5) (βf : ℕ → ℝ≥0∞)
    (hF : ∀ N, N ≤ 2 ^ 127 → FlagCall (βf N) N) (hβ : ∀ N, N ≤ 2 ^ 127 → βf N ≤ hw ^ 300) :
    ZeroKnowledgeMulti5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζMulti := by
  intro A k Q hk hQ
  by_cases h : 2 * Q + k * 2 ^ 32 ≤ 2 ^ 64
  · have hN := N_le h
    have hc := chain hW A hQ hk (hF _ (hN.trans (by norm_num))) le_rfl (Lmx_lt h)
    have hsum : ∑ i ∈ Finset.range k, stepErr k Q (βf (L0 k Q + (Q + (Csim + Pmax) * k))) i ≤ ζMulti k Q := by
      unfold ζMulti
      rw [if_pos h]
      calc _ ≤ ∑ _i ∈ Finset.range k, ((((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
              (((2 * Q + k * 2 ^ 32 : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 108)⁻¹) :=
            Finset.sum_le_sum fun i hi ↦ stepErr_le hW h (hβ _ (hN.trans (by norm_num)))
              (Finset.mem_range.1 hi)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact within_mono hc hsum
  · have h1 : ζMulti k Q = 1 := by unfold ζMulti; rw [if_neg h]
    rw [h1]
    exact ⟨(prEvent_le_one _).trans le_add_self, (prEvent_le_one _).trans le_add_self⟩

end

end V5z.Multi
