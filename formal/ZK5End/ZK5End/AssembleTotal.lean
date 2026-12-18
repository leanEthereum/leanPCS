-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the assembly's numbers): the two steps' errors in closed form, for `V5z.End.zkBound_le`.
import ZK5End.AssembleBound
import ZK5End.WFilterConf

/-!
# The two steps' errors in closed form (`steps_le`)

For a distinguisher of `Q ≤ 2^64` calls, with `A = Q + 2^46`:

  `ζW εOneW Q + (εOneT (4 Q + QrTW) + δT) ≤ A · 2^-119 + A² · 2^-195 + 2^-125`.

The linear term is the grinding of `λ` (`PreLam`'s `(Q + 1)` factor) charged on every call of the reductions after
the tested table's commitment and before its claim, both steps: `4 Q + QrWT`, `4 Q + QrTW` calls (`< 4 Q + 2^47`),
four times each at `2^-124`. In `T`'s step these calls include `W`'s opening and the index's opening (about `2^45`
calls each, mostly the proofs of work), hence the floor `2^46 · 2^-119 = 2^-73` at `Q = 0`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open V5z.StepWT V5z.StepWT.GlueW
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Assemble

noncomputable section

/-- `Q + 2^46`. -/
abbrev AQ (Q : ℕ) : ℝ≥0∞ := (Q : ℝ≥0∞) + 2 ^ 46

theorem calls_le_AQ {Q Qr : ℕ} (h : Qr < 2 ^ 47) {c : ℕ} (hc : c ≤ 2 ^ 30) :
    ((4 * Q + Qr : ℕ) : ℝ≥0∞) + c ≤ 4 * AQ Q := by
  have : 4 * Q + Qr + c ≤ 4 * (Q + 2 ^ 46) := by omega
  calc ((4 * Q + Qr : ℕ) : ℝ≥0∞) + c = ((4 * Q + Qr + c : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((4 * (Q + 2 ^ 46) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
    _ = 4 * AQ Q := by push_cast; ring

/-- **One step's `AdaptOne` error** at `4 Q + Qr` calls: at most `4 A · 2^-122 + 16 A² · 2^-200`. -/
theorem εOne_at_le {Q Qr : ℕ} (h : Qr < 2 ^ 47) {e : ℝ≥0∞}
    (he : e ≤ (((4 * Q + Qr : ℕ) : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ +
      yN (4 * Q + Qr) ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹) :
    e ≤ 4 * AQ Q * hw ^ 122 + (4 * AQ Q) ^ 2 * hw ^ 200 := by
  refine he.trans ?_
  rw [inv_two_pow, inv_two_pow]
  refine add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' (pow_le_pow_left₀ (by positivity) ?_ 2) le_rfl)
  · exact_mod_cast calls_le_AQ (Q := Q) h (c := 2) (by norm_num)
  · show ((4 * Q + Qr : ℕ) : ℝ≥0∞) + 2 ^ 30 ≤ 4 * AQ Q
    exact_mod_cast calls_le_AQ (Q := Q) h (c := 2 ^ 30) le_rfl

theorem sub_two_pow (n : ℕ) : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by
  rw [pow_succ]; omega

theorem cInv_eq : V5zCore.PlainZkTable.Emulate.cInv KeccakState (2 ^ 1599) = hw ^ 1599 := by
  unfold V5zCore.PlainZkTable.Emulate.cInv
  rw [card_keccakState, show (1600 : ℕ) = 1599 + 1 from rfl, sub_two_pow, Nat.cast_pow, Nat.cast_ofNat,
    inv_two_pow]

/-- **`W`'s step's emulation terms**: at most `2^-128` for `M ≤ 2^67`. -/
theorem emu_le {M : ℕ} (hM : M ≤ 2 ^ 67) :
    2 * (M : ℝ≥0∞) * ((4 * 2 ^ height tLayout.n : ℕ) * V5zCore.PlainZkTable.Emulate.cInv KeccakState (2 ^ 1599)) +
      ((if M + cW ≤ 2 ^ 1599 then 0 else 1) + κW (ρW 0) M) ≤ hw ^ 128 := by
  have hc := cW_lt
  rw [if_pos (by omega), zero_add, cInv_eq]
  have hM' : (M : ℝ≥0∞) ≤ 2 ^ 67 := by exact_mod_cast hM
  have h4 : ((4 * 2 ^ height tLayout.n : ℕ) : ℝ≥0∞) = 2 ^ 25 := by
    rw [show height tLayout.n = 23 from rfl]; norm_num
  rw [h4]
  have h1 : 2 * (M : ℝ≥0∞) * (2 ^ 25 * hw ^ 1599) ≤ hw ^ 129 :=
    calc 2 * (M : ℝ≥0∞) * (2 ^ 25 * hw ^ 1599) ≤ 2 * 2 ^ 67 * (2 ^ 25 * hw ^ 1599) := by gcongr
      _ = 2 ^ 93 * hw ^ (1506 + 93) := by ring
      _ = hw ^ 1506 := two_pow_mul_hw' 1506 93
      _ ≤ hw ^ 129 := hw_le (by norm_num)
  have h2 : κW (ρW 0) M ≤ hw ^ 129 := by
    refine (κW_ρW0_le M).trans ?_
    calc ((M : ℝ≥0∞) + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486)
        ≤ (2 ^ 67 + 2 ^ 67) * (hw ^ 486 + hw ^ 486) :=
          mul_le_mul' (add_le_add hM' (pow_le_pow_right₀ (by norm_num) (by norm_num)))
            (add_le_add (hw_le (by norm_num)) le_rfl)
      _ = 2 ^ 69 * hw ^ (417 + 69) := by ring
      _ = hw ^ 417 := two_pow_mul_hw' 417 69
      _ ≤ hw ^ 129 := hw_le (by norm_num)
  calc _ ≤ hw ^ 129 + hw ^ 129 := add_le_add h1 h2
    _ = 2 ^ 1 * hw ^ (128 + 1) := by ring
    _ = hw ^ 128 := two_pow_mul_hw' 128 1

/-- **The two steps' errors**, `Q ≤ 2^64`: at most `(Q + 2^46) 2^-119 + (Q + 2^46)² 2^-195 + 2^-126`. -/
theorem steps_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    ζW εOneW Q + (εOneT (4 * Q + QrTW) + δT) ≤
      AQ Q * ((2 : ℝ≥0∞) ^ 119)⁻¹ + AQ Q ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 125)⁻¹ := by
  have hW := εOne_at_le QrWT_lt (εOneW_le (4 * Q + QrWT))
  have hT := εOne_at_le QrTW_lt (εOneT_le (4 * Q + QrTW))
  have hE := emu_le (M := 4 * Q + QrWT) (by have := QrWT_lt; omega)
  have hδ : δT ≤ hw ^ 127 := δT_le
  unfold ζW epsW
  simp only [inv_two_pow]
  calc _ ≤ (4 * AQ Q * hw ^ 122 + (4 * AQ Q) ^ 2 * hw ^ 200) + 2 * hw ^ 128 + hw ^ 127 +
        ((4 * AQ Q * hw ^ 122 + (4 * AQ Q) ^ 2 * hw ^ 200) + hw ^ 127) := by
        gcongr
    _ = AQ Q * (2 ^ 3 * hw ^ (119 + 3)) + AQ Q ^ 2 * (2 ^ 5 * hw ^ (195 + 5)) +
        (2 ^ 1 * hw ^ (127 + 1) + 2 * hw ^ 127) := by ring
    _ = AQ Q * hw ^ 119 + AQ Q ^ 2 * hw ^ 195 + (hw ^ 127 + 2 * hw ^ 127) := by
        rw [two_pow_mul_hw', two_pow_mul_hw', two_pow_mul_hw']
    _ ≤ AQ Q * hw ^ 119 + AQ Q ^ 2 * hw ^ 195 + hw ^ 125 := by
        refine add_le_add le_rfl ?_
        calc hw ^ 127 + 2 * hw ^ 127 = 3 * hw ^ (125 + 2) := by ring
          _ ≤ hw ^ 125 := c_mul_hw_le 125 2 (by norm_num)

end

end V5z.Assemble

/-- info: 'V5z.Assemble.steps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.steps_le
