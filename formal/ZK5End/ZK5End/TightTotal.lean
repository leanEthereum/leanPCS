-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the assembly's numbers, tight): `AssembleTotal`'s `steps_le` at the tight reductions' calls
-- (`TightSteps`: `QrTWT`, `QrWTT < 2^31`), for `V5z.End.zkBound_le'`.
import ZK5End.AssembleTotal
import ZK5End.TightSteps

/-!
# The two steps' errors in closed form, tight (`steps_le'`)

For a distinguisher of `Q ≤ 2^64` calls, with `A' = Q + 2^30`:

  `ζWT εOneW Q + (εOneT (4 Q + QrTWT) + δT) ≤ A' · 2^-119 + A'² · 2^-195 + 2^-125`.

As in `steps_le`, the linear term is the grinding of `λ` charged on the reductions' calls, now counted tight
(`QrTWT = 1,066,763,062`, `QrWTT = 1,361,150,826`, both `< 2^31`): the floor at `Q = 0` is `2^30 · 2^-119 = 2^-89`
(against `2^-73` at `QrTW`, `QrWT < 2^47`).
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

/-- `Q + 2^30`. -/
abbrev AQ' (Q : ℕ) : ℝ≥0∞ := (Q : ℝ≥0∞) + 2 ^ 30

theorem calls_le_AQ' {Q Qr : ℕ} (h : Qr < 2 ^ 31) {c : ℕ} (hc : c ≤ 2 ^ 30) :
    ((4 * Q + Qr : ℕ) : ℝ≥0∞) + c ≤ 4 * AQ' Q := by
  have : 4 * Q + Qr + c ≤ 4 * (Q + 2 ^ 30) := by omega
  calc ((4 * Q + Qr : ℕ) : ℝ≥0∞) + c = ((4 * Q + Qr + c : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((4 * (Q + 2 ^ 30) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
    _ = 4 * AQ' Q := by push_cast; ring

/-- **One step's `AdaptOne` error** at `4 Q + Qr` calls, `Qr < 2^31`: at most `4 A' · 2^-122 + 16 A'² · 2^-200`. -/
theorem εOne_at_le' {Q Qr : ℕ} (h : Qr < 2 ^ 31) {e : ℝ≥0∞}
    (he : e ≤ (((4 * Q + Qr : ℕ) : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ +
      yN (4 * Q + Qr) ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹) :
    e ≤ 4 * AQ' Q * hw ^ 122 + (4 * AQ' Q) ^ 2 * hw ^ 200 := by
  refine he.trans ?_
  rw [inv_two_pow, inv_two_pow]
  refine add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' (pow_le_pow_left₀ (by positivity) ?_ 2) le_rfl)
  · exact_mod_cast calls_le_AQ' (Q := Q) h (c := 2) (by norm_num)
  · show ((4 * Q + Qr : ℕ) : ℝ≥0∞) + 2 ^ 30 ≤ 4 * AQ' Q
    exact_mod_cast calls_le_AQ' (Q := Q) h (c := 2 ^ 30) le_rfl

/-- **`W`'s step's emulation terms at `κT`**: at most `2^-128` for `M ≤ 2^67`. -/
theorem emu_le' {M : ℕ} (hM : M ≤ 2 ^ 67) :
    2 * (M : ℝ≥0∞) * ((4 * 2 ^ height tLayout.n : ℕ) * V5zCore.PlainZkTable.Emulate.cInv KeccakState (2 ^ 1599)) +
      ((if M + cW ≤ 2 ^ 1599 then 0 else 1) + κT M) ≤ hw ^ 128 := by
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
  have h2 : κT M ≤ hw ^ 129 := by
    refine (κT_le M).trans ?_
    have hs : (2 : ℝ≥0∞) ^ 47 + 2 ^ 48 ≤ 2 ^ 67 := by
      have : (2 : ℕ) ^ 47 + 2 ^ 48 ≤ 2 ^ 67 := by norm_num
      exact_mod_cast this
    calc ((M : ℝ≥0∞) + 2 ^ 47 + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486)
        ≤ (2 ^ 67 + 2 ^ 67) * (hw ^ 486 + hw ^ 486) := by
          rw [add_assoc]
          exact mul_le_mul' (add_le_add hM' hs) (add_le_add (hw_le (by norm_num)) le_rfl)
      _ = 2 ^ 69 * hw ^ (417 + 69) := by ring
      _ = hw ^ 417 := two_pow_mul_hw' 417 69
      _ ≤ hw ^ 129 := hw_le (by norm_num)
  calc _ ≤ hw ^ 129 + hw ^ 129 := add_le_add h1 h2
    _ = 2 ^ 1 * hw ^ (128 + 1) := by ring
    _ = hw ^ 128 := two_pow_mul_hw' 128 1

/-- **The two steps' errors, tight**, `Q ≤ 2^64`: at most `(Q + 2^30) 2^-119 + (Q + 2^30)² 2^-195 + 2^-125`. -/
theorem steps_le' (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    ζWT εOneW Q + (εOneT (4 * Q + QrTWT) + δT) ≤
      AQ' Q * ((2 : ℝ≥0∞) ^ 119)⁻¹ + AQ' Q ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 125)⁻¹ := by
  have hW := εOne_at_le' QrWTT_lt (εOneW_le (4 * Q + QrWTT))
  have hT := εOne_at_le' QrTWT_lt (εOneT_le (4 * Q + QrTWT))
  have hE := emu_le' (M := 4 * Q + QrWTT) (by have := QrWTT_lt; omega)
  have hδ : δT ≤ hw ^ 127 := δT_le
  unfold ζWT epsW
  simp only [inv_two_pow]
  calc _ ≤ (4 * AQ' Q * hw ^ 122 + (4 * AQ' Q) ^ 2 * hw ^ 200) + 2 * hw ^ 128 + hw ^ 127 +
        ((4 * AQ' Q * hw ^ 122 + (4 * AQ' Q) ^ 2 * hw ^ 200) + hw ^ 127) := by
        gcongr
    _ = AQ' Q * (2 ^ 3 * hw ^ (119 + 3)) + AQ' Q ^ 2 * (2 ^ 5 * hw ^ (195 + 5)) +
        (2 ^ 1 * hw ^ (127 + 1) + 2 * hw ^ 127) := by ring
    _ = AQ' Q * hw ^ 119 + AQ' Q ^ 2 * hw ^ 195 + (hw ^ 127 + 2 * hw ^ 127) := by
        rw [two_pow_mul_hw', two_pow_mul_hw', two_pow_mul_hw']
    _ ≤ AQ' Q * hw ^ 119 + AQ' Q ^ 2 * hw ^ 195 + hw ^ 125 := by
        refine add_le_add le_rfl ?_
        calc hw ^ 127 + 2 * hw ^ 127 = 3 * hw ^ (125 + 2) := by ring
          _ ≤ hw ^ 125 := c_mul_hw_le 125 2 (by norm_num)

end

end V5z.Assemble

/-- info: 'V5z.Assemble.steps_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.steps_le'
