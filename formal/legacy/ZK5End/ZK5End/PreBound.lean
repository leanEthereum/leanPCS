-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the zero-knowledge error with a pre-proof phase in closed form, after `ZK5End.TightTotal`'s
-- `steps_le'` (the two steps' errors at `4 Q + Qr + Qpre` calls), with the flags' and the revealed scalars' terms.
import ZK5End.PreStepW
import ZK5End.PreReveal
import ZK5End.PreFlagW
import ZK5End.PrePhase
import ZK5End.TightTotal

/-!
# The error with a pre-proof phase in closed form (`ζPre_expr_le`)

For a pre-proof phase of `Qpre` calls and a post-proof phase of `Q` calls, `N = Q + Qpre ≤ 2^64`, the error of
`V5z.zeroKnowledge_pre` (`ζPre`, written out: `T`'s step `εOneT (4 Q + QrTWT + Qpre)` and its bad opening,
`W`'s step `epsW εOneW κT (4 Q + QrWTT + Qpre)` and its bad opening, the revealed scalars `εRevealPre Qpre`) is at
most

  `(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`,

`steps_le'`'s bound at `N` in place of `Q` (the pre-proof calls counted like the post-proof ones), the flags'
terms (`εH`: `εRevealBad + 2 εPhF`, about `2^-124`; the swaps' `εFlag`, `(M + 2^30) 2^-180` each) and
`εRevealPre` folded into `2^-109`. Given `WiringCheck5` (`alphaBad`'s size).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient5.C5 (alphaBad)
open V5z.StepWT V5z.StepWT.GlueW
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Assemble

noncomputable section

/-- Calls `M ≤ 4 Q + Qr + Qpre`, `Qr < 2^31`, plus `c ≤ 2^30`: at most `4 (Q + Qpre + 2^30)`. -/
theorem calls_le_pre {Q Qpre Qr M c : ℕ} (hQr : Qr < 2 ^ 31) (hM : M ≤ 4 * Q + Qr + Qpre) (hc : c ≤ 2 ^ 30) :
    (M : ℝ≥0∞) + c ≤ 4 * AQ' (Q + Qpre) := by
  have : M + c ≤ 4 * (Q + Qpre + 2 ^ 30) := by omega
  calc (M : ℝ≥0∞) + c = ((M + c : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((4 * (Q + Qpre + 2 ^ 30) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
    _ = 4 * AQ' (Q + Qpre) := by simp only [AQ']; push_cast; ring

/-- **One step's `AdaptOne` error at `M ≤ 4 Q + Qr + Qpre` calls**: `4 A · 2^-122 + 16 A² · 2^-200`,
`A = Q + Qpre + 2^30`. -/
theorem εOne_pre {Q Qpre Qr M : ℕ} (hQr : Qr < 2 ^ 31) (hM : M ≤ 4 * Q + Qr + Qpre) {e : ℝ≥0∞}
    (he : e ≤ ((M : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ + yN M ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹) :
    e ≤ 4 * AQ' (Q + Qpre) * hw ^ 122 + (4 * AQ' (Q + Qpre)) ^ 2 * hw ^ 200 := by
  refine he.trans ?_
  rw [inv_two_pow, inv_two_pow]
  refine add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' (pow_le_pow_left₀ (by positivity) ?_ 2) le_rfl)
  · exact_mod_cast calls_le_pre (c := 2) hQr hM (by norm_num)
  · show (M : ℝ≥0∞) + 2 ^ 30 ≤ 4 * AQ' (Q + Qpre)
    exact_mod_cast calls_le_pre (c := 2 ^ 30) hQr hM le_rfl

/-- **A swap's `εFlag` term** at `M ≤ 4 Q + Qr + Qpre` calls: `4 A · 2^-180`. -/
theorem flag_pre {Q Qpre Qr M : ℕ} (hQr : Qr < 2 ^ 31) (hM : M ≤ 4 * Q + Qr + Qpre) {e : ℝ≥0∞}
    (he : e ≤ ((M : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 180)⁻¹) : e ≤ 4 * AQ' (Q + Qpre) * hw ^ 180 := by
  refine he.trans ?_
  rw [inv_two_pow]
  refine mul_le_mul' ?_ le_rfl
  exact_mod_cast calls_le_pre (c := 2 ^ 30) hQr hM le_rfl

/-- **`εPhF` at `alphaBad`**: at most `2^-124 + (Qpre + 2^24) · 2^-184`. -/
theorem εPhF_le (hW : PcsQuotient5.C5.WiringCheck5) (Qpre : ℕ) :
    εPhF alphaBad (5 * 2 ^ 23 + 12) Qpre ≤ hw ^ 124 + ((Qpre : ℝ≥0∞) + 2 ^ 24) * hw ^ 184 := by
  have hc : (alphaBad.card : ℝ≥0∞) ≤ 2 ^ 26 := by
    have := PcsQuotient5.C5.card_alphaBad_le hW
    exact_mod_cast (show alphaBad.card ≤ 2 ^ 26 by omega)
  have hk : ∀ x : ℝ≥0∞, x ≤ 2 ^ 26 → x / 2 ^ 192 ≤ hw ^ 128 := fun x hx ↦ by
    rw [div_eq_mul_inv, inv_two_pow]
    calc x * hw ^ 192 ≤ 2 ^ 26 * hw ^ (166 + 26) := mul_le_mul' hx le_rfl
      _ = hw ^ 166 := two_pow_mul_hw' 166 26
      _ ≤ hw ^ 128 := hw_le (by norm_num)
  have hB : ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) ≤ 2 ^ 26 := by
    exact_mod_cast (show 5 * 2 ^ 23 + 12 ≤ 2 ^ 26 by norm_num)
  have hf := εfsPre_le Qpre
  rw [inv_two_pow] at hf
  unfold εPhF
  rw [inv_two_pow]
  calc _ ≤ 3 * hw ^ 128 + 3 * hw ^ 128 + hw ^ 128 + hw ^ 128 + hw ^ 128 + ((Qpre : ℝ≥0∞) + 2 ^ 24) * hw ^ 184 :=
        add_le_add (add_le_add (add_le_add le_rfl (hk _ hc)) (hk _ hB)) hf
    _ = 9 * hw ^ (124 + 4) + ((Qpre : ℝ≥0∞) + 2 ^ 24) * hw ^ 184 := by ring
    _ ≤ hw ^ 124 + ((Qpre : ℝ≥0∞) + 2 ^ 24) * hw ^ 184 :=
        add_le_add (c_mul_hw_le 124 4 (by norm_num)) le_rfl

/-- The small terms: at most `2^-110` for `a, p ≤ 2^65`. -/
theorem rest_le {a p : ℝ≥0∞} (ha : a ≤ 2 ^ 65) (hp : p ≤ 2 ^ 65) :
    4 * hw ^ 128 + 4 * hw ^ 124 + hw ^ 125 + 5 * p * hw ^ 184 + 12 * a * hw ^ 180 ≤ hw ^ 110 := by
  have h1 : 4 * hw ^ 128 ≤ hw ^ 113 :=
    (c_mul_hw_le 126 2 (by norm_num)).trans (hw_le (by norm_num))
  have h2 : 4 * hw ^ 124 ≤ hw ^ 113 :=
    (c_mul_hw_le 122 2 (by norm_num)).trans (hw_le (by norm_num))
  have h3 : hw ^ 125 ≤ hw ^ 113 := hw_le (by norm_num)
  have h4 : 5 * p * hw ^ 184 ≤ hw ^ 113 :=
    calc 5 * p * hw ^ 184 ≤ 2 ^ 3 * 2 ^ 65 * hw ^ (116 + 68) :=
          mul_le_mul' (mul_le_mul' (by norm_num) hp) le_rfl
      _ = 2 ^ 68 * hw ^ (116 + 68) := by ring
      _ = hw ^ 116 := two_pow_mul_hw' 116 68
      _ ≤ hw ^ 113 := hw_le (by norm_num)
  have h5 : 12 * a * hw ^ 180 ≤ hw ^ 111 :=
    calc 12 * a * hw ^ 180 ≤ 2 ^ 4 * 2 ^ 65 * hw ^ (111 + 69) :=
          mul_le_mul' (mul_le_mul' (by norm_num) ha) le_rfl
      _ = 2 ^ 69 * hw ^ (111 + 69) := by ring
      _ = hw ^ 111 := two_pow_mul_hw' 111 69
  calc _ ≤ hw ^ 113 + hw ^ 113 + hw ^ 113 + hw ^ 113 + hw ^ 111 :=
        add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = 2 ^ 2 * hw ^ (111 + 2) + hw ^ 111 := by ring
    _ = 2 ^ 1 * hw ^ (110 + 1) := by rw [two_pow_mul_hw']; ring
    _ = hw ^ 110 := two_pow_mul_hw' 110 1

/-- **The error with a pre-proof phase in closed form**: for `N = Q + Qpre ≤ 2^64`, `ζPre Qpre Q` written out
(`T`'s step and its bad opening, `W`'s step and its bad opening, the revealed scalars) is at most
`(N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`. Given `WiringCheck5`. -/
theorem ζPre_expr_le (hW : PcsQuotient5.C5.WiringCheck5) (Qpre Q : ℕ) (h : Q + Qpre ≤ 2 ^ 64) :
    (εOneT (4 * Q + QrTWT + Qpre) +
        (εRevealBad + 2 * εPhF alphaBad (5 * 2 ^ 23 + 12) Qpre +
          V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre))) +
      (epsW εOneW κT (4 * Q + QrWTT + Qpre) +
        (εRevealBad + 2 * εPhF alphaBad (5 * 2 ^ 23 + 12) Qpre +
          V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre))) +
      εRevealPre Qpre ≤
    (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
      (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 109)⁻¹ := by
  have hT := εOne_pre (Q := Q) (Qpre := Qpre) QrTWT_lt le_rfl (εOneT_le (4 * Q + QrTWT + Qpre))
  have hWs := εOne_pre (Q := Q) (Qpre := Qpre) QrWTT_lt le_rfl (εOneW_le (4 * Q + QrWTT + Qpre))
  have hE := emu_le' (M := 4 * Q + QrWTT + Qpre) (by have := QrWTT_lt; omega)
  have hF1 := flag_pre (Q := Q) (Qpre := Qpre) QrTWT_lt (by omega) (εFlag_T_le (3 * Q + QrTWT + Qpre))
  have hF2 := flag_pre (Q := Q) (Qpre := Qpre) QrWTT_lt (by omega) (εFlag_W_le (2 * Q + QrWTT + Qpre))
  have hP := εPhF_le hW Qpre
  have hRB : εRevealBad ≤ hw ^ 128 := by rw [← inv_two_pow]; exact εRevealBad_le_pre
  have hR := εRevealPre_le Qpre
  rw [inv_two_pow, inv_two_pow] at hR
  set a : ℝ≥0∞ := AQ' (Q + Qpre) with ha_def
  set p : ℝ≥0∞ := (Qpre : ℝ≥0∞) + 2 ^ 24 with hp_def
  have hH : εRevealBad + 2 * εPhF alphaBad (5 * 2 ^ 23 + 12) Qpre ≤ hw ^ 128 + 2 * (hw ^ 124 + p * hw ^ 184) :=
    add_le_add hRB (mul_le_mul' le_rfl hP)
  have ha : a ≤ 2 ^ 65 := by
    have : Q + Qpre + 2 ^ 30 ≤ 2 ^ 65 := by omega
    calc a = ((Q + Qpre + 2 ^ 30 : ℕ) : ℝ≥0∞) := by simp only [ha_def, AQ']; push_cast; ring
      _ ≤ ((2 ^ 65 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
      _ = 2 ^ 65 := by norm_num
  have hp : p ≤ 2 ^ 65 := by
    have : Qpre + 2 ^ 24 ≤ 2 ^ 65 := by omega
    calc p = ((Qpre + 2 ^ 24 : ℕ) : ℝ≥0∞) := by rw [hp_def]; push_cast; ring
      _ ≤ ((2 ^ 65 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
      _ = 2 ^ 65 := by norm_num
  have hrest := rest_le ha hp
  unfold epsW
  rw [inv_two_pow, inv_two_pow, inv_two_pow]
  calc _ ≤ ((4 * a * hw ^ 122 + (4 * a) ^ 2 * hw ^ 200) +
          (hw ^ 128 + 2 * (hw ^ 124 + p * hw ^ 184) + 4 * a * hw ^ 180 + 4 * a * hw ^ 180)) +
        ((4 * a * hw ^ 122 + (4 * a) ^ 2 * hw ^ 200 + 2 * hw ^ 128) +
          (hw ^ 128 + 2 * (hw ^ 124 + p * hw ^ 184) + 4 * a * hw ^ 180)) +
        (hw ^ 125 + p * hw ^ 184) :=
        add_le_add (add_le_add (add_le_add hT (add_le_add (add_le_add hH hF1) hF2))
          (add_le_add (add_le_add hWs (mul_le_mul' le_rfl hE)) (add_le_add hH hF2))) hR
    _ = a * (2 ^ 3 * hw ^ (119 + 3)) + a ^ 2 * (2 ^ 5 * hw ^ (195 + 5)) +
        (4 * hw ^ 128 + 4 * hw ^ 124 + hw ^ 125 + 5 * p * hw ^ 184 + 12 * a * hw ^ 180) := by ring
    _ ≤ a * hw ^ 119 + a ^ 2 * hw ^ 195 + hw ^ 109 := by
        rw [two_pow_mul_hw', two_pow_mul_hw']
        exact add_le_add le_rfl (hrest.trans (hw_le (by norm_num)))
    _ = _ := rfl

end

end V5z.Assemble

/-- info: 'V5z.Assemble.ζPre_expr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.ζPre_expr_le
