-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`'s rank step): the bad mass of the rank's good points `GW2`, `GT2` (`RankFirstMsg`).
import ZK5End.RankFirstMsg
import ZK5End.MaskUniform

/-!
# The rank's good points at uniform out-of-domain points

**`prEvent_not_GW2`**, **`prEvent_not_GT2`**: `n` uniform elements of `E` miss `GW2` (`n = 26`), `GT2` (`n = 28`)
with probability at most `3 · 2^-128 + 2 · 2^-192`: `GW`'s, `GT`'s bad mass (`MaskUniform`) plus `z_a = 1`, plus
`z₁₉ = 1` (`W`) or `1 − z₂₀ (1 − z₂₁) = 0` (`T`: at most one `z₂₁` a `z₂₀`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Protocol PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

open V5z.MaskUniform

/-- `1 + a (1 + b) = 0` at two uniform elements: at most one `b` a given `a`. -/
theorem prEvent_L' :
    Pr{let p ← (eDist >>= fun a ↦ eDist >>= fun b ↦ (pure (a, b) : ProbComp (E × E)))}[1 + p.1 * (1 + p.2) = 0]
      ≤ κE := by
  refine prEvent_bind_le_of_forall_le _ _ _ fun a ↦ ?_
  rw [prEvent_bind_pure]
  refine (prEvent_mono_of_support _ _ (fun b ↦ b = 1 + a⁻¹) fun b _ hb ↦ ?_).trans (le_of_eq (prEvent_eDist _))
  dsimp only at hb
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have ha : a ≠ 0 := fun h ↦ by rw [h, zero_mul, add_zero] at hb; exact one_ne_zero hb
  have h1 : a * (1 + b) = 1 := by linear_combination hb - h2
  have h3 : 1 + b = a⁻¹ := eq_inv_of_mul_eq_one_right h1
  linear_combination h3 - h2

/-- **`26` uniform elements miss `GW2`** with probability at most `3 · 2^-128 + 2 κE`. -/
theorem prEvent_not_GW2 : Pr{let z ← iidE 26}[¬ GW2 z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 * κE := by
  have himp : ∀ z : List E, ¬ GW2 z → ¬ GW z ∨ (z.getD 20 0 = 1 ∨ z.getD 19 0 = 1) := by
    intro z hz
    unfold GW2 at hz
    unfold GW
    tauto
  calc Pr{let z ← iidE 26}[¬ GW2 z]
      ≤ Pr{let z ← iidE 26}[¬ GW z ∨ (z.getD 20 0 = 1 ∨ z.getD 19 0 = 1)] := prEvent_mono _ _ _ himp
    _ ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + (κE + κE) :=
        (prEvent_or_le _ _ _).trans (add_le_add prEvent_not_GW ((prEvent_or_le _ _ _).trans (add_le_add
          (le_of_eq (prEvent_coord_eq 26 20 (by norm_num) 1)) (le_of_eq (prEvent_coord_eq 26 19 (by norm_num) 1)))))
    _ = _ := by ring

/-- **`28` uniform elements miss `GT2`** with probability at most `3 · 2^-128 + 2 κE`. -/
theorem prEvent_not_GT2 : Pr{let z ← iidE 28}[¬ GT2 z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 * κE := by
  have himp : ∀ z : List E, ¬ GT2 z →
      ¬ GT z ∨ (z.getD 22 0 = 1 ∨ 1 + z.getD 20 0 * (1 + z.getD 21 0) = 0) := by
    intro z hz
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have e : ∀ a b : E, 1 - a * (1 - b) = 1 + a * (1 + b) := fun a b ↦ by linear_combination (-a) * h2
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨hl, h22, h25, h26, h27, h0, h1⟩, h22', hk⟩ := hc
    exact hz ⟨hl, h22, h22', h25, h26, h27, by rw [e]; exact hk, h0, h1⟩
  have hpair : Pr{let z ← iidE 28}[1 + z.getD 20 0 * (1 + z.getD 21 0) = 0] ≤ κE := by
    refine le_trans (le_of_eq ?_) prEvent_L'
    rw [← (pair_iidE 28 20 21 (by norm_num) (by norm_num)).prEvent_eq, prEvent_bind_pure]
  calc Pr{let z ← iidE 28}[¬ GT2 z]
      ≤ Pr{let z ← iidE 28}[¬ GT z ∨ (z.getD 22 0 = 1 ∨ 1 + z.getD 20 0 * (1 + z.getD 21 0) = 0)] :=
        prEvent_mono _ _ _ himp
    _ ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + (κE + κE) :=
        (prEvent_or_le _ _ _).trans (add_le_add prEvent_not_GT ((prEvent_or_le _ _ _).trans (add_le_add
          (le_of_eq (prEvent_coord_eq 28 22 (by norm_num) 1)) hpair)))
    _ = _ := by ring

end

end V5z.StepWT

/-- info: 'V5z.StepWT.prEvent_not_GW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prEvent_not_GW2

/-- info: 'V5z.StepWT.prEvent_not_GT2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prEvent_not_GT2
