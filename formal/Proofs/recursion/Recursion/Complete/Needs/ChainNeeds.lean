module

public import Recursion.Complete.Needs.End
public import Recursion.Complete.Needs.ChainBlockProb
import PcsUse.Games
import PcsUse.Basic

/-!
# The chain's degenerate events, bounded

With either fold's `ChainFold` (`chainFold`: `chainValues`, `chainBlock`): before π2's prover the record starts with
π1's setup commitment's facts (`alwaysR_pre0`), after it a chain event leaves a capacity collision or a fresh bad answer
(`ChainFold.after`): `always_chain`. With at most `2^exp + (mul · N + add) · 2^64` bad answers at `N = Q + 2^35` calls
(`ChainFold.card`, `card_alphaBad_le`, `costN`) and `chainArith`, **`chainNeeds`**: `ChainNeeds fold` from
`Pi1Honest`, `Deployed` and `WitnessNonzero`.
-/

@[expose] public section

open Security

namespace Recursion.Complete

open Spec Spec.Pi2 Spec.Field Spec.LeanIsa
open PcsUse (Always FreshBad)
open Security.Frame (recorded)
open Security.Recursion
open PcsUse.Honest (AlwaysR alwaysR_bind mergeE)

/-- **The chain of each fold.** -/
def chainFold : (F : Fold) → ChainFold F
  | .values => chainValues
  | .block => chainBlock

variable {F : Fold} (C : ChainFold F) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **The staged experiment's chain events are capacity collisions or fresh bad answers of its record.** -/
theorem alwaysR_chain (hd : Deployed F) (hnz : WitnessNonzero F) (hdd : d ∈ deployments F)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysR (expN d program adversary) fun r T ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad T ∨ FreshBad (C.rBad d program) T := by
  unfold expN
  exact alwaysR_bind (alwaysR_pre0 d program adversary) (fun e T h hc ↦ absurd hc (h.1 e rfl))
    fun b T hb ↦ C.after hd hnz d hdd program b T hb

/-- **The staged experiment's chain events, recorded.** -/
theorem always_chain (hd : Deployed F) (hnz : WitnessNonzero F) (hdd : d ∈ deployments F)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    Always (recorded (gameN d program adversary)) fun p ↦ ChainEv d program p.1 →
      PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ FreshBad (C.rBad d program) (LeanPcs.commitQueries p.2) := by
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map (alwaysR_chain C d program hd hnz hdd adversary)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The chain's arithmetic**: capacity collisions and at most `2^a + (b q + c) · 2^64` bad answers a call, at `q`
calls, `a ≤ 159`, `b ≤ 3`, `c ≤ 2`. -/
theorem chainArith (q : ℚ) (hq : 0 ≤ q) {a b c : ℕ} (ha : a ≤ 159) (hb : b ≤ 3) (hc : c ≤ 2) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ a + (b * q + c) * 2 ^ 64) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q / 2 ^ 160 + q ^ 2 / 2 ^ 250 := by
  have hX : (2 : ℚ) ^ a + (b * q + c) * 2 ^ 64 ≤ 2 ^ 159 + (3 * q + 2) * 2 ^ 64 := by
    have h1 : (2 : ℚ) ^ a ≤ 2 ^ 159 := pow_le_pow_right₀ (by norm_num) ha
    have h2 : (b : ℚ) * q ≤ 3 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hq
    have h3 : (c : ℚ) ≤ 2 := by exact_mod_cast hc
    nlinarith
  have hm : q * (2 ^ a + (b * q + c) * 2 ^ 64) / 2 ^ 320 ≤ q * (2 ^ 159 + (3 * q + 2) * 2 ^ 64) / 2 ^ 320 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hq) (by positivity)
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 159 + (3 * q + 2) * 2 ^ 64) / 2 ^ 320 +
      q ^ 2 / 2 ^ 508) = q * (1 / 2 ^ 161 + 2 / 2 ^ 256) + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 3 / 2 ^ 256) := by
    ring
  have h1 : q * (1 / 2 ^ 161 + 2 / 2 ^ 256) ≤ q / 2 ^ 160 := by
    rw [div_eq_mul_one_div q (2 ^ 160)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 3 / 2 ^ 256) ≤ q ^ 2 / 2 ^ 250 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 250)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **`ChainNeeds`**, from the fold's chain (`chainFold`), `Pi1Honest`, `Deployed` and `WitnessNonzero`: capacity
collisions (`PcsUse.capBad_le`) and fresh bad answers (`PcsUse.fresh_le`) at the staged experiment's `Q + 2^35` calls
(`costN`). -/
theorem chainNeeds (hp : Pi1Honest) (hd : Deployed F) (hnz : WitnessNonzero F) : ChainNeeds F := by
  have C := chainFold F
  intro d hdd program adversary Q hb
  have hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26 := fun s ↦
    have hf := hd.facts d hdd ⟨s, default, default⟩
    card_alphaBad_le hf.logN_le hf.pubJ_le
  have hc := costN hp hd d hdd program adversary Q hb
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_chain C d program hd hnz hdd adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (C.rBad d program) (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hp hm).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc (C.rBad d program) (b := 2 ^ C.exp + (C.mul * (Q + 2 ^ 35) + C.add) * 2 ^ 64)
      fun L m hL ↦ ?_)).trans ?_)
  · refine (C.card d program hA L m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left C.mul hL.le) C.add
  · refine le_of_eq_of_le ?_ (chainArith ((Q : ℚ) + 2 ^ 35) (by positivity) C.exp_le C.mul_le C.add_le)
    push_cast
    ring

end Recursion.Complete

end
