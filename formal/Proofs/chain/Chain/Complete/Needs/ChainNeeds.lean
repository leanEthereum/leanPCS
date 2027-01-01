module

public import Chain.Complete.Needs.End
public import Chain.Complete.Needs.ChainBlockProb
import PcsUse.Games
import PcsUse.Basic

/-!
# The chain's degenerate events at a target, bounded

`chainArith`: the arithmetic of the chain's bound. It bounds the chain's degenerate events of either fold
(`chainNeeds`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2
open PcsUse (Always FreshBad)
open LeanPCS.Security.Frame (recorded)
open Security.Recursion
open PcsUse.Honest (AlwaysR alwaysR_bind mergeE)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The chain's arithmetic**: capacity collisions and at most `2^a + b q + c` bad answers a call, at `q` calls,
`a ≤ 159`, `b ≤ 6`, `c ≤ 2`. -/
theorem chainArith (q : ℚ) (hq : 0 ≤ q) {a b c : ℕ} (ha : a ≤ 159) (hb : b ≤ 6) (hc : c ≤ 2) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ a + (b * q + c)) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q / 2 ^ 160 + q ^ 2 / 2 ^ 317 := by
  have hX : (2 : ℚ) ^ a + (b * q + c) ≤ 2 ^ 159 + (6 * q + 2) := by
    have h1 : (2 : ℚ) ^ a ≤ 2 ^ 159 := pow_le_pow_right₀ (by norm_num) ha
    have h2 : (b : ℚ) * q ≤ 6 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hq
    have h3 : (c : ℚ) ≤ 2 := by exact_mod_cast hc
    linarith
  have hm : q * (2 ^ a + (b * q + c)) / 2 ^ 320 ≤ q * (2 ^ 159 + (6 * q + 2)) / 2 ^ 320 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hq) (by positivity)
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 159 + (6 * q + 2)) / 2 ^ 320 +
      q ^ 2 / 2 ^ 508) = q * (1 / 2 ^ 161 + 2 / 2 ^ 320) + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 6 / 2 ^ 320) := by
    ring
  have h1 : q * (1 / 2 ^ 161 + 2 / 2 ^ 320) ≤ q / 2 ^ 160 := by
    rw [div_eq_mul_one_div q (2 ^ 160)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 6 / 2 ^ 320) ≤ q ^ 2 / 2 ^ 317 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 317)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

end

open Spec Spec.Pi2
open PcsUse (Always FreshBad)
open LeanPCS.Security.Frame (recorded)
open LeanPCS.Security.Recursion (Setup)
open PcsUse.Honest (AlwaysR alwaysR_bind mergeE)

/-- The chain of each fold. -/
def chainFold : (F : Fold) → ChainFold F
  | .values => chainValues
  | .block => chainBlock

variable {F : Fold} (C : ChainFold F) {T : Target}

/-- The staged experiment's chain events are capacity collisions or fresh bad answers of its record. -/
theorem alwaysR_chain (hF : T.fold = F) (hd : Deployed T) (hnz : WitnessNonzero T) {pre : ExceptT NOut Rpm.Comp B0}
    (hrec : AlwaysR pre (PreR T)) :
    AlwaysR (expN T pre) fun r R ↦ ChainEv (mergeE r) → PcsUse.CapBad R ∨ FreshBad (C.rBad T) R := by
  unfold expN
  exact alwaysR_bind hrec (fun e R h hc ↦ absurd hc (h.1 e rfl)) fun b R hb ↦ C.after T hF hd hnz b R hb

/-- The staged experiment's chain events, recorded. -/
theorem always_chain (hF : T.fold = F) (hd : Deployed T) (hnz : WitnessNonzero T) {pre : ExceptT NOut Rpm.Comp B0}
    (hrec : AlwaysR pre (PreR T)) :
    Always (recorded (gameN T pre)) fun p ↦ ChainEv p.1 →
      PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ FreshBad (C.rBad T) (LeanPcs.commitQueries p.2) := by
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map (alwaysR_chain C hF hd hnz hrec)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The chain's degenerate events at a target, from the fold's chain (`chainFold`), `Deployed` and `WitnessNonzero`.
Capacity collisions (`PcsUse.capBad_le`) and fresh bad answers (`PcsUse.fresh_le`) are bounded at the staged
experiment's `Q + 2^35` calls (`costN`). -/
theorem chainNeeds (hd : Deployed T) (hnz : WitnessNonzero T) : ChainNeeds T := by
  have C := chainFold T.fold
  intro pre Q hpre
  have hA : ∀ s, (Pi2.Complete.alphaBad (T.circuitAt s)).card ≤ 2 ^ 26 := fun s ↦
    have hf := hd.facts ⟨s, default, default⟩
    card_alphaBad_le hf.logN_le hf.pubJ_le
  have hc := costN hd pre Q hpre
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_chain C rfl hd hnz hpre.record)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (C.rBad T) (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hp hm).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc (C.rBad T) (b := 2 ^ C.exp + (C.mul * (Q + 2 ^ 35) + C.add))
      fun L m hL ↦ ?_)).trans ?_)
  · refine (C.card T hA L m).trans (Nat.add_le_add_left ?_ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left C.mul hL.le) C.add
  · refine le_of_eq_of_le ?_ (chainArith ((Q : ℚ) + 2 ^ 35) (by positivity) C.exp_le C.mul_le C.add_le)
    push_cast
    ring

end Chain.Complete

end
