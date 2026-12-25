-- New here: membership's last zero-knowledge step, assembled and proved given the evaluated `wiringCheck`.
module

public import Membership.Zk.Compose.EndClose.VerifierRun
public import Membership.Completeness.BadS

/-!
# The last step, assembled

`EndClose` follows from `HonestAccepts` (`endClose_of_accepts`, `FreshS` proved), which follows from three bad events
of the honest run, each proved rare: `α` degenerate (`alphaFresh`), `s` degenerate at `α` (`pr_preA_sBad_le`, within
`sError Q = (Q + 2^33) / 2^123`), the verifier returning no claims (`verifierAccepts`).

* `honestAccepts_of`, **`honestAccepts`**: `HonestAccepts` proved;
* **`endClose`**: the last step, given the evaluated `wiringCheck`;
* **`zeroKnowledge_both`**: membership's zero knowledge, one proof and with a pre-proof phase, from the first step
  with a first phase and the evaluated `wiringCheck`.
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (lazyImpl natCast_div_two_pow oodCoord plainBase prEvent_oodCoord_eq runRom)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

section W

/-- **The last step from `HonestAccepts`**, given the evaluated `wiringCheck`. -/
theorem endClose_of_accepts (hW : Membership.Completeness.wiringCheck = true) (h : HonestAccepts) : EndClose :=
  endClose_of (honestRunGood_of_challenges hW (honestChallenges_of h)) freshS

/-! ## `s` degenerate at `α` -/

/-- A uniform challenge is degenerate at `α` (`Completeness.SBad`) with probability at most
`(5 · 2^23 + 12) / 2^192`. -/
theorem prEvent_shakeCoord_sBad_le (a : E) :
    Pr{let y ← $ᵗ Common.KState320}[Membership.Completeness.SBad a (shakeCoord (state320Equiv.symm y))] ≤
      ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) := by
  classical
  obtain ⟨S, hS, hc⟩ : ∃ S : Finset E, (∀ e, Membership.Completeness.SBad a e → e ∈ S) ∧
      S.card ≤ 5 * 2 ^ 23 + 12 :=
    ⟨_, fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, Membership.Completeness.card_sBad_le a⟩
  refine (prEvent_mono _ _ _ fun y hy ↦ hS _ hy).trans ((prEvent_shakeCoord_mem_le S).trans ?_)
  gcongr

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **`s` is degenerate at `α` but rarely, proved**: after a first phase in scope of at most `Q` calls, the decision
is not constant and `s` is degenerate at `α` with probability at most `sError Q`. -/
theorem pr_preA_sBad_le (start : OracleComp ESpec GoodStart) (Q : Nat) (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) :
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ Membership.Completeness.SBad x.m.alpha x.m.s] ≤ ENNReal.ofReal (sError Q) := by
  rw [pr_runRom]
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  by_cases hbig : 2 ^ 197 ≤ Q
  · exact (prEvent_le_one _).trans (ENNReal.one_le_ofReal.mpr (one_le_sError hbig))
  refine (pr_preA_s_le start Q hQ Membership.Completeness.SBad prEvent_shakeCoord_sBad_le).trans ?_
  have hc : ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) =
      ENNReal.ofReal (((5 * 2 ^ 23 + 12 : ℕ) : ℝ) / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow]
  rw [hc]
  refine (add_le_add (commitBoundF_s_le (not_le.mp hbig)) (add_le_add (sCallsTerm_le Q) le_rfl)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold sError
  push_cast
  linarith

/-! ## `α` and the verifier -/

/-- `runError` is two `halfError`s and `sError`. -/
theorem runError_split (Q : Nat) : runError Q = halfError Q + sError Q + halfError Q := by
  unfold runError halfError sError
  ring

/-- **`HonestAccepts` from `α`'s and the verifier's statements**, `s`'s part proved (`pr_preA_sBad_le`). -/
theorem honestAccepts_of (ha : AlphaFresh) (hv : VerifierAccepts) : HonestAccepts := by
  intro start Q hQ
  have hh : 0 ≤ halfError Q := by unfold halfError; positivity
  have hs := sError_nonneg Q
  rw [runError_split, ← ofReal_add_rat (add_nonneg hh hs) hh, ← ofReal_add_rat hh hs]
  refine (prEvent_mono _ _ _ fun x hx ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (ha start Q hQ) (pr_preA_sBad_le start Q hQ)))
      (hv start Q hQ)))
  have hc : ¬ IsConst x.g := fun h ↦ hx (Or.inl h)
  by_cases hα : x.m.alpha ∈ Membership.Completeness.alphaBadC
  · exact Or.inl (Or.inl ⟨hc, hα⟩)
  by_cases hsb : Membership.Completeness.SBad x.m.alpha x.m.s
  · exact Or.inl (Or.inr ⟨hc, hsb⟩)
  refine Or.inr ⟨hc, hα, hsb, ?_⟩
  cases hr : x.r with
  | none => rfl
  | some _ =>
    exact absurd (Or.inr ⟨fun h ↦ hα (Finset.mem_union_left _ h), by rw [hr]; rfl⟩) hx

/-- **`HonestAccepts`, proved.** -/
theorem honestAccepts : HonestAccepts := honestAccepts_of alphaFresh verifierAccepts

/-- **The last step**, given the evaluated `wiringCheck`: `hybT2` and the ideal world are within `endError Q`. -/
theorem endClose (hW : Membership.Completeness.wiringCheck = true) : EndClose := endClose_of_accepts hW honestAccepts

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the first step with a first phase and
the evaluated `wiringCheck`. -/
theorem zeroKnowledge_both (hreal : RealClosePre) (hW : Membership.Completeness.wiringCheck = true) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps hreal (endClose hW)

end W

end Membership.Zk.Compose

end
