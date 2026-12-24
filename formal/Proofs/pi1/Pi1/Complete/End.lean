-- New here: π1-rec4's completeness from its parts.
module

public import Pi1.Complete.Experiment
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest

/-!
# π1-rec4's completeness from its parts

On the staged experiment (`expI`), a choice in scope whose honest proof is rejected, or none made, is one of:

* opening `k` (`C1`'s, `C2`'s, the setup's) refused (`Refused k`): its proof of work found no nonce. **`OpeningBounds C`**:
  each has probability at most leanPCS's `completenessBound (Q + C)`, `C` bounding the honest run's calls before
  the opening (`PcsUse.honestOpening_accepted` through `Pi1.Complete.openingGameD_le`);
* the residual (`Residual ε`): rejected, no opening refused. By the deterministic core, it happens only when the
  run's challenges are degenerate, with probability at most `ε Q`.

**`completeness_of_parts`**: `Security.Pi1.Completeness` from the two and a bound `boundOf ε C Q ≤ completenessBound Q`
(`boundOf ε C Q = ε Q + 3 · LeanPcs.completenessBound (Q + C)`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1

/-- **Opening `k` refused** (`0`: `C1`'s, `1`: `C2`'s, `2`: the setup's). -/
def Refused (k : Fin 3) (o : IOut) : Prop :=
  ∃ b1 b2 b3 : Bool, o.fail = some (.opening b1 b2 b3) ∧
    ((k = 0 ∧ b1 = true) ∨ (k = 1 ∧ b2 = true) ∨ (k = 2 ∧ b3 = true))

/-- An adversary within `Q` calls of `π`, `π⁻¹` whatever the setup commitment. -/
def Within (adversary : CompletenessAdversary) (Q : Nat) : Prop :=
  ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q

/-- **Each opening is refused with probability at most leanPCS's completeness bound** at `Q + C` calls. -/
def OpeningBounds (C : Nat) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ k : Fin 3,
      Rpm.Pr (Rpm.run (expI deployment adversary)) (Refused k) ≤ LeanPcs.completenessBound (Q + C)

/-- **The residual**: a choice in scope rejected, or no proof made, with no opening refused, has probability at most
`ε Q`. -/
def Residual (ε : Nat → ℚ) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 →
      Rpm.Pr (Rpm.run (expI deployment adversary))
        (fun o ↦ o.choice.Valid deployment ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o) ≤ ε Q

/-- **The bound of the parts**: the residual and leanPCS's completeness for the three openings. -/
def boundOf (ε : Nat → ℚ) (C Q : Nat) : ℚ := ε Q + 3 * LeanPcs.completenessBound (Q + C)

set_option exponentiation.threshold 600 in
/-- **The completeness experiment's bound from its parts.** -/
theorem completeness_le (C : Nat) (ε : Nat → ℚ) (hε : ∀ Q, 0 ≤ ε Q) (hO : OpeningBounds C) (hR : Residual ε)
    (deployment : Deployment) (hd : deployment.shape ∈ shapes) (adversary : CompletenessAdversary) (Q : Nat)
    (hQ : Within adversary Q) :
    Rpm.Pr (Rpm.run (completenessExperiment deployment adversary))
        (fun outcome ↦ outcome.1.Valid deployment ∧ outcome.2 = false) ≤ boundOf ε C Q := by
  by_cases hQs : Q < 2 ^ 200
  swap
  · refine (PcsUse.Honest.Pr_run_le_one _ _).trans ?_
    have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQs
    have h1 : (1 : ℚ) ≤ 3 * LeanPcs.completenessBound (Q + C) := by
      unfold LeanPcs.completenessBound
      have h2 : (1 : ℚ) ≤ ((((Q + C : Nat) : ℚ)) + 2 ^ 52) / 2 ^ 188 := by
        rw [le_div_iff₀ (by positivity)]
        push_cast
        have : (2 : ℚ) ^ 188 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have : (0 : ℚ) ≤ C := by positivity
        linarith
      have h3 : (0 : ℚ) ≤ ((((Q + C : Nat) : ℚ)) + 2 ^ 82) ^ 2 / 2 ^ 508 := by positivity
      linarith
    unfold boundOf
    linarith [hε Q]
  rw [completenessExperiment_eq, PcsUse.Pr_run_map]
  set G := expI deployment adversary
  have split : ∀ o : IOut, (o.choice, o.verdict).1.Valid deployment ∧ (o.choice, o.verdict).2 = false →
      Refused 0 o ∨ (Refused 1 o ∨ (Refused 2 o ∨
        (o.choice.Valid deployment ∧ o.verdict = false ∧ ∀ k, ¬ Refused k o))) := by
    intro o ⟨hv, hr⟩
    by_cases h0 : Refused 0 o
    · exact Or.inl h0
    by_cases h1 : Refused 1 o
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Refused 2 o
    · exact Or.inr (Or.inr (Or.inl h2))
    refine Or.inr (Or.inr (Or.inr ⟨hv, hr, fun k hk ↦ ?_⟩))
    fin_cases k
    exacts [h0 hk, h1 hk, h2 hk]
  refine (PcsUse.Pr_run_mono _ split).trans ?_
  have h3 := (PcsUse.Pr_run_or_le G (Refused 2) _).trans (add_le_add (hO deployment hd adversary Q hQ hQs 2)
    (hR deployment hd adversary Q hQ hQs))
  have h2 := (PcsUse.Pr_run_or_le G (Refused 1) _).trans (add_le_add (hO deployment hd adversary Q hQ hQs 1) h3)
  have h1 := (PcsUse.Pr_run_or_le G (Refused 0) _).trans (add_le_add (hO deployment hd adversary Q hQ hQs 0) h2)
  refine h1.trans (le_of_eq ?_)
  unfold boundOf
  ring

/-- **π1-rec4's completeness from its parts**: the openings' bound, the residual's, and the bounds' arithmetic. -/
theorem completeness_of_parts (C : Nat) (ε : Nat → ℚ) (hε : ∀ Q, 0 ≤ ε Q) (hO : OpeningBounds C)
    (hR : Residual ε) (hb : ∀ Q, boundOf ε C Q ≤ completenessBound Q) : Security.Pi1.Completeness :=
  fun deployment hd adversary Q hQ ↦ (completeness_le C ε hε hO hR deployment hd adversary Q hQ).trans (hb Q)

end Pi1.Complete

/-- info: 'Pi1.Complete.completeness_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.completeness_of_parts

end
