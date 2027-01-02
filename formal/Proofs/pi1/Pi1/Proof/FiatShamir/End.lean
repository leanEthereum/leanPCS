-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/End.lean` of
-- `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Bound
public import Pi1.Proof.FiatShamir.Cost
import PcsUse.Honest

/-!
# π1's knowledge soundness from its instance of the chain

A break of `Security.Pi1.KnowledgeSoundness` is an accepted attempt whose extracted proof fails. In the game with
openings, it is one of `OpeningsBroken`, `SetupNotExtracted` and `RoundsBreak` (`breaks_imp`). Their bounds add up to
`pcsTerm Qv Q + setupTerm F Cc Co Q + capTerm Q' + chainBound L B n Q'`, with `Q' = 2^40 + Q + Qv`
(`knowledgeSoundness_le`). Below `2^157` calls this sum is in `ksBound Q` by hypothesis, and from `2^157` calls on
`ksBound Q` is at least one (`knowledgeSoundness_of`). `verifierCost_of` gives the number `Qv` of calls of the
verifier.
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Security.Pi1 LeanVM.Parameters Pi2.Rounds Pi2.Chain PcsUse.Rate
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The openings' term. -/
def pcsTerm (Qv Q : ℕ) : ℚ := 3 * Security.LeanPcs.extractionBound (2 ^ 40 + Q + (Qv + 3 * LeanPcs.verifierCallBound))

/-- The setup's term, at its shape, its commitment's `Cc` calls and its honest opening's `Co`. -/
def setupTerm (shape : Nat) (Cc Co Q : ℕ) : ℚ :=
  Security.LeanPcs.completenessBound (0 + Q) + Security.LeanPcs.extractionBound (0 + (Cc + (Q + Co))) +
    (shape : ℚ) / 2 ^ 192

/-- **A break is one of the three events.** -/
theorem breaks_imp (m : Protocol) (extract : Extractor) {z : GOutcome}
    (h : ∃ i proof, toOutcome extract z = some (i, proof) ∧ ¬ Extracts m i proof) :
    OpeningsBroken z ∨ SetupNotExtracted m z ∨ RoundsBreak m extract z := by
  obtain ⟨i, proof, hout, hno⟩ := h
  by_cases h1 : OpeningsBroken z
  · exact Or.inl h1
  by_cases h2 : SetupNotExtracted m z
  · exact Or.inr (Or.inl h2)
  unfold toOutcome at hout
  rcases hr : z.value.1 with _ | root <;> rw [hr] at hout
  · cases hout
  split_ifs at hout with hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hout)
  exact Or.inr (Or.inr ⟨hv, h1, h2, root, hr, hno⟩)

variable {m : Protocol} {layoutAt : Root → Spec.Pi1.Layout} {extract : Extractor}

/-- **π1's knowledge soundness from its instance of the chain**, its bound the three events'. -/
theorem knowledgeSoundness_le
    (hreduce : ∀ root iv i stream,
      (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
        Pi1.Statement.claimsWith Rpm.queryPermutation (layoutAt root) iv i.toList stream)
    {Qv : ℕ} (hv : VerifierCost m Qv) (pa : Parts m layoutAt extract)
    {L B : ℕ → ℕ} (hL : ListBound pa.spec L)
    (hB : ∀ j < pa.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ pa.R.pre s p mm ∧ pa.R.post s p mm (pa.spec.chals j a)}.ncard ≤ B j)
    (hs : Spec.LeanPcs.ValidSize m.fixedShape) {Cc Co : ℕ}
    (hc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ Cc)
    (ho : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ Co)
    (a : Root → Rpm.Comp Attempt) {Q : ℕ} (h : Budget a Q) (hQ : Q < 2 ^ 250) :
    probability (soundGame m .verifier extract a)
        (fun out ↦ ∃ i proof, out = some (i, proof) ∧ ¬ Extracts m i proof) ≤
      pcsTerm Qv Q + setupTerm m.fixedShape Cc Co Q +
        (capTerm (2 ^ 40 + Q + Qv) + chainBound L B pa.rounds.length (2 ^ 40 + Q + Qv)) := by
  unfold probability
  rw [experiment_eq, PcsUse.Pr_run_map]
  refine (PcsUse.Pr_run_mono _ fun z hz ↦ breaks_imp m extract hz).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ?_
  rw [add_assoc]
  refine add_le_add (Pr_openingsBroken_le m hv a h) ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans (add_le_add ?_ (Pr_roundsBreak_le pa hreduce hv hL hB a h))
  exact Pr_setupNotExtracted_le m a h hQ hs hc ho

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- From `2^157` calls on, `ksBound` is at least one. -/
theorem one_le_ksBound {Q : ℕ} (hQ : 2 ^ 157 ≤ Q) : 1 ≤ ksBound Q := by
  have hQ' : (2 : ℚ) ^ 157 ≤ Q := by exact_mod_cast hQ
  unfold ksBound
  have h1 : 1 ≤ ((Q : ℚ) + 2 ^ 41) / 2 ^ 157 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h0 : 0 ≤ ((Q : ℚ) + 2 ^ 41) / 2 ^ 163 := by positivity
  have h2 : 0 ≤ ((Q : ℚ) + 2 ^ 41) ^ 2 / 2 ^ 313 := by positivity
  linarith

/-- **π1's knowledge soundness**: `KnowledgeSoundness` of the extractor `extract`, given π1's instance of the chain
with the extractor, a verifier of at most `Qv` calls, and the four terms within `ksBound` below `2^157` calls (from
there on, `ksBound` is at least one). -/
theorem knowledgeSoundness_of
    (hreduce : ∀ root iv i stream,
      (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
        Pi1.Statement.claimsWith Rpm.queryPermutation (layoutAt root) iv i.toList stream)
    {Qv : ℕ} (hv : VerifierCost m Qv) (pa : Parts m layoutAt extract)
    {L B : ℕ → ℕ} (hL : ListBound pa.spec L)
    (hB : ∀ j < pa.rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ pa.R.pre s p mm ∧ pa.R.post s p mm (pa.spec.chals j a)}.ncard ≤ B j)
    (hs : Spec.LeanPcs.ValidSize m.fixedShape) {Cc Co : ℕ}
    (hc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ Cc)
    (ho : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ Co)
    (harith : ∀ Q < 2 ^ 157, pcsTerm Qv Q + setupTerm m.fixedShape Cc Co Q +
      capTerm (2 ^ 40 + Q + Qv) + chainBound L B pa.rounds.length (2 ^ 40 + Q + Qv) ≤ ksBound Q) :
    KnowledgeSoundness m .verifier extract := by
  intro a Q h
  show probability _ _ ≤ ksBound Q
  by_cases hQ : Q < 2 ^ 157
  · refine (knowledgeSoundness_le hreduce hv pa hL hB hs hc ho a h (lt_trans hQ (by norm_num))).trans ?_
    rw [← add_assoc]
    exact harith Q hQ
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_ksBound (Nat.le_of_not_lt hQ))

end Pi1.Proof.FiatShamir

end
