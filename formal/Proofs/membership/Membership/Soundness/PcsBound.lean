module

public import Membership.Soundness.Runs

/-!
# The PCS layer's bound

**`pcs_le`**: a frame accepted with the PIOP's claims that do not hold of the words extracted at `W`, `T` and of the
index's committed words is one of

* an accepted frame whose first three openings' claims are not all extracted (`OpeningsBroken`): the knowledge
  soundness experiment is a frame game (`ksExperiment_eq`, `PcsUse.frameExperiment`), so `PcsUse.frame_extracted_lt`
  at `k = 3` bounds it by `3 · extractionBound (Q + 2^40 + 2^9 + 3 · verifierCallBound)`;
* an index whose extracted words are not its committed ones (`IndexNotExtracted`), decided before the frame check:
  the setup and the adversary are a game with an honest commitment (`recorded_honestCommitGame`), so
  `PcsUse.honest_extracted` bounds it.

Below `2^126` calls both fit in `3 · extractionBound (Q + 2^33) + (Q + 2^33)/2^128`.
-/

@[expose] public section

namespace Membership.Soundness

open PcsUse.Chain

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## The events -/

/-- An accepted frame whose first three openings' claims are not all extracted. -/
def OpeningsBroken (out : Security.Membership.Outcome) : Prop :=
  out.accepted = true ∧ ∃ i < 3, ∃ op, out.attempt.openings[i]? = some op ∧
    ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor out.log op.1

/-- The index's extracted words are not its committed ones. -/
def IndexNotExtracted (o : TraceOutcome) : Prop :=
  ∃ index, o.index = some index ∧ LeanPcs.pcsExtractor indexShape index o.log ≠ some indexWords

/-- **A claim's bytes extracted**: words at its number of variables of which it holds. -/
theorem claimExtracted_bytes {c : Claim} {cm : LeanPcs.Commitment} {log : Rpm.Log} {n : ℕ}
    (hn : c.point.length = n) (hv : (⟨n, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid)
    (h : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (c.bytes cm)) :
    ∃ words, LeanPcs.pcsExtractor ⟨n, Spec.Frame.logInvRate⟩ cm log = some words ∧ Holds words c := by
  obtain ⟨point, value⟩ := c
  subst hn
  exact (PcsUse.claimExtracted_claimBytes_iff _ _ hv rfl _ _).mp h

/-- **A PCS break is one of the two events.** -/
theorem pcsBreak_imp {o : TraceOutcome} (h : PcsBreak LeanPcs.pcsExtractor o) :
    OpeningsBroken o.outcome ∨ IndexNotExtracted o := by
  obtain ⟨hacc, v, hv, hL, hno⟩ := h
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hA, hB⟩ := hc
  obtain ⟨v', hv', hi, -, -, -, hcl, -⟩ := view_of_accepted hacc
  rw [hv] at hv'
  cases hv'
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hca, -⟩ := claimsOfInput_spec hcl
  obtain ⟨h1, h2, h3⟩ := _root_.Membership.Claims.claimsAt_lengths hca
  have hext : ∀ i < 3, ∀ c, v.claimBytes[i]? = some c → PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log c :=
    fun i hi c hc' ↦ by
      by_contra hne
      rw [← hL, List.getElem?_map, Option.map_eq_some_iff] at hc'
      obtain ⟨op, hop, rfl⟩ := hc'
      exact hA ⟨hacc, i, hi, op, hop, hne⟩
  obtain ⟨W, hW, hhW⟩ := claimExtracted_bytes h1 (by decide) (hext 0 (by norm_num) _ rfl)
  obtain ⟨I, hI, hhI⟩ := claimExtracted_bytes h2 (by decide) (hext 1 (by norm_num) _ rfl)
  obtain ⟨T, hT, hhT⟩ := claimExtracted_bytes h3 (by decide) (hext 2 (by norm_num) _ rfl)
  have hIw : LeanPcs.pcsExtractor indexShape v.index o.log = some indexWords := by
    by_contra hne
    exact hB ⟨v.index, hi, hne⟩
  have hIe : I = indexWords := by
    have := hI.symm.trans hIw
    exact Option.some.inj this
  subst hIe
  exact hno ⟨W, T, hW, hT, hhW, hhI, hhT⟩

/-! ## The knowledge-soundness experiment as a frame game -/

/-- The setup, then the adversary, its calls not recorded. -/
def setupAdv (adversary : Security.Membership.Adversary) :
    Rpm.Comp (Option LeanPcs.Commitment × Security.Frame.Attempt) :=
  setupC >>= fun i ↦ (fun a ↦ (i, a)) <$> adv adversary i

/-- The PIOP contract at the setup's commitment (none: it reverts). -/
def piopAt (a : Option LeanPcs.Commitment × Security.Frame.Attempt) : Bytes → Rpm.Comp (Option Bytes) :=
  match a.1 with
  | some index => Security.Membership.piop index
  | none => fun _ ↦ pure none

theorem frameAccepts_none (pso : List Bytes → Rpm.Comp Bytes) (data : Bytes) (openings : List (Bytes × Bytes)) :
    Security.Frame.frameAccepts (fun _ ↦ pure none) pso data openings = pure false := by
  unfold Security.Frame.frameAccepts
  split
  · rfl
  · rfl

/-- **The knowledge-soundness experiment is a frame game.** -/
theorem ksExperiment_eq (adversary : Security.Membership.Adversary) :
    Security.Membership.knowledgeSoundnessExperiment adversary =
      (fun z ↦ (⟨z.1.2, z.2.1, z.2.2⟩ : Security.Membership.Outcome)) <$>
        PcsUse.frameExperiment (setupAdv adversary) piopAt Security.Frame.idealPcsStatement Prod.snd := by
  unfold Security.Membership.knowledgeSoundnessExperiment PcsUse.frameExperiment setupAdv
  rw [PcsUse.recorded_bind]
  simp only [map_bind, bind_assoc, Functor.map_map]
  show recorded setupC >>= _ = recorded setupC >>= _
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · simp only [adv, map_pure, PcsUse.recorded_pure, pure_bind, piopAt, frameAccepts_none, List.append_nil]
  · simp only [adv, PcsUse.recorded_map, bind_map_left]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [piopAt, Security.Membership.accepts, map_eq_bind_pure_comp]
    rfl

theorem setupAdv_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    (setupAdv adversary).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q) :=
  cost_bind setupC_cost fun i ↦ cost_map _ (adv_cost h i)

theorem piopAt_cost (a : Option LeanPcs.Commitment × Security.Frame.Attempt) (input : Bytes) :
    (piopAt a input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 9) := by
  obtain ⟨i, attempt⟩ := a
  cases i with
  | none => exact trivial
  | some index => exact piop_cost index input

/-- **The openings' bound.** -/
theorem Pr_openingsBroken_le (adversary : Security.Membership.Adversary) {Q : ℕ} (h : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentT adversary)) (fun o ↦ OpeningsBroken o.outcome) ≤
      3 * LeanPcs.extractionBound (2 ^ 40 + Q + (2 ^ 9 + 3 * LeanPcs.verifierCallBound)) := by
  rw [← Pr_experiment, ksExperiment_eq, PcsUse.Pr_run_map]
  exact_mod_cast PcsUse.frame_extracted_lt (setupAdv adversary) piopAt Security.Frame.idealPcsStatement Prod.snd 3
    (setupAdv_cost h) piopAt_cost

/-! ## The index -/

/-- The setup and the adversary as a game with an honest commitment. -/
def indexGame (adversary : Security.Membership.Adversary) :
    Rpm.Comp (Unit × Option LeanPcs.Commitment × Security.Frame.Attempt) :=
  PcsUse.honestCommitGame indexShape (pure ()) (fun _ ↦ indexWords) (fun _ c ↦ adv adversary c)

/-- **The game with an honest commitment, recorded, is the setup's and the adversary's records.** -/
theorem recorded_indexGame (adversary : Security.Membership.Adversary) :
    recorded (indexGame adversary) =
      (fun z ↦ (((), z.1.1, z.2.1), z.1.2 ++ z.2.2)) <$> PcsUse.recordedSeq setupC (adv adversary) := by
  unfold indexGame PcsUse.honestCommitGame PcsUse.recordedSeq setupC
  rw [pure_bind, PcsUse.recorded_bind, PcsUse.recorded_map, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [PcsUse.recorded_bind, map_bind, map_bind]
  refine bind_congr fun q ↦ ?_
  simp only [PcsUse.recorded_pure, map_pure, List.append_nil]

/-- **The index's bound.** -/
theorem Pr_indexNotExtracted_le (adversary : Security.Membership.Adversary) {Q : ℕ} (h : Budget adversary Q)
    (hQ : Q < 2 ^ 250) :
    Rpm.Pr (Rpm.run (experimentT adversary)) IndexNotExtracted ≤
      LeanPcs.completenessBound (0 + Q) + LeanPcs.extractionBound (0 + (2 ^ 40 + (Q + 2 ^ 60))) +
        (indexShape.n : ℚ) / 2 ^ 192 := by
  rw [experimentT_eq]
  refine (Pr_bind_le_prefix _ _ (fun z ↦ ∃ index, z.1.1 = some index ∧
    LeanPcs.pcsExtractor indexShape index (z.1.2 ++ z.2.2) ≠ some indexWords) _ fun z hz ↦ ?_).trans ?_
  · unfold checkWith
    split
    · rintro ⟨i, hi, -⟩
      cases hi
    · rename_i index hidx
      refine PcsUse.always_map ((always_true _).mono fun r _ ⟨i, hi, hne⟩ ↦ hz ⟨index, hidx, ?_⟩)
      cases hi
      exact hne
  · have e := PcsUse.Pr_run_map (fun z ↦ (((), z.1.1, z.2.1), z.1.2 ++ z.2.2))
      (PcsUse.recordedSeq setupC (adv adversary)) (PcsUse.NotExtracted indexShape fun _ ↦ indexWords)
    rw [← recorded_indexGame] at e
    calc _ = Rpm.Pr (Rpm.run (recorded (indexGame adversary)))
          (PcsUse.NotExtracted indexShape fun _ ↦ indexWords) := e.symm
      _ ≤ _ := PcsUse.honest_extracted indexShape (pure ()) (fun _ ↦ indexWords) (fun _ c ↦ adv adversary c)
          (by decide) (Qpre := 0) trivial (fun _ c ↦ adv_cost h c) (by omega)

/-! ## The bound -/

set_option exponentiation.threshold 1024 in
/-- The PCS layer's arithmetic. -/
theorem pcs_arith (Q : ℕ) (hQ : Q < 2 ^ 126) :
    3 * LeanPcs.extractionBound (2 ^ 40 + Q + (2 ^ 9 + 3 * LeanPcs.verifierCallBound)) +
        (LeanPcs.completenessBound (0 + Q) + LeanPcs.extractionBound (0 + (2 ^ 40 + (Q + 2 ^ 60))) +
          (indexShape.n : ℚ) / 2 ^ 192) ≤
      3 * LeanPcs.extractionBound (Q + 2 ^ 33) + ((Q : Rat) + 2 ^ 33) / 2 ^ 128 := by
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hq : (Q : ℚ) ≤ 2 ^ 126 := by exact_mod_cast hQ.le
  have hqq : (Q : ℚ) * Q ≤ 2 ^ 126 * Q := mul_le_mul_of_nonneg_right hq hq0
  unfold LeanPcs.extractionBound LeanPcs.completenessBound LeanPcs.verifierCallBound
  simp only [indexShape, logRows]
  push_cast
  ring_nf
  ring_nf at hqq
  linarith

/-- **The PCS layer's bound.** -/
theorem pcs_le (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q)
    (hQ : Q < 2 ^ 126) :
    Rpm.Pr (Rpm.run (experimentT adversary)) (PcsBreak LeanPcs.pcsExtractor) ≤
      3 * LeanPcs.extractionBound (Q + 2 ^ 33) + ((Q : Rat) + 2 ^ 33) / 2 ^ 128 := by
  refine (Rpm.Pr_mono _ fun o h ↦ pcsBreak_imp h).trans ((Pr_or_le _ _ _).trans ?_)
  exact (add_le_add (Pr_openingsBroken_le adversary hb)
    (Pr_indexNotExtracted_le adversary hb (by omega))).trans (pcs_arith Q hQ)

end Membership.Soundness

/-- info: 'Membership.Soundness.pcsBreak_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.pcsBreak_imp

/-- info: 'Membership.Soundness.ksExperiment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.ksExperiment_eq

/-- info: 'Membership.Soundness.Pr_openingsBroken_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_openingsBroken_le

/-- info: 'Membership.Soundness.Pr_indexNotExtracted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_indexNotExtracted_le

/-- info: 'Membership.Soundness.pcs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.pcs_le

end
