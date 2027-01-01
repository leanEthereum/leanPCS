-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/PcsBound.lean`, for v5p at `2^22` rows and any circuit.
module

public import Plain.Soundness.Runs
public import Membership.Soundness.Honest
public import Membership.Soundness.PcsBound

/-!
# The PCS layer's bound

**`pcs_le`**: a frame accepted with the PIOP's claims that do not hold of the words extracted at `W`, `T` and of the
index's committed words is one of

* an accepted frame whose first three openings' claims are not all extracted (`OpeningsBroken`): the knowledge
  soundness experiment is a frame game (`ksExperiment_eq`, `PcsUse.frameExperiment`), so `PcsUse.frame_extracted_lt`
  at `k = 3` bounds it by `openingsTerm Q = 3 · extractionBound (setupCalls + Q + 2^9 + 3 · verifierCallBound)`;
* an index whose extracted words are not its committed ones (`IndexNotExtracted`), decided before the frame check:
  the setup and the adversary are a game with an honest commitment (`recorded_indexGame`), so
  `honest_extracted_at` bounds it by `indexTerm Q`, its honest commitment and opening at the index's `2^24` words.
-/

open LeanPCS

@[expose] public section

open Security

namespace Plain.Soundness

open PcsUse.Chain (cost_bind cost_map always_true)

open Spec Spec.Membership LeanPcs.Protocol Spec.Plain
open Membership.Soundness (OpeningsBroken claimExtracted_bytes honest_extracted_at)
open LeanPCS.Security.Frame (recorded)
open Plain.Model (setupCalls openingsTerm indexTerm)

/-! ## The events -/

variable (sigma : Array Nat)

/-- The index's extracted words are not its committed ones. -/
def IndexNotExtracted (o : TraceOutcome) : Prop :=
  ∃ index, o.index = some index ∧ LeanPcs.pcsExtractor plainIndexShape index o.log ≠ some (plainIndexWords sigma)

/-- **A PCS break is one of the two events.** -/
theorem pcsBreak_imp {o : TraceOutcome} (h : PcsBreak sigma LeanPcs.pcsExtractor o) :
    OpeningsBroken o.outcome ∨ IndexNotExtracted sigma o := by
  obtain ⟨hacc, v, hv, hL, hno⟩ := h
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨hA, hB⟩ := hc
  obtain ⟨v', hv', hi, -, -, -, hcl, -⟩ := view_of_accepted hacc
  rw [hv] at hv'
  cases hv'
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, -, hca, -⟩ := claimsOfInput_spec hcl
  obtain ⟨h1, h2, h3⟩ := _root_.Plain.Claims.claimsAt_lengths hca
  have hext : ∀ i < 3, ∀ c, v.claimBytes[i]? = some c → PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log c :=
    fun i hi c hc' ↦ by
      by_contra hne
      rw [← hL, List.getElem?_map, Option.map_eq_some_iff] at hc'
      obtain ⟨op, hop, rfl⟩ := hc'
      exact hA ⟨hacc, i, hi, op, hop, hne⟩
  obtain ⟨W, hW, hhW⟩ := claimExtracted_bytes h1 (by decide) (hext 0 (by norm_num) _ rfl)
  obtain ⟨I, hI, hhI⟩ := claimExtracted_bytes h2 (by decide) (hext 1 (by norm_num) _ rfl)
  obtain ⟨T, hT, hhT⟩ := claimExtracted_bytes h3 (by decide) (hext 2 (by norm_num) _ rfl)
  have hIw : LeanPcs.pcsExtractor plainIndexShape v.index o.log = some (plainIndexWords sigma) := by
    by_contra hne
    exact hB ⟨v.index, hi, hne⟩
  have hIe : I = (plainIndexWords sigma) := by
    have := hI.symm.trans hIw
    exact Option.some.inj this
  subst hIe
  exact hno ⟨W, T, hW, hT, hhW, hhI, hhT⟩

/-! ## The knowledge-soundness experiment as a frame game -/

/-- The setup, then the adversary, its calls not recorded. -/
def setupAdv (adversary : Security.Membership.Adversary) :
    Rpm.Comp (Option Spec.LeanPcs.Commitment × Security.Frame.Attempt) :=
  setupC sigma >>= fun i ↦ (fun a ↦ (i, a)) <$> adv adversary i

/-- The PIOP contract at the setup's commitment (none: it reverts). -/
def piopAt (a : Option Spec.LeanPcs.Commitment × Security.Frame.Attempt) : Bytes → Rpm.Comp (Option Bytes) :=
  match a.1 with
  | some index => Plain.Model.piop index
  | none => fun _ ↦ pure none

/-- **The knowledge-soundness experiment is a frame game.** -/
theorem ksExperiment_eq (adversary : Security.Membership.Adversary) :
    Plain.Model.knowledgeSoundnessExperiment sigma adversary =
      (fun z ↦ (⟨z.1.2, z.2.1, z.2.2⟩ : Security.Membership.Outcome)) <$>
        PcsUse.frameExperiment (setupAdv sigma adversary) piopAt Security.Frame.idealPcsStatement Prod.snd := by
  unfold Plain.Model.knowledgeSoundnessExperiment PcsUse.frameExperiment setupAdv
  rw [PcsUse.recorded_bind]
  simp only [map_bind, bind_assoc, Functor.map_map]
  show recorded (setupC sigma) >>= _ = recorded (setupC sigma) >>= _
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · simp only [adv, map_pure, PcsUse.recorded_pure, pure_bind, piopAt, PcsUse.frameAccepts_none, List.append_nil]
  · simp only [adv, PcsUse.recorded_map, bind_map_left]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [piopAt, Plain.Model.accepts, map_eq_bind_pure_comp]
    rfl

theorem setupAdv_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    (setupAdv sigma adversary).QueryCostAtMost Rpm.permutationCallCost (setupCalls + Q) :=
  cost_bind (setupC_cost sigma) fun i ↦ cost_map _ (adv_cost h i)

theorem piopAt_cost (a : Option Spec.LeanPcs.Commitment × Security.Frame.Attempt) (input : Bytes) :
    (piopAt a input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 9) := by
  obtain ⟨i, attempt⟩ := a
  cases i with
  | none => exact trivial
  | some index => exact piop_cost index input

/-- **The openings' bound.** -/
theorem Pr_openingsBroken_le (adversary : Security.Membership.Adversary) {Q : ℕ} (h : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentT sigma adversary)) (fun o ↦ OpeningsBroken o.outcome) ≤
      openingsTerm Q := by
  rw [← Pr_experiment, ksExperiment_eq, PcsUse.Pr_run_map, openingsTerm,
    show 2 ^ 15 - 2 = LeanPcs.verifierCallBound from rfl]
  exact_mod_cast PcsUse.frame_extracted_lt (setupAdv sigma adversary) piopAt Security.Frame.idealPcsStatement Prod.snd 3
    (setupAdv_cost sigma h) piopAt_cost

/-! ## The index -/

/-- The setup and the adversary as a game with an honest commitment. -/
def indexGame (adversary : Security.Membership.Adversary) :
    Rpm.Comp (Unit × Option Spec.LeanPcs.Commitment × Security.Frame.Attempt) :=
  PcsUse.honestCommitGame plainIndexShape (pure ()) (fun _ ↦ plainIndexWords sigma) (fun _ c ↦ adv adversary c)

/-- **The game with an honest commitment, recorded, is the setup's and the adversary's records.** -/
theorem recorded_indexGame (adversary : Security.Membership.Adversary) :
    recorded (indexGame sigma adversary) =
      (fun z ↦ (((), z.1.1, z.2.1), z.1.2 ++ z.2.2)) <$> PcsUse.recordedSeq (setupC sigma) (adv adversary) := by
  unfold indexGame PcsUse.honestCommitGame PcsUse.recordedSeq setupC
  rw [pure_bind, PcsUse.recorded_bind, PcsUse.recorded_map, bind_map_left, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [PcsUse.recorded_bind, map_bind, map_bind]
  refine bind_congr fun q ↦ ?_
  simp only [PcsUse.recorded_pure, map_pure, List.append_nil]

/-- **The index's bound.** -/
theorem Pr_indexNotExtracted_le (adversary : Security.Membership.Adversary) {Q : ℕ} (h : Budget adversary Q)
    (hQ : Q < 2 ^ 250) :
    Rpm.Pr (Rpm.run (experimentT sigma adversary)) (IndexNotExtracted sigma) ≤ indexTerm Q := by
  rw [experimentT_eq]
  refine (PcsUse.Pr_bind_le_prefix _ _ (fun z ↦ ∃ index, z.1.1 = some index ∧
    LeanPcs.pcsExtractor plainIndexShape index (z.1.2 ++ z.2.2) ≠ some (plainIndexWords sigma)) _
      fun z hz ↦ ?_).trans ?_
  · unfold checkWith
    split
    · rintro ⟨i, hi, -⟩
      cases hi
    · rename_i index hidx
      refine PcsUse.always_map ((always_true _).mono fun r _ ⟨i, hi, hne⟩ ↦ hz ⟨index, hidx, ?_⟩)
      cases hi
      exact hne
  · have e := PcsUse.Pr_run_map (fun z ↦ (((), z.1.1, z.2.1), z.1.2 ++ z.2.2))
      (PcsUse.recordedSeq (setupC sigma) (adv adversary))
      (PcsUse.NotExtracted plainIndexShape fun _ ↦ plainIndexWords sigma)
    rw [← recorded_indexGame sigma] at e
    calc _ = Rpm.Pr (Rpm.run (recorded (indexGame sigma adversary)))
          (PcsUse.NotExtracted plainIndexShape fun _ ↦ plainIndexWords sigma) := e.symm
      _ ≤ _ := honest_extracted_at plainIndexShape (pure ()) (fun _ ↦ plainIndexWords sigma)
          (fun _ c ↦ adv adversary c)
          (by decide) (Qpre := 0) trivial (fun _ c ↦ adv_cost h c) (by omega)
      _ = _ := by
        rw [commitCost_index, openCost_index, indexTerm, Nat.zero_add, Nat.zero_add,
          ← Nat.add_assoc]
        norm_num [plainIndexShape, plainLogRows]

/-! ## The bound -/

/-- **The PCS layer's bound.** -/
theorem pcs_le (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q)
    (hQ : Q < 2 ^ 250) :
    Rpm.Pr (Rpm.run (experimentT sigma adversary)) (PcsBreak sigma LeanPcs.pcsExtractor) ≤
      openingsTerm Q + indexTerm Q :=
  (Rpm.Pr_mono _ fun _ h ↦ pcsBreak_imp sigma h).trans ((PcsUse.Pr_or_le _ _ _).trans
    (add_le_add (Pr_openingsBroken_le sigma adversary hb) (Pr_indexNotExtracted_le sigma adversary hb hQ)))

end Plain.Soundness

end
