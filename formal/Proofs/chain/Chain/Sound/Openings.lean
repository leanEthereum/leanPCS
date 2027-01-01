module

public import Chain.Sound.PcsSplit
public import Pi2.Sound.Openings
import Chain.Reduce
import PcsUse.Chain
import PcsUse.Honest

/-!
# The openings' bound on a target

This file generalizes `Pi2.Sound.Openings` to a target. The traced experiment is a frame game (`experiment_frame`),
so `PcsUse.frame_extracted_last` bounds an accepted frame with one of its last three openings not extracted
(`Pr_openingsBroken_le`).
-/

@[expose] public section

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup statementOf)
open Security.Pi1 (Budget FrameAdversary reduceFrame)
open Security.Frame (recorded)
open PcsUse (Always always_true)
open PcsUse.Chain (cost_mono cost_bind cost_pure cost_map)

variable (T : Target)

/-- The setups' log is the record of their calls. It starts with the record of the first honest commitment, of which
any property `P` of that commitment's outcomes holds. -/
theorem always_recorded_setup_split {P : Option Spec.LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment T.shape T.words) P) :
    Always (recorded T.setup) fun z ↦
      ∀ st, z.1 = some st → st.log = z.2 ∧ ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.fixed, L1) := by
  unfold setup
  refine PcsUse.always_recorded_bind (P := fun p ↦ p.1.2 = p.2 ∧ P p.1)
    (PcsUse.Honest.always_and (always_recorded_honestCommitment _ _) (always_recorded_fst hP)) fun p hp ↦ ?_
  obtain ⟨⟨root, l1⟩, l1'⟩ := p
  obtain ⟨hl, hp⟩ := hp
  change l1 = l1' at hl
  subst hl
  rcases root with _ | root
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    generalize T.circuitAt root = C
    refine PcsUse.always_recorded_bind (always_recorded_honestCommitment C.setupShape (Spec.Pi2.setupWords C))
      fun q hq ↦ ?_
    obtain ⟨⟨pi2, l2⟩, l2'⟩ := q
    change l2 = l2' at hq
    subst hq
    rw [PcsUse.recorded_pure]
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      exact ⟨(congrArg (l1 ++ ·) (List.append_nil l2)).symm, l1, l2 ++ [], rfl, hp⟩

/-- The setups' log is the record of their calls. -/
theorem always_recorded_setup : Always (recorded T.setup) fun p ↦ ∀ st, p.1 = some st → st.log = p.2 :=
  (T.always_recorded_setup_split (always_true _)).mono fun _ h st hst ↦ (h st hst).1

/-- The setups, then the adversary given them (the default frame where a setup has no commitment). -/
def setupAdv (a : FrameAdversary) : Rpm.Comp (Option Setup × Security.Frame.Attempt) :=
  T.setup >>= fun s ↦ match s with
    | none => pure (none, default)
    | some st => (fun x ↦ (some st, x)) <$> a st

/-- π2's contract at the setups (none where it reverts). -/
def piopAt (a : Option Setup × Security.Frame.Attempt) : Bytes → Rpm.Comp (Option Bytes) :=
  match a.1 with
  | some st => fun input ↦ (·.map (statementOf (T.instanceAt st))) <$> reduceFrame (T.instanceAt st) input
  | none => fun _ ↦ pure none

/-- The recursion's outcome of a traced outcome. -/
def outcome (o : TraceOutcome) : Security.Recursion.Outcome := ⟨o.attempt, o.log, T.accepted o, o.setup.getD default⟩

/-- The traced experiment, read as the recursion's outcome, is a frame game. -/
theorem experiment_frame (a : FrameAdversary) :
    T.outcome <$> T.experimentT a =
      gOut <$> PcsUse.frameExperiment (T.setupAdv a) T.piopAt Security.Frame.concretePcsStatement Prod.snd := by
  unfold experimentT PcsUse.frameExperiment setupAdv
  rw [PcsUse.recorded_bind]
  conv_lhs => rw [← PcsUse.fst_recorded T.setup, bind_map_left]
  simp only [map_bind, bind_assoc, bind_map_left]
  refine PcsUse.Honest.bind_congr_always T.always_recorded_setup fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · simp only [PcsUse.recorded_pure, pure_bind, piopAt, PcsUse.frameAccepts_none, map_pure]
    rfl
  · simp only [PcsUse.recorded_map, bind_map_left, map_bind]
    refine bind_congr fun q ↦ ?_
    simp only [piopAt, frameAccepts_eq, map_pure, Functor.map_map]
    rw [hp st rfl, map_eq_bind_pure_comp]
    rfl

/-- The setup makes at most `2^41` calls. -/
theorem setup_cost : T.setup.QueryCostAtMost Rpm.permutationCallCost (2 ^ 41) := by
  unfold setup
  refine cost_mono (cost_bind (b := 2 ^ 40) (PcsUse.honestCommitment_cost _ _) fun p ↦ ?_) (by norm_num)
  obtain ⟨root, l1⟩ := p
  rcases root with _ | root
  · exact trivial
  · dsimp only
    generalize T.circuitAt root = C
    rw [← Nat.add_zero (2 ^ 40)]
    exact cost_bind (PcsUse.honestCommitment_cost _ _) fun _ ↦ cost_pure _ 0

variable {T}

/-- The setup and the adversary make at most `2^41 + Q` calls. -/
theorem setupAdv_cost {a : FrameAdversary} {Q : ℕ} (hb : Budget a Q) :
    (T.setupAdv a).QueryCostAtMost Rpm.permutationCallCost (2 ^ 41 + Q) := by
  refine cost_bind T.setup_cost fun s ↦ ?_
  rcases s with _ | st
  · exact trivial
  · exact cost_map _ (hb st)

theorem piopAt_cost (h : ∀ st, Shaped T.fold (T.instanceAt st)) (a : Option Setup × Security.Frame.Attempt)
    (input : Bytes) : (T.piopAt a input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
  obtain ⟨s, attempt⟩ := a
  rcases s with _ | st
  · exact trivial
  · show ((·.map (statementOf (T.instanceAt st))) <$> reduceFrame (T.instanceAt st) input).QueryCostAtMost
      Rpm.permutationCallCost (2 ^ 6)
    rw [reduceFrame_eq (h st)]
    exact cost_map _ (cost_map _ (reduceF_cost T.fold _ input))

/-- An accepted frame with one of its last three openings not extracted has probability at most
`3 · extractionBound (2^41 + Q + 2^6 + 64 · verifierCallBound)`. -/
theorem Pr_openingsBroken_le (h : ∀ st, Shaped T.fold (T.instanceAt st)) (a : FrameAdversary) {Q : ℕ}
    (hb : Budget a Q) :
    Rpm.Pr (Rpm.run (T.experimentF a)) T.OpeningsBroken ≤
      3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 64 * LeanPcs.verifierCallBound)) := by
  have e1 := T.Pr_traced h a fun t ↦ OpeningsBrokenOut (T.outcome t)
  have e2 := PcsUse.Pr_run_map T.outcome (T.experimentT a) OpeningsBrokenOut
  rw [T.experiment_frame, PcsUse.Pr_run_map] at e2
  calc _ = Rpm.Pr (Rpm.run (T.experimentF a)) fun o ↦ OpeningsBrokenOut (T.outcome o.coarse) := rfl
    _ = _ := e1.symm
    _ = _ := e2.symm
    _ ≤ Rpm.Pr (Rpm.run (PcsUse.frameExperiment (T.setupAdv a) T.piopAt
          Security.Frame.concretePcsStatement Prod.snd)) (fun z ↦ z.2.2 = true ∧
            ∃ o ∈ z.1.2.openings.drop (z.1.2.openings.length - 3),
              ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) := by
        refine PcsUse.Pr_run_mono _ fun z hz ↦ ?_
        unfold gOut OpeningsBrokenOut at hz
        split at hz
        · exact absurd hz.1 (by simp)
        · exact hz
    _ ≤ _ := by
        exact_mod_cast PcsUse.frame_extracted_last (T.setupAdv a) T.piopAt
          Security.Frame.concretePcsStatement Prod.snd 3 (setupAdv_cost hb) (piopAt_cost h)

end Chain.Target

end
