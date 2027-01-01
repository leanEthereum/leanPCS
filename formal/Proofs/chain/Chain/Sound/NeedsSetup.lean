module

public import Chain.Sound.Openings
public import Pi2.Sound.NeedsSetup
import PcsUse.Honest

/-!
# The setup's honest words on a target, extracted

This file generalizes `Pi2.Sound.NeedsSetup` to a target. leanPCS's extractor reads π2's setup's honest words under
its commitment, except with probability `setupBound Q` (`needs_setup`).
-/

@[expose] public section

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup)
open Security.Pi1 (Budget FrameAdversary)
open Security.Frame (recorded)
open PcsUse (Always CommitKnown always_true)

variable (T : Target)

/-- The instance at a setup has the circuit at its first commitment. -/
theorem instanceAt_circuit (st : Setup) : (T.instanceAt st).circuit = T.circuitAt st.fixed := rfl

theorem instanceAt_setup (st : Setup) : (T.instanceAt st).setup = st.pi2 := rfl

/-- The setups' log holds the root of π2's setup commitment. -/
theorem always_setup_known :
    Always T.setup fun s ↦ ∀ st, s = some st → CommitKnown st.pi2 (LeanPcs.commitQueries st.log) := by
  unfold setup
  refine PcsUse.always_bind (always_true _) fun p _ ↦ ?_
  obtain ⟨root, l1⟩ := p
  rcases root with _ | root
  · intro st h
    cases h
  · dsimp only
    generalize T.circuitAt root = C
    refine PcsUse.always_bind (PcsUse.always_honestCommitment _ _) fun q hq ↦ ?_
    obtain ⟨pi2, l2⟩ := q
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      exact (hq pi2 rfl).mono fun _ ↦ PcsUse.mem_commitQueries_append_right

/-- The experiment's log starts with the setups' log, which holds π2's setup commitment. -/
theorem always_experimentF_setup (a : FrameAdversary) :
    Always (T.experimentF a) fun o ↦ ∀ st, o.setup = some st →
      o.log.take st.log.length = st.log ∧ CommitKnown st.pi2 (LeanPcs.commitQueries st.log) := by
  unfold experimentF
  refine PcsUse.always_bind T.always_setup_known fun s hs ↦ ?_
  rcases s with _ | st
  · intro st' h
    cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    obtain ⟨attempt, log⟩ := q
    refine PcsUse.always_bind (always_true _) fun r _ ↦ ?_
    intro st' h
    cases h
    exact ⟨List.take_left' rfl, hs st rfl⟩

/-- π2's setup's words are not extracted from the setups' own log. -/
def SetupLogNotExtracted (o : OutcomeF) : Prop :=
  ∃ st, o.setup = some st ∧
    LeanPcs.pcsExtractor (T.circuitAt st.fixed).setupShape st.pi2 st.log ≠ some (setupWords (T.circuitAt st.fixed))

variable {T} in
/-- The setup's words not extracted is one of the two events. -/
theorem setupNotExtracted_imp {o : OutcomeF}
    (hk : ∀ st, o.setup = some st → o.log.take st.log.length = st.log ∧
      CommitKnown st.pi2 (LeanPcs.commitQueries st.log))
    (h : T.SetupNotExtracted o) : T.SetupLogNotExtracted o ∨ LogBad o.log := by
  obtain ⟨st, hs, hne⟩ := h
  rw [instanceAt_setup, instanceAt_circuit] at hne
  by_cases hb : LogBad o.log
  · exact Or.inr hb
  left
  obtain ⟨htake, hknown⟩ := hk st hs
  rw [← htake] at hknown
  have he := PcsUse.pcsExtractor_prefix (shape := (T.circuitAt st.fixed).setupShape) (not_or.mp hb).1
    (not_or.mp hb).2 hknown
  rw [he, htake] at hne
  exact ⟨st, hs, hne⟩

/-- The finer experiment is the setups and the adversary recorded, then the frame check. -/
theorem experimentF_eq_setupAdv (a : FrameAdversary) :
    T.experimentF a =
      recorded (T.setupAdv a) >>= fun z ↦ match z.1.1 with
        | none => pure ⟨none, default, [], none⟩
        | some st => (fun r ↦ (⟨some st, z.1.2, z.2, r⟩ : OutcomeF)) <$> T.acceptsF st z.1.2 := by
  unfold experimentF setupAdv
  rw [PcsUse.recorded_bind]
  conv_lhs => rw [← PcsUse.fst_recorded T.setup, bind_map_left]
  simp only [bind_assoc]
  refine PcsUse.Honest.bind_congr_always T.always_recorded_setup fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · simp only [PcsUse.recorded_pure, map_pure, pure_bind]
  · simp only [PcsUse.recorded_map, bind_map_left]
    rw [hp st rfl]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    rfl

variable {T} in
open Classical in
/-- The log's bad events have probability at most `Q₁ · 2Q₁ / 2^512 + Q₁² / 2^508` and
`Q₁ · 3Q₁ / 2^320 + Q₁² / 2^508`, at the `Q₁ = 2^41 + Q` calls of the setups and the adversary. -/
theorem Pr_logBad_le {a : FrameAdversary} {Q : ℕ} (hb : Budget a Q) :
    Rpm.Pr (Rpm.run (T.experimentF a)) (fun o ↦ LogBad o.log) ≤
      (((2 ^ 41 + Q : ℕ) : ℚ) * ((2 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 512 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
        (((2 ^ 41 + Q : ℕ) : ℚ) * ((3 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 320 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) := by
  rw [experimentF_eq_setupAdv]
  have hc := setupAdv_cost (T := T) hb
  refine (PcsUse.Pr_bind_le_prefix (recorded (T.setupAdv a)) _ (fun z ↦ LogBad z.2)
    (fun o : OutcomeF ↦ LogBad o.log) fun z hz ↦ ?_).trans ?_
  · obtain ⟨⟨s, attempt⟩, log⟩ := z
    rcases s with _ | st
    · exact not_logBad_nil
    · exact PcsUse.always_map ((always_true _).mono fun _ _ ↦ hz)
  · have h1 := PcsUse.capBad_le (T.setupAdv a) hc
    have h2 := PcsUse.fresh_le (T.setupAdv a) hc PcsUse.stableBad (b := 3 * (2 ^ 41 + Q))
      fun L m hL ↦ (PcsUse.card_stableBad_le L m).trans (Nat.mul_le_mul_left 3 hL.le)
    have h3 := PcsUse.Pr_run_or_le (recorded (T.setupAdv a))
      (fun z ↦ PcsUse.CapBad (LeanPcs.commitQueries z.2))
      (fun z ↦ PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries z.2))
    exact h3.trans (add_le_add h1 h2)

/-- π2's setup's words at the first commitment, cast to a common shape. -/
noncomputable def setupWordsAt {s0 : Spec.LeanPcs.Shape} (hsh : ∀ root, (T.circuitAt root).setupShape = s0)
    (b : Option Spec.LeanPcs.Commitment × Rpm.Log) : Vector K (2 ^ s0.n) :=
  match b.1 with
  | some root => hsh root ▸ setupWords (T.circuitAt root)
  | none => Vector.replicate _ 0

theorem setupWordsAt_some {s0 : Spec.LeanPcs.Shape} (hsh : ∀ root, (T.circuitAt root).setupShape = s0)
    (root : Spec.LeanPcs.Commitment) (l : Rpm.Log) :
    T.setupWordsAt hsh (some root, l) = hsh root ▸ setupWords (T.circuitAt root) := rfl

/-- The setups as `PcsUse.honestCommitGame`, the first honest commitment and then π2's setup's words. -/
noncomputable def setupGame {s0 : Spec.LeanPcs.Shape} (hsh : ∀ root, (T.circuitAt root).setupShape = s0) :
    Rpm.Comp ((Option Spec.LeanPcs.Commitment × Rpm.Log) × Option Spec.LeanPcs.Commitment × Unit) :=
  PcsUse.honestCommitGame s0 (Security.Frame.honestCommitment T.shape T.words) (T.setupWordsAt hsh)
    fun _ _ ↦ pure ()

/-- The setups' words not extracted from their log is the setups' game's `NotExtracted`. -/
theorem Pr_setupLog_le_game {s0 : Spec.LeanPcs.Shape} (hsh : ∀ root, (T.circuitAt root).setupShape = s0) :
    Rpm.Pr (Rpm.run T.setup) (fun s ↦ ∃ st, s = some st ∧
        LeanPcs.pcsExtractor (T.circuitAt st.fixed).setupShape st.pi2 st.log ≠
          some (setupWords (T.circuitAt st.fixed))) ≤
      Rpm.Pr (Rpm.run (recorded (T.setupGame hsh))) (PcsUse.NotExtracted s0 (T.setupWordsAt hsh)) := by
  rw [PcsUse.Pr_run_recorded]
  have himp : ∀ p : Option Setup × Rpm.Log, (∀ st, p.1 = some st → st.log = p.2) →
      (∃ st, p.1 = some st ∧
        LeanPcs.pcsExtractor (T.circuitAt st.fixed).setupShape st.pi2 st.log ≠
          some (setupWords (T.circuitAt st.fixed))) →
      ∃ st, p.1 = some st ∧
        LeanPcs.pcsExtractor (T.circuitAt st.fixed).setupShape st.pi2 p.2 ≠
          some (setupWords (T.circuitAt st.fixed)) := by
    rintro p hp ⟨st, hs, hne⟩
    refine ⟨st, hs, ?_⟩
    rw [← hp st hs]
    exact hne
  refine (PcsUse.Pr_run_le_of_always T.always_recorded_setup himp).trans ?_
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold setup setupGame PcsUse.honestCommitGame
  rw [PcsUse.recorded_bind, PcsUse.recorded_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun p E ↦ ?_) []
  obtain ⟨⟨root, l1⟩, lpre⟩ := p
  rcases root with _ | root
  · refine le_of_eq_of_le ?_ zero_le
    dsimp only
    rw [PcsUse.recorded_pure, map_pure]
    exact PcsUse.Pr_runFrom_pure_of_not E fun ⟨st, hs, _⟩ ↦ by cases hs
  · dsimp only
    simp only [Security.Frame.honestCommitment, bind_pure_comp, map_pure, PcsUse.recorded_map,
      PcsUse.recorded_recorded, Functor.map_map, Option.map_map]
    rw [PcsUse.Pr_runFrom_map, PcsUse.Pr_runFrom_map]
    simp only [PcsUse.NotExtracted, setupWordsAt_some, Option.map_eq_some_iff, Function.comp_apply,
      exists_exists_and_eq_and]
    generalize hsh root = h
    generalize T.circuitAt root = C at h ⊢
    refine (prEvent_mono _ _ _ fun r hr ↦ ?_).trans ((Pr_commit_cast h (setupWords C) lpre E).trans
      (prEvent_mono _ _ _ fun r hr ↦ ?_))
    · obtain ⟨c, hc, hne⟩ := hr
      exact ⟨c.commitment, by rw [hc]; rfl, hne⟩
    obtain ⟨c, hc, hne⟩ := hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨a, ha, hne⟩

/-- The setups' words not extracted from their own log, in the experiment, is the setups' event. -/
theorem Pr_setupLogNotExtracted_le_setup (a : FrameAdversary) :
    Rpm.Pr (Rpm.run (T.experimentF a)) T.SetupLogNotExtracted ≤
      Rpm.Pr (Rpm.run T.setup) (fun s ↦ ∃ st, s = some st ∧
        LeanPcs.pcsExtractor (T.circuitAt st.fixed).setupShape st.pi2 st.log ≠
            some (setupWords (T.circuitAt st.fixed))) := by
  unfold experimentF
  refine PcsUse.Pr_bind_le_prefix _ _ _ _ fun s hs ↦ ?_
  rcases s with _ | st
  · exact fun ⟨_, h, _⟩ ↦ by cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    obtain ⟨attempt, log⟩ := q
    refine PcsUse.always_bind (always_true _) fun r _ ↦ ?_
    rintro ⟨st', h, hne⟩
    cases h
    exact hs ⟨st, rfl, hne⟩

/-- At circuits of `2^(foldLogN T.fold)` positions, π2's setup's honest words are extracted from the calls of the
setups and the adversary, except with probability `setupBound Q`. -/
theorem needs_setup (hN : ∀ root, (T.circuitAt root).logN = foldLogN T.fold) :
    ∀ (a : FrameAdversary) (Q : Nat), Budget a Q → Q < 2 ^ 158 →
      Rpm.Pr (Rpm.run (T.experimentF a)) T.SetupNotExtracted ≤ setupBound Q := by
  intro a Q hb _
  have hsh : ∀ root, (T.circuitAt root).setupShape = setupShape0 T.fold := fun root ↦ setupShape_eq (hN root)
  have hv : (setupShape0 T.fold).Valid := (valid_fold T.fold).1
  refine (PcsUse.Pr_run_le_of_always (T.always_experimentF_setup a)
    (q := fun o ↦ T.SetupLogNotExtracted o ∨ LogBad o.log) fun o hk h ↦ setupNotExtracted_imp hk h).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ?_
  refine le_trans (add_le_add ((T.Pr_setupLogNotExtracted_le_setup a).trans
    ((T.Pr_setupLog_le_game hsh).trans ?_)) (Pr_logBad_le hb)) (setupBound_ge T.fold Q)
  exact PcsUse.honest_extracted_of (setupShape0 T.fold) _ (T.setupWordsAt hsh) (fun _ _ ↦ (pure () : Rpm.Comp Unit))
    hv (Qpre := 2 ^ 40) (Qcont := 0) (Ccommit := 2 ^ 22) (Copen := 2 ^ 31) (PcsUse.honestCommitment_cost _ _)
    (fun _ _ ↦ trivial) (fun _ ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ _) (setupCosts T.fold).1)
    (fun c z ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hv c z) (setupCosts T.fold).2) (by norm_num)

/-- The chain's challenges miss their bad sets, except with probability `chainBound Q`. -/
def NeedsChain (bad : BadSets) : Prop :=
  ∀ (a : FrameAdversary) (Q : Nat), Budget a Q → Q < 2 ^ 158 →
    Rpm.Pr (Rpm.run (T.experimentF a)) (T.ChainHit LeanPcs.pcsExtractor bad) ≤ chainBound Q

end Chain.Target

end
