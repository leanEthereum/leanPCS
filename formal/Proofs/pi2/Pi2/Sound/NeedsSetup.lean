module

public import Pi2.Sound.End
public import Pi1.Sound.Game
public import Pi2.Sound.Openings
import PcsUse.Honest
import PcsUse.Games
public import PcsUse.Complete
public import PcsUse.Prefix
import PcsUse.Basic
public import PcsUse.Cost

/-!
# The setup's honest words, extracted

`Needs.setup`: in the recursion's experiment, leanPCS's extractor reads π2's setup's honest words (`setupWords`) under
its commitment from the calls of the setups and the adversary, but with probability `setupBound Q`
(`needs_setup`). Two events cover the words not extracted (`setupNotExtracted_imp`):

* **`SetupLogNotExtracted`**: the words are not extracted from the setups' own log. The setups are a game with an
  honest commitment (π1's commitment, then π2's at π1's circuit: `PcsUse.honestCommitGame`, `setupGame`), so
  `PcsUse.honest_extracted_of` bounds it (`Pr_setupLogNotExtracted_le_setup`), at π2's setup commitment's and honest
  opening's own counts (`setupCosts`: `2^22` and `2^31` calls); the adversary, who is given the setups' log, plays no
  part in it.
* **`LogBad`**: the log of the setups and the adversary has a bad step (`PcsUse.CapBad`) or a fresh answer in
  `PcsUse.stableBad` (`PcsUse.FreshBad`); off it, the extractor reads from the whole log what it reads from the
  setups' (`PcsUse.pcsExtractor_prefix`: the setups' log holds π2's commitment's root and out-of-domain point,
  `always_experimentF_setup`). `PcsUse.capBad_le` and `PcsUse.fresh_le` bound it on the setups and the adversary
  (`Pr_logBad_le`).

**`needs_of`**: `Needs` from `Algebra` and the chain's bound alone (`NeedsChain`, `Needs.chain`'s statement).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2
open Security.Recursion (Setup Adversary deployments instanceAt circuitAt)
open Security.Frame (recorded)
open PcsUse (Always CommitKnown)

/-- The instance at a setup has the circuit at its π1 commitment. -/
theorem instanceAt_circuit (d : Spec.Recursion.Deployment) (st : Setup) :
    (instanceAt d st).circuit = circuitAt d st.pi1 := by
  simp only [Security.Recursion.instanceAt, Spec.Recursion.instanceAt, Security.Recursion.circuitAt,
    Spec.Recursion.circuitAt]

theorem instanceAt_setup (d : Spec.Recursion.Deployment) (st : Setup) : (instanceAt d st).setup = st.pi2 := by
  simp only [Security.Recursion.instanceAt, Spec.Recursion.instanceAt]

/-! ## The setups' log holds π2's commitment -/

/-- **The setups' log holds π2's setup commitment's root and out-of-domain point.** -/
theorem always_setup_known (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    Always (Security.Recursion.setup d program) fun s ↦ ∀ st, s = some st →
      CommitKnown (circuitAt d st.pi1).setupShape st.pi2 (LeanPcs.commitQueries st.log) := by
  unfold Security.Recursion.setup
  refine PcsUse.always_bind (always_true _) fun p _ ↦ ?_
  obtain ⟨pi1, l1⟩ := p
  rcases pi1 with _ | pi1
  · intro st h
    cases h
  · dsimp only
    generalize hC : circuitAt d pi1 = C
    refine PcsUse.always_bind (PcsUse.always_honestCommitment _ _) fun q hq ↦ ?_
    obtain ⟨pi2, l2⟩ := q
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      rw [hC]
      exact (hq pi2 rfl).mono fun _ ↦ PcsUse.mem_commitQueries_append_right

/-- **The experiment's log starts with the setups' log, which holds π2's setup commitment.** -/
theorem always_experimentF_setup (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) :
    Always (experimentF fold d program adversary) fun o ↦ ∀ st, o.setup = some st →
      o.log.take st.log.length = st.log ∧
        CommitKnown (circuitAt d st.pi1).setupShape st.pi2 (LeanPcs.commitQueries st.log) := by
  unfold experimentF
  refine PcsUse.always_bind (always_setup_known d program) fun s hs ↦ ?_
  rcases s with _ | st
  · intro st' h
    cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    obtain ⟨attempt, log⟩ := q
    refine PcsUse.always_bind (always_true _) fun r _ ↦ ?_
    intro st' h
    cases h
    exact ⟨List.take_left' rfl, hs st rfl⟩

/-! ## The two events -/

/-- **π2's setup's words are not extracted from the setups' own log.** -/
def SetupLogNotExtracted (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  ∃ st, o.setup = some st ∧
    LeanPcs.pcsExtractor (circuitAt d st.pi1).setupShape st.pi2 st.log ≠ some (setupWords (circuitAt d st.pi1))

/-- **A log's transcript with a bad step or a fresh answer in `stableBad`.** -/
def LogBad (log : Rpm.Log) : Prop :=
  PcsUse.CapBad (LeanPcs.commitQueries log) ∨ PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries log)

theorem not_logBad_nil : ¬ LogBad [] := by
  rintro (h | ⟨t, ht, -⟩)
  · exact h fun t ht ↦ by simp [LeanPcs.commitQueries] at ht
  · simp [LeanPcs.commitQueries] at ht

/-- **The setup's words not extracted is one of the two events.** -/
theorem setupNotExtracted_imp {d : Spec.Recursion.Deployment} {o : OutcomeF}
    (hk : ∀ st, o.setup = some st → o.log.take st.log.length = st.log ∧
      CommitKnown (circuitAt d st.pi1).setupShape st.pi2 (LeanPcs.commitQueries st.log))
    (h : SetupNotExtracted d o) : SetupLogNotExtracted d o ∨ LogBad o.log := by
  obtain ⟨st, hs, hne⟩ := h
  rw [instanceAt_setup, instanceAt_circuit] at hne
  by_cases hb : LogBad o.log
  · exact Or.inr hb
  left
  obtain ⟨htake, hknown⟩ := hk st hs
  rw [← htake] at hknown
  have he := PcsUse.pcsExtractor_prefix (not_or.mp hb).1 (not_or.mp hb).2 hknown
  rw [he, htake] at hne
  exact ⟨st, hs, hne⟩

/-! ## The log's bad events -/

/-- **The experiment, finer, is the setups and the adversary recorded, then the frame check.** -/
theorem experimentF_eq_setupAdv (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) :
    experimentF fold d program adversary =
      recorded (setupAdv d program adversary) >>= fun z ↦ match z.1.1 with
        | none => pure ⟨none, default, [], none⟩
        | some st => (fun r ↦ (⟨some st, z.1.2, z.2, r⟩ : OutcomeF)) <$> acceptsF fold d st z.1.2 := by
  unfold experimentF setupAdv
  rw [PcsUse.recorded_bind]
  conv_lhs => rw [← PcsUse.fst_recorded (Security.Recursion.setup d program), bind_map_left]
  simp only [bind_assoc]
  refine PcsUse.Honest.bind_congr_always (always_recorded_setup d program) fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · simp only [PcsUse.recorded_pure, map_pure, pure_bind]
  · simp only [PcsUse.recorded_map, bind_map_left]
    rw [hp st rfl]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    rfl

open Classical in
/-- **The log's bad events**: at most `Q₁ · 2Q₁ / 2^512 + Q₁² / 2^508` and `Q₁ · 3Q₁ / 2^320 + Q₁² / 2^508`, the
setups' and the adversary's `Q₁ = 2^41 + Q` calls. -/
theorem Pr_logBad_le {fold : Fold} {d : Spec.Recursion.Deployment} (program : Spec.KeccakVm.Program)
    {adversary : Adversary} {Q : ℕ} (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (fun o ↦ LogBad o.log) ≤
      (((2 ^ 41 + Q : ℕ) : ℚ) * ((2 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 512 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
        (((2 ^ 41 + Q : ℕ) : ℚ) * ((3 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 320 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) := by
  rw [experimentF_eq_setupAdv]
  have hc := setupAdv_cost (d := d) (program := program) hb
  refine (PcsUse.Pr_bind_le_prefix (recorded (setupAdv d program adversary)) _ (fun z ↦ LogBad z.2)
    (fun o : OutcomeF ↦ LogBad o.log) fun z hz ↦ ?_).trans ?_
  · obtain ⟨⟨s, attempt⟩, log⟩ := z
    rcases s with _ | st
    · exact not_logBad_nil
    · exact PcsUse.always_map ((always_true _).mono fun _ _ ↦ hz)
  · have h1 := PcsUse.capBad_le (setupAdv d program adversary) hc
    have h2 := PcsUse.fresh_le (setupAdv d program adversary) hc PcsUse.stableBad (b := 3 * (2 ^ 41 + Q))
      fun L m hL ↦ (PcsUse.card_stableBad_le L m).trans (Nat.mul_le_mul_left 3 hL.le)
    have h3 := PcsUse.Pr_run_or_le (recorded (setupAdv d program adversary))
      (fun z ↦ PcsUse.CapBad (LeanPcs.commitQueries z.2))
      (fun z ↦ PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries z.2))
    exact h3.trans (add_le_add h1 h2)

/-! ## The setups' log -/

/-- π2's setup's shape at a deployment whose circuits have `2^(foldLogN fold)` positions. -/
def setupShape0 (fold : Fold) : Spec.LeanPcs.Shape := ⟨foldLogN fold, Spec.Frame.logInvRate⟩

theorem setupShape_eq {fold : Fold} {C : Circuit} (hN : C.logN = foldLogN fold) : C.setupShape = setupShape0 fold := by
  simp only [Circuit.setupShape, stackVars, hN, minLogStack, setupShape0]
  cases fold <;> rfl

/-- π2's setup's words at π1's commitment, cast to the deployment's shape. -/
noncomputable def setupWordsAt (d : Spec.Recursion.Deployment) {s0 : Spec.LeanPcs.Shape}
    (hsh : ∀ pi1, (circuitAt d pi1).setupShape = s0) (b : Option Spec.LeanPcs.Commitment × Rpm.Log) :
    Vector K (2 ^ s0.n) :=
  match b.1 with
  | some pi1 => hsh pi1 ▸ setupWords (circuitAt d pi1)
  | none => Vector.replicate _ 0

theorem setupWordsAt_some (d : Spec.Recursion.Deployment) {s0 : Spec.LeanPcs.Shape}
    (hsh : ∀ pi1, (circuitAt d pi1).setupShape = s0) (pi1 : Spec.LeanPcs.Commitment) (l : Rpm.Log) :
    setupWordsAt d hsh (some pi1, l) = hsh pi1 ▸ setupWords (circuitAt d pi1) := rfl

/-- **The setups as `PcsUse.honestCommitGame`**: π1's honest commitment, then π2's setup's words. -/
noncomputable def setupGame (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) {s0 : Spec.LeanPcs.Shape}
    (hsh : ∀ pi1, (circuitAt d pi1).setupShape = s0) :
    Rpm.Comp ((Option Spec.LeanPcs.Commitment × Rpm.Log) × Option Spec.LeanPcs.Commitment × Unit) :=
  PcsUse.honestCommitGame s0
    (Security.Frame.honestCommitment (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape))
    (setupWordsAt d hsh) fun _ _ ↦ pure ()

/-- An honest commitment's words not extracted, at a shape equal to another. -/
theorem Pr_commit_cast {s s0 : Spec.LeanPcs.Shape} (h : s = s0) (w : Vector K (2 ^ s.n)) (l : Rpm.Log)
    (E : PcsUse.Edges) :
    Pr{let r ← PcsUse.runFrom (recorded (Spec.LeanPcs.Prover.commit Rpm.queryPermutation s w)) E}[
        ∃ c, r.1.map (·.commitment) = some c ∧ LeanPcs.pcsExtractor s c (l ++ r.2) ≠ some w] ≤
      Pr{let r ← PcsUse.runFrom (recorded (Spec.LeanPcs.Prover.commit Rpm.queryPermutation s0 (h ▸ w))) E}[
        ∃ c, r.1.map (·.commitment) = some c ∧ LeanPcs.pcsExtractor s0 c (l ++ r.2) ≠ some (h ▸ w)] := by
  subst h
  exact le_rfl

/-- **The setups' words not extracted from their log is the setups' game's `NotExtracted`.** -/
theorem Pr_setupLog_le_game (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) {s0 : Spec.LeanPcs.Shape}
    (hsh : ∀ pi1, (circuitAt d pi1).setupShape = s0) :
    Rpm.Pr (Rpm.run (Security.Recursion.setup d program)) (fun s ↦ ∃ st, s = some st ∧
        LeanPcs.pcsExtractor (circuitAt d st.pi1).setupShape st.pi2 st.log ≠ some (setupWords (circuitAt d st.pi1))) ≤
      Rpm.Pr (Rpm.run (recorded (setupGame d program hsh))) (PcsUse.NotExtracted s0 (setupWordsAt d hsh)) := by
  rw [PcsUse.Pr_run_recorded]
  have himp : ∀ p : Option Setup × Rpm.Log, (∀ st, p.1 = some st → st.log = p.2) →
      (∃ st, p.1 = some st ∧
        LeanPcs.pcsExtractor (circuitAt d st.pi1).setupShape st.pi2 st.log ≠ some (setupWords (circuitAt d st.pi1))) →
      ∃ st, p.1 = some st ∧
        LeanPcs.pcsExtractor (circuitAt d st.pi1).setupShape st.pi2 p.2 ≠ some (setupWords (circuitAt d st.pi1)) := by
    rintro p hp ⟨st, hs, hne⟩
    refine ⟨st, hs, ?_⟩
    rw [← hp st hs]
    exact hne
  refine (PcsUse.Pr_run_le_of_always (always_recorded_setup d program) himp).trans ?_
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold Security.Recursion.setup setupGame PcsUse.honestCommitGame
  rw [PcsUse.recorded_bind, PcsUse.recorded_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun p E ↦ ?_) []
  obtain ⟨⟨pi1, l1⟩, lpre⟩ := p
  rcases pi1 with _ | pi1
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
    generalize hsh pi1 = h
    generalize circuitAt d pi1 = C at h ⊢
    refine (prEvent_mono _ _ _ fun r hr ↦ ?_).trans ((Pr_commit_cast h (setupWords C) lpre E).trans
      (prEvent_mono _ _ _ fun r hr ↦ ?_))
    · obtain ⟨c, hc, hne⟩ := hr
      exact ⟨c.commitment, by rw [hc]; rfl, hne⟩
    obtain ⟨c, hc, hne⟩ := hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨a, ha, hne⟩

/-! ## The setup's bound -/

/-- The setups' words not extracted from their own log, in the experiment: the setups' event. -/
theorem Pr_setupLogNotExtracted_le_setup (fold : Fold) (d : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (SetupLogNotExtracted d) ≤
      Rpm.Pr (Rpm.run (Security.Recursion.setup d program)) (fun s ↦ ∃ st, s = some st ∧
        LeanPcs.pcsExtractor (circuitAt d st.pi1).setupShape st.pi2 st.log ≠
            some (setupWords (circuitAt d st.pi1))) := by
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

/-- **π2's setup's commitment and honest opening**: at most `2^22` and `2^31` calls (`commitCost`, `openCost`: `2^23`
or `2^24` words at leanPCS's rate). -/
theorem setupCosts (fold : Fold) :
    LeanPcs.Zk.Masked.Calls.commitCost (setupShape0 fold) ≤ 2 ^ 22 ∧
      LeanPcs.Zk.Masked.Calls.openCost Spec.Prover.grindTries (setupShape0 fold) ≤ 2 ^ 31 := by
  cases fold <;> decide +kernel

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The setup's bound, as the events' sum.** -/
theorem setupBound_ge (fold : Fold) (Q : ℕ) :
    (Security.LeanPcs.completenessBound (2 ^ 40 + 0) + Security.LeanPcs.extractionBound (2 ^ 40 + (2 ^ 22 + (0 + 2 ^
      31))) +
        ((setupShape0 fold).n : ℚ) / 2 ^ 192) +
      ((((2 ^ 41 + Q : ℕ) : ℚ) * ((2 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 512 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
        (((2 ^ 41 + Q : ℕ) : ℚ) * ((3 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 320 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) ≤
      setupBound Q := by
  have hc : Security.LeanPcs.completenessBound (2 ^ 40 + 0) + Security.LeanPcs.extractionBound (2 ^ 40 + (2 ^ 22 + (0 +
    2 ^ 31))) +
      ((setupShape0 fold).n : ℚ) / 2 ^ 192 ≤ 1 / 2 ^ 119 := by
    cases fold <;> norm_num [Security.LeanPcs.completenessBound, Security.LeanPcs.extractionBound, setupShape0,
      foldLogN]
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  set B : ℚ := ((2 ^ 41 + Q : ℕ) : ℚ) with hB
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hBA : B ≤ (Q : ℚ) + 2 ^ 42 := by rw [hB]; push_cast; linarith
  have hsq : B ^ 2 ≤ ((Q : ℚ) + 2 ^ 42) ^ 2 := pow_le_pow_left₀ hB0 hBA 2
  have e2 : (((2 * (2 ^ 41 + Q) : ℕ) : ℚ)) = 2 * B := by rw [hB]; push_cast; ring
  have e3 : (((3 * (2 ^ 41 + Q) : ℕ) : ℚ)) = 3 * B := by rw [hB]; push_cast; ring
  rw [e2, e3]
  unfold setupBound
  nlinarith [sq_nonneg B]

/-- **`Needs.setup`**: at circuits of `2^(foldLogN fold)` positions, π2's setup's honest words are extracted from the
calls of the setups and the adversary but with probability `setupBound Q`. -/
theorem needs_setup {fold : Fold} (hN : ∀ d ∈ deployments fold, ∀ pi1, (circuitAt d pi1).logN = foldLogN fold) :
    ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
      Budget adversary Q → Q < 2 ^ 149 →
      Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (SetupNotExtracted d) ≤ setupBound Q := by
  intro d hd program adversary Q hb _
  have hsh : ∀ pi1, (circuitAt d pi1).setupShape = setupShape0 fold := fun pi1 ↦ setupShape_eq (hN d hd pi1)
  have hv : (setupShape0 fold).Valid := (valid_fold fold).1
  refine (PcsUse.Pr_run_le_of_always (always_experimentF_setup fold d program adversary)
    (q := fun o ↦ SetupLogNotExtracted d o ∨ LogBad o.log) fun o hk h ↦ setupNotExtracted_imp hk h).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ?_
  refine le_trans (add_le_add ((Pr_setupLogNotExtracted_le_setup fold d program adversary).trans
    ((Pr_setupLog_le_game d program hsh).trans ?_)) (Pr_logBad_le program hb)) (setupBound_ge fold Q)
  exact PcsUse.honest_extracted_of (setupShape0 fold) _ (setupWordsAt d hsh) (fun _ _ ↦ (pure () : Rpm.Comp Unit)) hv
    (Qpre := 2 ^ 40) (Qcont := 0) (Ccommit := 2 ^ 22) (Copen := 2 ^ 31) (PcsUse.honestCommitment_cost _ _)
    (fun _ _ ↦ trivial) (fun _ ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ _) (setupCosts fold).1)
    (fun c z ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hv c z) (setupCosts fold).2) (by norm_num)

/-- **`Needs.chain`'s statement**: the chain's challenges miss their bad sets but with probability `chainBound Q`. -/
def NeedsChain (fold : Fold) (bad : BadSets) : Prop :=
  ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 149 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (ChainHit LeanPcs.pcsExtractor fold bad d) ≤
      chainBound Q

/-- **`Needs`, its setup part proved** (`needs_setup` at `Algebra`'s circuits), from the chain's bound. -/
theorem needs_of {fold : Fold} {cells : Security.Recursion.StreamCells} {bad : BadSets}
    (alg : Algebra fold cells bad) (chain : NeedsChain fold bad) : Needs fold bad :=
  ⟨needs_setup fun d hd pi1 ↦ by
    have h := alg.hLogN d hd ⟨pi1, default, []⟩
    rwa [instanceAt_circuit] at h, chain⟩

end Pi2.Sound

end
