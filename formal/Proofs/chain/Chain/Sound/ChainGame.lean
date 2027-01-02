module

public import Chain.Sound.ChainRounds
public import Pi2.Sound.ChainGame

/-!
# π2's chain in the experiment on a target

This file generalizes `Pi2.Sound.ChainGame` to a target. The chain's event (`ChainHit`) is no likelier than
`ChainHitV` in the experiment cut after π2's verifier's chain (`Pr_chainHit_le`).
-/

@[expose] public section

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 LeanPcs.Protocol LeanPcs.Field Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open Security.Recursion (Setup)
open Security.Pi1 (FrameAdversary)
open Security.Frame (recorded)
open PcsUse (Always RunIn FwdIn always_true)

variable (T : Target)

/-- π2's verifier's chain in the experiment. Where the frame has a PIOP input and a statement, it is the chain and the
reduction that π2's verifier reads. -/
def chainF (st : Setup) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option (Option ChainView × Option Reduced)) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some _ => some <$> reduceF T.fold (T.instanceAt st) input
  | _, _ => pure none

/-- The experiment cut after π2's verifier's chain is the setups and the adversary, recorded, then the chain. -/
def experimentV (a : FrameAdversary) : Rpm.Comp OutcomeV :=
  recorded (T.setupAdv a) >>= fun z ↦ match z.1.1 with
    | none => pure (z, none)
    | some st => (fun x ↦ (z, x)) <$> T.chainF st z.1.2

/-- A challenge is in its bad set before the openings. π2's verifier reads a chain and a reduction off the frame's
PIOP input, `W` and `Q` are extracted from the log of the setups and the adversary, and a challenge of the chain is in
its bad set. -/
def ChainHitV (v : OutcomeV) : Prop :=
  ∃ st input P c R, v.1.1.1 = some st ∧ Spec.Frame.piopInput v.1.1.2.data = some input ∧
    publicInputOf (input.take claimBytesLen) = some P ∧ v.2 = some (some c, some R) ∧
    c.seedMsg = T.fold.name ++ (T.instanceAt st).iv ++ input.take claimBytesLen ∧
    c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf T.fold) ∧
    verifyCore T.fold (T.instanceAt st).spec (statementWords P) (input.drop claimBytesLen) c.rates = some R ∧
    ∃ W Q, LeanPcs.pcsExtractor (T.instanceAt st).circuit.witnessShape (wCommit R) v.1.2 = some W ∧
      LeanPcs.pcsExtractor (quotientShape (T.instanceAt st).circuit) (qCommit R) v.1.2 = some Q ∧
      badHit T.fold badSets (T.instanceAt st) (statementWords P) (input.drop claimBytesLen) c.rates W Q

variable {T} in
/-- A chain hit after the chain is a hit before the openings, where the reads keep the verifier's chain and
reduction. -/
theorem chainHitV_of {st : Setup} {attempt : Security.Frame.Attempt} {log : Rpm.Log}
    {p : Option ChainView × Option Reduced} {reads : Option ReadsF}
    (hr : ∀ rd, reads = some rd → rd.chain = p.1 ∧ rd.reduced = p.2)
    (h : T.ChainHit LeanPcs.pcsExtractor badSets ⟨some st, attempt, log, reads⟩) :
    T.ChainHitV (((some st, attempt), log), some p) := by
  obtain ⟨-, v, W, Q, hv, hW, hQ, hbad⟩ := h
  obtain ⟨hs, hin', -, hP, hreads, hseed, hsegs, hcore, -⟩ := hv
  obtain ⟨h1, h2⟩ := hr _ hreads
  have e : st = v.st := Option.some.inj hs
  subst e
  exact ⟨_, v.input, v.publicInput, v.chain, v.reduced, rfl, hin', hP, congrArg some (Prod.ext h1.symm h2.symm), hseed,
    hsegs, hcore, W, Q, hW, hQ, hbad⟩

/-- The chain's event is no likelier than `ChainHitV` in the cut experiment. -/
theorem Pr_chainHit_le (a : FrameAdversary) :
    Rpm.Pr (Rpm.run (T.experimentF a)) (T.ChainHit LeanPcs.pcsExtractor badSets) ≤
      Rpm.Pr (Rpm.run (T.experimentV a)) T.ChainHitV := by
  rw [experimentF_eq_setupAdv]
  unfold experimentV
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun z E ↦ ?_) [])
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · exact Pr_runFrom_pure_le _ _ (fun h ↦ by simp [ChainHit, OutcomeF.coarse, accepted] at h) _ _ E
  · dsimp only
    unfold acceptsF chainF
    rcases hin : Spec.Frame.piopInput attempt.data with _ | input
    · rw [map_pure]
      exact Pr_runFrom_pure_le _ _
          (fun h ↦ by simp [ChainHit, OutcomeF.coarse, accepted, verdict] at h) _ _ E
    rcases hst : Spec.Frame.statement attempt.data with _ | statement
    · rw [map_pure]
      exact Pr_runFrom_pure_le _ _
          (fun h ↦ by simp [ChainHit, OutcomeF.coarse, accepted, verdict] at h) _ _ E
    generalize reduceF T.fold (T.instanceAt st) input = R
    rw [map_bind, Functor.map_map]
    apply Pr_runFrom_prefix_le
    intro p hV
    refine PcsUse.always_map ?_
    obtain ⟨chain, r⟩ := p
    rcases r with _ | reduced
    · exact fun h ↦ hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)
    · dsimp only
      split
      · exact PcsUse.always_bind (always_true _) fun _ _ h ↦
          hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)
      · exact fun h ↦ hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)

/-- The setups' log starts with the record of the first honest commitment, for any property `P` of that
commitment's outcomes. -/
theorem always_recorded_setup_fixed {P : Option Spec.LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment T.shape T.words) P) :
    Always (recorded T.setup) fun z ↦ ∀ st, z.1 = some st → ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.fixed, L1) :=
  (T.always_recorded_setup_split hP).mono fun _ h st hst ↦ (h st hst).2

/-- The log of the setups and the adversary starts with the record of the first honest commitment. -/
theorem always_recorded_setupAdv (a : FrameAdversary) {P : Option Spec.LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment T.shape T.words) P) :
    Always (recorded (T.setupAdv a)) fun z ↦
      ∀ st, z.1.1 = some st → ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.fixed, L1) := by
  unfold setupAdv
  refine PcsUse.always_recorded_bind (T.always_recorded_setup_fixed hP) fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ((always_true _).mono fun r _ st' h ↦ ?_)
    cases h
    obtain ⟨L1, L2, hl, hP1⟩ := hp st rfl
    exact ⟨L1, L2 ++ r.2, by simp only at hl ⊢; rw [hl, List.append_assoc], hP1⟩

/-- The record of the cut experiment is the log of the setups and the adversary (which starts with the record of the
first honest commitment), then the verifier's calls, in which its label and chain are runs. -/
theorem always_experimentV (a : FrameAdversary) {P : Option Spec.LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment T.shape T.words) P) :
    Always (recorded (T.experimentV a)) fun p ↦
      ∃ Lv, p.2 = p.1.1.2 ++ Lv ∧ (∀ st, p.1.1.1.1 = some st → ∃ L1 L2, p.1.1.2 = L1 ++ L2 ∧ P (some st.fixed, L1)) ∧
        VerRuns (LeanPcs.commitQueries Lv) p.1.2 := by
  unfold experimentV
  rw [PcsUse.recorded_bind, PcsUse.recorded_recorded, bind_map_left]
  refine PcsUse.always_bind (T.always_recorded_setupAdv a hP) fun z hz ↦ ?_
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · rw [PcsUse.recorded_pure, map_pure]
    exact ⟨[], by simp, hz, fun c r h ↦ by cases h⟩
  · dsimp only
    rw [PcsUse.recorded_map]
    unfold chainF
    split
    next input _ _ _ =>
      rw [PcsUse.recorded_map, Functor.map_map, Functor.map_map]
      exact PcsUse.always_map ((always_recorded_reduceF T.fold _ input).mono fun q hq ↦ ⟨q.2, rfl, hz, hq⟩)
    · rw [PcsUse.recorded_pure, map_pure]
      exact ⟨[], by simp, hz, fun c r h ↦ by cases h⟩

end Chain.Target

end
