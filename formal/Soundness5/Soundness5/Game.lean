-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsGame.lean` (`setupLog`, `soundnessExperiment_eq`,
-- `prEvent_soundness_le`) to v5z.
import Soundness5.Extract
import Soundness5.Security
import Soundness5.VH
import Soundness.PcsGame

/-!
# v5z's experiment is the transfer game's

`PcsQuotient5.soundnessExperiment5` runs the setup (`setupWith5`), the adversary on the setup's commitment and the
verifier, all over `π`. Its setup and verifier are the two-call computations `setupWithH5 callKeccak256` and
`verifyWithH5 callKeccak256 callKeccakF1600` answered over `π` (`VH.lean`), so it is a function of `PcsRpm.lean`'s
game `rpmGameG` (**`soundnessExperiment5_eq`**), and it breaks only where the game's event `EvK5` holds of the
setup's log and the adversary's evaluations (**`prEvent_soundness5_le`**): on the game's support the setup's log is
its tree's evaluations then the out-of-domain point's `46`-byte entries (`setupLog5`), and `extractor5` finds a
secret where the extraction succeeds on that log (`extractor5_of_extracts5`).
-/

set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open scoped ENNReal

namespace Soundness5

open QuotientRpm QuotientSecurity Compose ComposePcs LeanVM LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile PcsKS

/-! ## The setup -/

/-- v5z's setup with Keccak-256 a call. -/
noncomputable abbrev setupS5 : OracleComp KeccakCalls (LeanVM.Prover.Tree × PcsQuotient.Commitment) :=
  PcsKS5.VH.setupWithH5 callKeccak256

/-- **The setup's log** is its tree's evaluations, then the out-of-domain point's `46`-byte inputs. -/
theorem setupLog5 {s : (LeanVM.Prover.Tree × PcsQuotient.Commitment) × Transcript}
    (hs : s ∈ support (loggedKC setupS5)) :
    ∃ L : Transcript, s.2 = Soundness.treeTr s.1.1 ++ L ∧ ∀ e ∈ L, e.1.length = 46 := by
  unfold setupS5 PcsKS5.VH.setupWithH5 VH.commitmentWithH at hs
  unfold loggedKC at hs
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hs
  obtain ⟨tl, htl, hs⟩ := hs
  have hb : (simulateQ logImplKC (VH.commitWithH callKeccak256 24
      PcsBridge5.halfCircuit22.wiringTable5)).run [] =
      (fun t => (t, Soundness.treeTr t)) <$> VH.commitWithH callKeccak256 24
        PcsBridge5.halfCircuit22.wiringTable5 :=
    Soundness.loggedKC_buildTree _ _
  rw [hb, support_map] at htl
  obtain ⟨t, -, rfl⟩ := htl
  have hm : (VH.oodPointWithH callKeccak256 24 t.root >>=
      fun z => (pure (t, (⟨t.root, PcsQuotient.tableEval PcsBridge5.halfCircuit22.wiringTable5 z⟩ :
        PcsQuotient.Commitment)) : OracleComp KeccakCalls _)) =
      (fun z => (t, (⟨t.root, PcsQuotient.tableEval PcsBridge5.halfCircuit22.wiringTable5 z⟩ :
        PcsQuotient.Commitment))) <$> VH.oodPointWithH callKeccak256 24 t.root := by
    rw [map_eq_bind_pure_comp]
    rfl
  simp only at hs
  rw [hm, simulateQ_map, StateT.run_map, support_map] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨L, hL, hP⟩ := log_support (fun x => x.length = 46) _ (hashOK_ood _ _) _ p hp
  exact ⟨L, hL, hP⟩

/-! ## The experiment -/

/-- The adversary on the setup's output: given its commitment. -/
def advS5 (A : PcsQuotient5.Adversary5) :
    LeanVM.Prover.Tree × PcsQuotient.Commitment →
      OracleComp Common.RandomPermutationOracles (PcsQuotient.Statement × PcsQuotient5.Proof5) :=
  fun s => A s.2

/-- v5z's verifier with the two calls, on the setup's commitment. -/
def verV5 (s : LeanVM.Prover.Tree × PcsQuotient.Commitment) (a : PcsQuotient.Statement × PcsQuotient5.Proof5) :
    OracleComp KeccakCalls Bool :=
  PcsKS5.VH.verifyWithH5 callKeccak256 callKeccakF1600 22 s.2 a.1 a.2

/-- v5z's outcome of an outcome of the game. -/
def outS5 (z : (((LeanVM.Prover.Tree × PcsQuotient.Commitment) × (PcsQuotient.Statement × PcsQuotient5.Proof5)) ×
    Bool) × Transcript × Common.OracleQueryLog) : PcsQuotient5.Outcome5 :=
  ((z.1.1.2, z.1.2), PcsQuotient.Tree.evaluations z.1.1.1.1, z.2.2)

theorem setupWith5_qp : PcsQuotient5.setupWith5 Common.queryPermutation =
    Prod.fst <$> simulateQ keccakCallsOverQueryPermutation (loggedKC setupS5) := by
  rw [PcsKS5.VH.setupWith5_eqH, ← implH_kcqp,
    ← PcsKS5.VH.simulateQ_setupWithH5, ← simulateQ_map, loggedKC, fst_loggedKC_run]

theorem verifier5_qp (s : LeanVM.Prover.Tree × PcsQuotient.Commitment) (stmt : PcsQuotient.Statement)
    (proof : PcsQuotient5.Proof5) :
    PcsQuotient5.verifier5 Common.queryPermutation s.2 stmt proof =
      simulateQ keccakCallsOverQueryPermutation (verV5 s (stmt, proof)) := by
  rw [verV5, PcsKS5.VH.simulateQ_verifyWithH5, implH_kcqp, implF_kcqp, PcsQuotient5.verifier5,
    PcsKS5.VH.verifyWith5_eqH]

/-- **v5z's experiment is a function of the game.** -/
theorem soundnessExperiment5_eq (A : PcsQuotient5.Adversary5) :
    PcsQuotient5.soundnessExperiment5 A =
      outS5 <$> Common.runWithRandomPermutation (rpmGameG setupS5 (advS5 A) verV5) := by
  have h : (do
      let (tree, index) ← PcsQuotient5.setupWith5 Common.queryPermutation
      let (z, transcript) ← (simulateQ Common.loggedOracles (A index)).run []
      let accepted ← PcsQuotient5.verifier5 Common.queryPermutation index z.1 z.2
      return (((z, accepted), PcsQuotient.Tree.evaluations tree, transcript) : PcsQuotient5.Outcome5)) =
      outS5 <$> rpmGameG setupS5 (advS5 A) verV5 := by
    rw [setupWith5_qp, bind_map_left, rpmGameG, map_bind]
    refine bind_congr fun s => ?_
    obtain ⟨⟨t, i⟩, l⟩ := s
    simp only [map_bind, map_pure, advS5]
    refine bind_congr fun p => ?_
    obtain ⟨⟨stmt, proof⟩, T⟩ := p
    rw [verifier5_qp (t, i) stmt proof]
    rfl
  rw [PcsQuotient5.soundnessExperiment5, h, Common.runWithRandomPermutation,
    Common.runWithRandomPermutation, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    Functor.map_map, Functor.map_map]

/-- **v5z's experiment breaks only where the game's event holds.** -/
theorem prEvent_soundness5_le (A : PcsQuotient5.Adversary5) :
    Pr{let z ← PcsQuotient5.soundnessExperiment5 A}[PcsQuotient5.BreaksKnowledgeSoundness5 z] ≤
      Pr{let z ← Common.runWithRandomPermutation (rpmGameG setupS5 (advS5 A) verV5)}[BreaksG EvK5 z] := by
  rw [soundnessExperiment5_eq, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hb => ?_
  have hz' := support_simulateQ_run'_subset _ _ _ hz
  simp only [rpmGameG, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
  obtain ⟨s, hs, p, -, v, -, rfl⟩ := hz'
  obtain ⟨L, hL, hP⟩ := setupLog5 (support_simulateQ_subset' _ _ hs)
  refine ⟨hb.1, fun hx => hb.2 ?_⟩
  rw [hL] at hx
  exact extractor5_of_extracts5 s.1.1 L hP p.2 p.1 hx

end Soundness5
