module

public import Security.LeanPcs
public import LeanPcs.Verifier
public import LeanVM.Protocol.ExperimentRpm
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Protocol.Compile.Rom.Bridge
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Rom.Prover

/-!
# leanPCS's extraction experiment in VCVio

The statement's experiment (`Security.LeanPcs.extractionExperiment`) is over its own model (`Rpm.Comp`,
probabilities in `Rat`). Here is the same experiment in VCVio, over the oracles of
`Common.RandomPermutation` with bounds in `ℝ≥0∞`, each definition named with the suffix
`Vcv`, and the bridge `extraction_iff_vcv`:

* an adversary of the statement read in VCVio (`ExtractionAdversary.toVcv`: both its phases read
  by `Rpm.toOracleComp`), and every adversary of VCVio is one (`toVcv_ofVcv`);
* its budget is VCVio's (`callsAtMost_iff_vcv`): the two phases together make at most `Q` calls
  of `π` and `π⁻¹` (`ExtractionAdversaryVcv.CallsAtMost`);
* the experiment read in VCVio and run is VCVio's, its commit log read as the statement's
  (`extractionExperiment_eq`), for a verifier that reads in VCVio as itself
  (`VerifierReadsInVcv`, a fact of the verifier: it commutes with monad morphisms).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanVM.Protocol
  Common LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open Common (RandomPermutationOracles OracleQueryLog)

/-! ## The experiment -/

/-- **An adversary's commitment**, in VCVio: the number of variables `n`, a commitment, and its
opening phase, a computation of VCVio's model. -/
structure CommitmentAndOpeningVcv where
  n : Nat
  commitment : Commitment
  opening : OracleComp RandomPermutationOracles (PcsClaim n × Proof)

/-- **An adversary against extraction**, in VCVio: coins, `π` and `π⁻¹`, its output the commitment
and the opening phase. -/
abbrev ExtractionAdversaryVcv : Type := OracleComp RandomPermutationOracles CommitmentAndOpeningVcv

/-- **The adversary makes at most `Q` calls of `π` and `π⁻¹` on every path**, before and after it
commits together (`ExtractionAdversary.CallsAtMost`'s). -/
def ExtractionAdversaryVcv.CallsAtMost (adversary : ExtractionAdversaryVcv) (Q : Nat) : Prop :=
  Common.QueryCostAtMost (adversary >>= fun output ↦ (fun _ ↦ ()) <$> output.opening)
    Common.permutationCallCost Q

/-- An outcome of the experiment, its commit log VCVio's (`ExtractionOutcome`'s). -/
structure ExtractionOutcomeVcv where
  shape : Shape
  commitment : Commitment
  /-- The queries the adversary asked before it committed, and their answers. -/
  commitLog : OracleQueryLog
  claim : PcsClaim shape.n
  proof : Proof
  accepted : Bool

/-- **The extraction experiment**, in VCVio
(`extractionExperiment`'s): the adversary until it commits, its queries recorded
(`Common.loggedOracles`); its opening phase; the verifier over `π`; the whole game run against the
lazily sampled permutation. -/
noncomputable def extractionExperimentVcv (adversary : ExtractionAdversaryVcv) :
    ProbComp ExtractionOutcomeVcv :=
  Common.runWithRandomPermutation do
    let (output, commitLog) ← (simulateQ Common.loggedOracles adversary).run []
    let (claim, proof) ← output.opening
    let shape : Shape := ⟨output.n⟩
    let accepted ← Spec.LeanPcs.verifyWith Common.queryPermutation shape output.commitment claim proof
    return ⟨shape, output.commitment, commitLog, claim, proof, accepted⟩

/-- A straight-line extractor on VCVio's log. -/
abbrev CommitmentExtractorVcv : Type :=
  (shape : Shape) → Commitment → OracleQueryLog → Option (Vector K (2 ^ shape.n))

/-- The adversary breaks extraction (`BreaksExtraction`'s). -/
def BreaksExtractionVcv (extractor : CommitmentExtractorVcv) (outcome : ExtractionOutcomeVcv) :
    Prop :=
  outcome.accepted ∧ ¬ ∃ words, extractor outcome.shape outcome.commitment outcome.commitLog =
    some words ∧ outcome.claim.Holds words

/-- The extraction bound in `ℝ≥0∞` (`extractionBound`'s). -/
noncomputable def extractionBoundVcv (Q : Nat) : ℝ≥0∞ :=
  (Q + 2 ^ 15 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 + (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 319

/-- **Extraction in the random-permutation model**, in VCVio (`Extraction`'s). -/
def ExtractionVcv (extractor : CommitmentExtractorVcv) : Prop :=
  ∀ (adversary : ExtractionAdversaryVcv) (Q : Nat), adversary.CallsAtMost Q →
    Pr{let outcome ← extractionExperimentVcv adversary}[
        BreaksExtractionVcv extractor outcome] ≤ extractionBoundVcv Q

end LeanPcs
end

namespace Security.LeanPcs

@[expose] public section

open _root_.LeanPcs
open OracleComp OracleSpec
open scoped ENNReal
open Spec.LeanPcs Common LeanVM.Protocol
open LeanVM.Protocol.Compile
open Common (RandomPermutationOracles OracleQueryLog)

/-! ## The adversaries -/

/-- A commitment and opening of the statement, its opening read in VCVio. -/
def CommitmentAndOpening.toVcv (output : CommitmentAndOpening) : CommitmentAndOpeningVcv :=
  ⟨output.n, output.commitment, Rpm.toOracleComp output.opening⟩

/-- **An adversary of the statement, read in VCVio**: both phases. -/
def ExtractionAdversary.toVcv (adversary : ExtractionAdversary) : ExtractionAdversaryVcv :=
  CommitmentAndOpening.toVcv <$> Rpm.toOracleComp adversary

/-- An adversary of VCVio as the statement's, the inverse of `toVcv` (`toVcv_ofVcv`). -/
def ExtractionAdversary.ofVcv (adversary : ExtractionAdversaryVcv) : ExtractionAdversary :=
  Rpm.ofOracleComp ((fun output ↦ (⟨output.n, output.commitment,
    Rpm.ofOracleComp output.opening⟩ : CommitmentAndOpening)) <$> adversary)

end
end Security.LeanPcs

@[expose] public section
namespace LeanPcs

open OracleComp OracleSpec
open scoped ENNReal
open Spec.LeanPcs Security.LeanPcs Common LeanVM.Protocol
open LeanVM.Protocol.Compile
open Common (RandomPermutationOracles OracleQueryLog)

theorem toVcv_ofVcv (adversary : ExtractionAdversaryVcv) :
    (ExtractionAdversary.ofVcv adversary).toVcv = adversary := by
  simp only [ExtractionAdversary.toVcv, ExtractionAdversary.ofVcv, Rpm.toOracleComp_ofOracleComp,
    Functor.map_map, CommitmentAndOpening.toVcv]
  conv_rhs => rw [← id_map adversary]
  rfl

/-- **Every adversary of VCVio is one of the statement's, read in VCVio.** -/
theorem forall_toVcv {P : ExtractionAdversaryVcv → Prop} :
    (∀ adversary : ExtractionAdversary, P adversary.toVcv) ↔ ∀ adversary, P adversary :=
  ⟨fun h adversary ↦ toVcv_ofVcv adversary ▸ h _, fun h _ ↦ h _⟩

/-- A map keeps a computation's cost. -/
theorem queryCostAtMost_map {Q : Type} {A : Q → Type} {α β : Type} (cost : Q → Nat) (f : α → β) :
    ∀ (c : Rpm.Free Q A α) (budget : Nat),
      (f <$> c).QueryCostAtMost cost budget ↔ c.QueryCostAtMost cost budget
  | .pure _, _ => Iff.rfl
  | .query _ k, _ => and_congr Iff.rfl (forall_congr' fun r ↦ queryCostAtMost_map cost f (k r) _)

/-- A computation's cost before its continuation is the cost of the computation then the
continuation. -/
theorem queryCostWithin_iff {Q : Type} {A : Q → Type} {α : Type} {β : α → Type} (cost : Q → Nat)
    (f : (a : α) → Rpm.Free Q A (β a)) :
    ∀ (c : Rpm.Free Q A α) (budget : Nat),
      c.QueryCostWithin cost budget (fun a rest ↦ (f a).QueryCostAtMost cost rest) ↔
        (c >>= fun a ↦ (fun _ ↦ ()) <$> f a).QueryCostAtMost cost budget
  | .pure a, budget => (queryCostAtMost_map cost _ (f a) budget).symm
  | .query _ k, _ => and_congr Iff.rfl (forall_congr' fun r ↦ queryCostWithin_iff cost f (k r) _)

/-- **The statement's budget is VCVio's.** -/
theorem callsAtMost_iff_vcv (adversary : ExtractionAdversary) (Q : Nat) :
    adversary.CallsAtMost Q ↔ adversary.toVcv.CallsAtMost Q := by
  rw [ExtractionAdversary.CallsAtMost, queryCostWithin_iff,
    Rpm.queryCostAtMost_permutationCallCost_iff, ExtractionAdversaryVcv.CallsAtMost,
    ExtractionAdversary.toVcv, Rpm.toOracleComp_bind, bind_map_left]
  simp only [Rpm.toOracleComp_map, CommitmentAndOpening.toVcv]

/-! ## The experiments -/

/-- **The statement's verifier over its `π`, read in VCVio, is the verifier over VCVio's**: a fact
of the verifier, which commutes with monad morphisms. -/
def VerifierReadsInVcv : Prop :=
  ∀ (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof),
    Rpm.toOracleComp (Spec.LeanPcs.verifyWith Rpm.queryPermutation shape commitment claim proof) =
      Spec.LeanPcs.verifyWith Common.queryPermutation shape commitment claim proof

/-- **The statement's experiment runs the verifier of `Verifier.lean`.** -/
theorem extractionExperiment_eq_verifyWith (adversary : ExtractionAdversary) :
    extractionExperiment adversary = do
      let (output, commitLog) ← (adversary.interp Rpm.recordQuery).run []
      let (claim, proof) ← output.opening
      let shape : Shape := ⟨output.n⟩
      let accepted ← Spec.LeanPcs.verifyWith Rpm.queryPermutation shape output.commitment claim proof
      return ⟨shape, output.commitment, commitLog, claim, proof, accepted⟩ := by
  unfold extractionExperiment
  refine bind_congr fun ⟨output, commitLog⟩ ↦ bind_congr fun ⟨claim, proof⟩ ↦ ?_
  exact verifyReadWith_bind_verifyWith Rpm.queryPermutation output.commitment claim proof
    fun accepted ↦ pure (ExtractionOutcome.mk ⟨output.n⟩ output.commitment commitLog claim proof accepted)

/-- The statement's outcome of VCVio's: its commit log read as the statement's. -/
def ExtractionOutcomeVcv.toOutcome (z : ExtractionOutcomeVcv) : ExtractionOutcome :=
  ⟨z.shape, z.commitment, LeanVM.transcriptOfVcv z.commitLog, z.claim, z.proof, z.accepted⟩

/-- **The statement's experiment, read in VCVio and run, is VCVio's**, its outcome read as the
statement's. -/
theorem extractionExperiment_eq (hV : VerifierReadsInVcv)
    (adversary : ExtractionAdversary) :
    Common.runWithRandomPermutation
        (Rpm.toOracleComp (extractionExperiment adversary)) =
      ExtractionOutcomeVcv.toOutcome <$> extractionExperimentVcv adversary.toVcv := by
  rw [extractionExperimentVcv, ← Common.runWithRandomPermutation_map]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [extractionExperiment_eq_verifyWith, Rpm.toOracleComp_bind,
    LeanVM.toOracleComp_run_interp_recordQuery adversary [] [] rfl, bind_map_left, map_bind,
    ExtractionAdversary.toVcv, simulateQ_map, StateT.run_map, bind_map_left]
  refine bind_congr fun p ↦ ?_
  obtain ⟨output, log⟩ := p
  simp only [Rpm.toOracleComp_bind, hV _ _ _ _, Rpm.toOracleComp_pure, map_bind,
    map_pure, ExtractionOutcomeVcv.toOutcome, CommitmentAndOpening.toVcv]

theorem extractionBound_eq (Q : Nat) :
    extractionBoundVcv Q = ENNReal.ofReal (extractionBound Q : ℝ) :=
  (Rpm.ofReal_bound Q 15 15 160 319).symm

theorem extractionBound_nonneg (Q : Nat) : 0 ≤ extractionBound Q := by
  unfold extractionBound
  positivity

/-- **The statement's extraction is VCVio's**, for an extractor read on VCVio's log as the
statement's and a verifier that reads in VCVio as itself. -/
theorem extraction_iff_vcv (hV : VerifierReadsInVcv) (extractor : CommitmentExtractor) :
    Extraction extractor ↔
      ExtractionVcv fun shape commitment log ↦
        extractor shape commitment (LeanVM.transcriptOfVcv log) := by
  unfold Extraction ExtractionVcv
  rw [← forall_toVcv]
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ ?_
  rw [callsAtMost_iff_vcv, Rpm.Pr_run_le_iff _ _ (extractionBound_nonneg Q),
    extractionExperiment_eq hV, prEvent_map, ← extractionBound_eq]
  rfl

end LeanPcs

end
