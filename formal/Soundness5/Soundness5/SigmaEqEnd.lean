-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5c's knowledge soundness at the Statement's index (`HalfCircuit.of (membership5 22)`).
import Soundness5.End
import Soundness5.SigmaEq
import Soundness5.SigmaAgree

/-!
# v5c's knowledge soundness at the Statement's index

The soundness theorem's index is `PcsBridge5.halfCircuit22` (`membership5 22` with `Kc5Circuit.paddedSigma`, on which
the pole condition is proved); the Statement's prover, completeness and zero knowledge use `HalfCircuit.of
(membership5 22)` (Statement5's `paddedSigma`). The two padded wirings are equal (`PcsQuotient5.paddedSigma_agree`,
proved in the kernel), so the two indices are one circuit (`halfCircuit22_eq`), and the experiment of
`V5z.knowledgeSoundness` commits and extracts at the Statement's index (`knowledgeSoundness_statementIndex`).
-/

namespace PcsQuotient5

/-- **`PaddedSigmaAgree` holds**: the evaluated check, proved in the kernel (`paddedSigma_agree`). -/
theorem paddedSigmaAgree : PaddedSigmaAgree := paddedSigma_agree

end PcsQuotient5

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Extraction PcsQuotient PcsQuotient5

/-- **The soundness theorem's index is the Statement's**: `halfCircuit22 = HalfCircuit.of (membership5 22)`. -/
theorem halfCircuit22_eq : PcsBridge5.halfCircuit22 = HalfCircuit.of (membership5 22) := by
  unfold PcsBridge5.halfCircuit22 HalfCircuit.of
  rw [paddedSigma_agree]

/-- The setup commits the Statement's index. -/
theorem setupWith5_eq {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) :
    setupWith5 F = commitmentWith F 24 (HalfCircuit.of (membership5 22)).wiringTable5 := by
  unfold setupWith5
  rw [halfCircuit22_eq]

/-- The extractor extracts at the Statement's index. -/
theorem extractor5_eq (stmt : Statement) (setupEvals : List (Bytes × Digest)) (T : Common.OracleQueryLog)
    (proof : Proof5) :
    extractor5 stmt setupEvals T proof =
      extractFrom5 (HalfCircuit.of (membership5 22)) stmt
        (Replay.preimageIn (Replay.preimageIndex
          (setupEvals ++ Replay.transcriptEvaluations merkleLengths (LeanVM.permutationQueries T)))) proof := by
  unfold extractor5
  rw [halfCircuit22_eq]

/-- **v5c's knowledge soundness at the Statement's index**: `V5z.knowledgeSoundness`, its experiment's setup
committing and its extractor extracting at `HalfCircuit.of (membership5 22)`, the index of the Statement's prover,
completeness and zero knowledge. -/
theorem knowledgeSoundness_statementIndex :
    KnowledgeSoundness5 Soundness5.ksBound5 ∧
      (∀ {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState),
        setupWith5 F = commitmentWith F 24 (HalfCircuit.of (membership5 22)).wiringTable5) ∧
      (∀ stmt setupEvals T proof, extractor5 stmt setupEvals T proof =
        extractFrom5 (HalfCircuit.of (membership5 22)) stmt
          (Replay.preimageIn (Replay.preimageIndex
            (setupEvals ++ Replay.transcriptEvaluations merkleLengths (LeanVM.permutationQueries T)))) proof) :=
  ⟨knowledgeSoundness, fun F => setupWith5_eq F, extractor5_eq⟩

end V5z

/-- info: 'PcsQuotient5.paddedSigmaAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.paddedSigmaAgree

/-- info: 'V5z.halfCircuit22_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.halfCircuit22_eq

/-- info: 'V5z.knowledgeSoundness_statementIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.knowledgeSoundness_statementIndex
