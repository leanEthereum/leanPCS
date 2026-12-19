-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsExtract.lean` (`wordT`, `ExtractsT`, `EvK`,
-- `extracts_of_mem`, `extractFrom_spec`, `witnessWord_eq_committed`, `extractor_of_extracts`) to v5c's witness table
-- (`2^26` words, Merkle height `21`).
import Soundness5.F1
import Soundness.PcsExtract
import SoundPcs.Tables

/-!
# What v5c's extractors read of a transcript

As `Soundness/PcsExtract.lean`, at `W`'s size (`26` variables, rate `1/2`: height `21`, leaves of `512` bytes):

* `ExtractsT5`: the proof names a `W` root, and mumbai's list decoder on its Merkle word read off the transcript
  (`wordT5`) lists a stack spelling a secret of the statement; `EvK5`: the verifier accepts while it fails;
  `lookInv_EvK5`: the event reads the transcript through its answers;
* **`extracts_of_mem5`** (`SoundPcs5`'s side): if the table code `colCode 26` of a reading `readW` decodes, from the
  log's Merkle word under the `W` root, a message satisfying `Kc5`'s relation, `ExtractsT5` holds (`StackRel5`);
* **`extractor5_of_extracts5`** (the Statement's side): if `ExtractsT5` holds of the setup tree's log, entries of
  other lengths (the out-of-domain point's) and the adversary's Keccak-256 evaluations, `PcsQuotient5.extractor5`
  returns a secret of the statement.
-/

set_option linter.unusedSectionVars false

attribute [local irreducible] PcsQuotient5.secretOfStack5
set_option simprocs false

open OracleSpec OracleComp

namespace Soundness5

open QuotientRpm QuotientSecurity Compose ComposePcs LeanVM LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile PcsKS

/-- `W`'s admissibility at `26` variables. -/
theorem admW : Whir.Admissible 26 WhirBridge.logInvRate := WhirBridge.Pcs.admissible_v1 26 (by decide) (by decide)

/-! ## The event -/

/-- **`W`'s word a transcript commits to under a root** (`26` variables, height `21`). -/
def wordT5 (tr : Transcript) (r : Digest) : Word :=
  wordOfMerkle (WhirBridge.rootHeight 26 WhirBridge.logInvRate) (2 ^ WhirBridge.laneFold)
    (merkleWord (histOfTr tr) (tableOfTr tr) (WhirBridge.rootHeight 26 WhirBridge.logInvRate) leafBytes (toB r))

/-- **The extraction succeeds on a transcript** (v5c). -/
def ExtractsT5 (a : PcsQuotient.Statement × PcsQuotient5.Proof5) (tr : Transcript) : Prop :=
  ∃ r, PcsQuotient.rootOfHalves a.2.reduction.witness.root = some r ∧
    ∃ st ∈ LeanVM.Extraction.decodeStacks 26 WhirBridge.logInvRate (wordT5 tr r),
      PcsQuotient.Relation a.1 (PcsQuotient5.secretOfStack5 PcsBridge5.halfCircuit22 st)

/-- **The event**: the verifier accepts while the extraction fails on the transcript. -/
def EvK5 {σ₀ : Type} (_ : σ₀) (a : PcsQuotient.Statement × PcsQuotient5.Proof5) (v : Bool) (tr : Transcript) :
    Prop :=
  v = true ∧ ¬ ExtractsT5 a tr

theorem wordT5_congr {tr tr' : Transcript} (h : ∀ x, lookTr tr x = lookTr tr' x) (r : Digest) :
    wordT5 tr r = wordT5 tr' r := by
  obtain ⟨h1, h2⟩ := hist_table_congr h
  simp only [wordT5, h1, h2]

/-- **The event reads the transcript through its answers.** -/
theorem lookInv_EvK5 {σ₀ : Type} : PcsKS.LookInv (EvK5 (σ₀ := σ₀)) := by
  intro s a v tr tr' h hv
  refine ⟨hv.1, fun ⟨r, hr, st, hst, hrel⟩ => hv.2 ⟨r, hr, st, ?_, hrel⟩⟩
  rwa [wordT5_congr h r]

theorem wordT5_filter' (tr : Transcript) (r : Digest) :
    wordT5 (tr.filter (keepLen leafBytes)) r = wordT5 tr r := by
  simp only [wordT5, merkleWord_filter]

/-! ## `SoundPcs5`'s side -/

variable {P : V5zCore.Kc5.Params K} (readW : Column 26 → Kc5.Msg₁ P) (hrel : StackRel5 P readW)

include hrel in
/-- **If the table code of `W` decodes a witness from the log's word, the extraction succeeds** on the same
transcript. -/
theorem extracts_of_mem5 (a : PcsQuotient.Statement × PcsQuotient5.Proof5) (tA : Transcript) (rW : Digest)
    (hW : PcsQuotient.rootOfHalves a.2.reduction.witness.root = some rW) (g : Kc5.Msg₁ P)
    (hg : g ∈ (SoundPcs.colCode 26 admW readW).dec
      (merkleWord (histOfTr tA) (tableOfTr tA) (SoundPcs.colCode 26 admW readW).height
        (SoundPcs.colCode 26 admW readW).leafLen (toB rW)))
    (hs : P.Sat (Kc5Deployed.stmtOf a.1) (Kc5.cells P g.1)) :
    ExtractsT5 a tA := by
  dsimp only [SoundPcs.colCode] at hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  unfold decodeColumns at hq
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hq
  exact ⟨rW, hW, st, hst, hrel a.1 st hs⟩

/-! ## The Statement's side -/

/-- **`extractFrom5` returns a secret** when its word is `W` and the list decoder lists a stack spelling a secret. -/
theorem extractFrom5_spec (circuit : PcsQuotient5.HalfCircuit) (stmt : PcsQuotient.Statement)
    (pre : Digest → ℕ → Option (List UInt8)) (proof : PcsQuotient5.Proof5) (W : ℕ → List K)
    (hw : PcsQuotient5.witnessWord5 pre proof = some W) (st : Vector K (2 ^ 26))
    (hst : st ∈ LeanVM.Extraction.decodeStacks 26 PcsQuotient.logInvRate W)
    (hrel : PcsQuotient.Relation stmt (PcsQuotient5.secretOfStack5 circuit st)) :
    ∃ w, PcsQuotient5.extractFrom5 circuit stmt pre proof = some w ∧ PcsQuotient.Relation stmt w := by
  unfold PcsQuotient5.extractFrom5
  rw [hw, Option.bind_eq_bind, Option.bind_some]
  have hf : ∀ (a : Vector K (2 ^ 26)) b,
      (let w := PcsQuotient5.secretOfStack5 circuit a
        if PcsQuotient.Relation stmt w then some w else none) = some b →
        PcsQuotient.Relation stmt b := fun a b hab => by
    by_cases hr : PcsQuotient.Relation stmt (PcsQuotient5.secretOfStack5 circuit a)
    · simp only [ite_eq_left hr] at hab
      cases hab
      exact hr
    · simp only [ite_eq_right hr] at hab
      cases hab
  refine Soundness.orElse_spec _ _ _ (Soundness.findSome_sat _ _ _ hf)
    (Soundness.orElse_spec _ _ _ (Soundness.findSome_sat _ _ _ hf)
    (Soundness.findSome_spec _ _ _ hf ⟨st, hst, ?_⟩))
  show (if PcsQuotient.Relation stmt (PcsQuotient5.secretOfStack5 circuit st) then
    some (PcsQuotient5.secretOfStack5 circuit st) else none).isSome = true
  rw [ite_eq_left hrel]
  rfl

/-- **v5c's witness word is mumbai's `committedLeaves`** on the setup's evaluations and the transcript's, at a
proof naming the `W` root `d` (height `21`). -/
theorem witnessWord5_eq_committed (setupEvals : List (List UInt8 × Digest)) (T : Common.OracleQueryLog)
    (proof : PcsQuotient5.Proof5) (d : Digest)
    (hd : PcsQuotient.rootOfHalves proof.reduction.witness.root = some d) :
    PcsQuotient5.witnessWord5 (PcsQuotient.Replay.preimageIn (PcsQuotient.Replay.preimageIndex
        (setupEvals ++ PcsQuotient.Replay.transcriptEvaluations PcsQuotient.merkleLengths
          (permutationQueries T)))) proof =
      some (LeanVM.Extraction.leafAt (LeanVM.Extraction.committedLeaves
        (lookupEvaluation (setupEvals ++ keccakEvaluationsOfTranscript (permutationQueries T)))
        ((setupEvals ++ keccakEvaluationsOfTranscript (permutationQueries T)).map (·.1)) d 21
          (2 ^ WhirBridge.laneFold)) 21 (2 ^ WhirBridge.laneFold)) := by
  unfold PcsQuotient5.witnessWord5 PcsQuotient5.witnessRootOf5
  rw [hd, Option.map_some]
  congr 1
  show LeanVM.Extraction.leafAt (PcsQuotient.Replay.leavesUnder _ 64 21 d) 21 64 =
    LeanVM.Extraction.leafAt (LeanVM.Extraction.subtreeLeaves _ 64 21 d) 21 64
  rw [← Soundness.Replay.leavesUnder_preimage]
  congr 1
  refine Soundness.Replay.leavesUnder_congr _ _ 64 (fun d' ↦ ?_) (fun d' ↦ ?_) 21 d
  · exact Soundness.Replay.preimage_merkle setupEvals _ d' 64 (by decide)
  · exact Soundness.Replay.preimage_merkle setupEvals _ d' (8 * 64) (by decide)

/-- **If the extraction succeeds on the setup tree's log, entries of another length, and the Keccak-256 evaluations
of the adversary's transcript, `extractor5` returns a secret of the statement.** -/
theorem extractor5_of_extracts5 (t : LeanVM.Prover.Tree) (L : Transcript) (hL : ∀ e ∈ L, e.1.length = 46)
    (T : Common.OracleQueryLog) (a : PcsQuotient.Statement × PcsQuotient5.Proof5)
    (h : ExtractsT5 a (Soundness.treeTr t ++ L ++ evalTr (permutationQueries T))) :
    ∃ w, PcsQuotient5.extractor5 a.1 (PcsQuotient.Tree.evaluations t) T a.2 = some w ∧
      PcsQuotient.Relation a.1 w := by
  obtain ⟨r, hr, st, hst, hrel⟩ := h
  set paths := PcsQuotient.Tree.evaluations t ++ keccakEvaluationsOfTranscript (permutationQueries T)
    with hpaths
  have hdrop : wordT5 (Soundness.treeTr t ++ L ++ evalTr (permutationQueries T)) r =
      wordT5 (Soundness.treeTr t ++ evalTr (permutationQueries T)) r := by
    rw [← wordT5_filter' (Soundness.treeTr t ++ L ++ evalTr (permutationQueries T)),
      ← wordT5_filter' (Soundness.treeTr t ++ evalTr (permutationQueries T))]
    have hf : L.filter (keepLen leafBytes) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [keepLen, hL e he, leafBytes, WhirBridge.laneFold]
      decide
    simp only [List.filter_append, hf, List.append_nil]
  rw [hdrop, ← trOf_append_eval] at hst
  have hst' : st ∈ LeanVM.Extraction.decodeStacks 26 1
      (LeanVM.Extraction.leafAt (LeanVM.Extraction.committedLeaves
        (lookupEvaluation paths) (paths.map (·.1)) r 21 (2 ^ WhirBridge.laneFold)) 21
          (2 ^ WhirBridge.laneFold)) := by
    refine Soundness.mem_decodeStacks_congr admW (fun v hv => ?_) st hst
    have hv' : v < 2 ^ 21 := lt_of_lt_of_eq hv rfl
    exact Soundness.wordOfMerkle_merkleWord_eq paths r 21 (2 ^ WhirBridge.laneFold) hv'
  unfold PcsQuotient5.extractor5
  exact extractFrom5_spec _ a.1 _ a.2 _
    (witnessWord5_eq_committed (PcsQuotient.Tree.evaluations t) T a.2 r hr) st hst' hrel

end Soundness5
