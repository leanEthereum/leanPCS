module

public import LeanVM.Protocol.KnowledgeSoundness
public import LeanVM.Protocol.EndToEnd.Complete.Rpm
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Protocol.EndToEnd.Complete.Small
public import LeanVM.Arithmetization.Completeness.Skeletons

/-! # The two stock theorems at the verifier revision

The extractor takes its forward and inverse answers from the statement's log in order.
The honest prover is `LeanVM.Prover.prove`.
-/

@[expose] public section

namespace Stock.Reference
open LeanVM

def permQuery : Rpm.PermutationQuery → Common.PermutationQuery LeanVM.Semantics.KeccakState
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- The upstream agreement-set extractor on the upstream statement's log. -/
def extract : StraightLineExtractor := fun p i log proof ↦
  Extraction.AS.extractML p i ((permutationQueries log).map fun e ↦ (permQuery e.1, e.2)) proof

/-- The stock extractor satisfies the rational random-permutation bound. -/
theorem knowledge : KnowledgeSoundness extract := by
  apply (knowledgeSoundness_iff_vcv extract).2
  have h : (fun p i log proof ↦ extract p i (transcriptOfVcv log) proof) = transcriptExtractor := by
    funext p i log proof
    unfold extract transcriptExtractor
    rw [permutationQueries_transcriptOfVcv, List.map_map]
    apply congrArg (fun qs ↦ Extraction.AS.extractML p i qs proof)
    conv_rhs => rw [← List.map_id (permutationQueriesVcv log)]
    apply List.map_congr_left
    rintro ⟨q, y⟩ _
    cases q <;> rfl
  rw [h]
  exact knowledgeSoundness_holds_vcv

/-- The stock prover satisfies the rational adaptive completeness bound. -/
theorem complete : Completeness := completeness_of_vcv completeness_holds_vcv

open LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front

/-- A layout built from the execution counts enforces the upstream committed-size cap. -/
theorem size_of_layout (p : LeanIsaProgram) (e : Execution p) (l : Layout)
    (hpos : 0 < e.logMemorySize)
    (hl : buildLayout (bytecodeWords p) e.logMemorySize
      (List.ofFn fun j ↦ e.opcodeCount (tableOpcode j)) = some l)
    (hcap : l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) : e.committedSize ≤ LeanVM.Prover.maxCommitted := by
  let s : Sizes := ⟨e.logMemorySize, hpos, fun j ↦ e.opcodeCount (tableOpcode j)⟩
  change buildLayout (bytecodeWords p) s.logMem (tableRows s) = some l at hl
  rw [buildLayout_eq] at hl
  split at hl
  · cases Option.some.inj hl
    rw [stackLog_verifierLayout] at hcap
    rw [← EndToEnd.Complete.total_eq_committedSize (s := s) rfl (fun _ ↦ rfl)]
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    exact (Nat.le_max_left _ _).trans hcap
  · contradiction

end Stock.Reference
end
