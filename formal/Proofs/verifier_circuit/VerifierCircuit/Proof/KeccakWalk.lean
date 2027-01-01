module

public import VerifierCircuit.Proof.KeccakFirst

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (keccakSegments keccakSegmentBits keccakDepth)

theorem samples_sized {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (n : Nat) :
    CheckedWalk s t (Transcript.samples n) (fun _ => VerifierProgram.sampleChallenges n)
      (fun w => List.map (eval w)) (fun xs b => ListBound xs b ∧ xs.length=n) := by
  apply CheckedWalk.ofStage _ (fun w h => samples_stock w h n)
  exact (Stage.mapList_length (List.range n) hs ht (fun _ _ _ _ hb _ hu => sample_stage hb hu.1)).imp
    (fun _ _ _ _ h => ⟨h.1,h.2.1,by simpa using h.2.2⟩)

end VerifierCircuit.Proof
