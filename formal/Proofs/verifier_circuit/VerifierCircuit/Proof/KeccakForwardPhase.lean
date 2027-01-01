module

public import VerifierCircuit.Proof.KeccakForwardLocal

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (tables Layout opKeccak keccakOutputWords keccakInputWords keccakInw keccakOut)

theorem keccakClaims_forward {s : Builder} (t : Transcript) (out ins : List Val) (os is' : List E)
    (ho : ListBound out s) (hi : ListBound ins s) (no : out.length=keccakOutputWords) (ni : ins.length=keccakInputWords)
    (vo : NamedList s out os) (vi : NamedList s ins is') :
    Forward s t (keccakClaims out ins) (Spec.Verifier.keccakClaims os is') WordClaimsBound
    (fun w a z => claimValues w a=z) := by
  apply Forward.ofCursor _ (fun sync _ => keccakClaims_stage sync.allocated sync.ready out ins ho hi no ni)
  · intro w base hw tr
    have law := keccakClaims_stock w base out ins tr
    simp only [vo w hw,vi w hw] at law
    exact law.imp (fun (a,_) h => ⟨claimValues w a,h,rfl⟩)
  · apply KeepsCursor.bind (samples_keepsCursor _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    intro _; apply KeepsCursor.bind (KeepsCursor.lift _)
    exact fun _ => KeepsCursor.pure _

end VerifierCircuit.Proof
