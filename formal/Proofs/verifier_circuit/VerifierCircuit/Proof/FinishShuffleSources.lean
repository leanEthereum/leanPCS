module

public import VerifierCircuit.Proof.FinishRecording

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

@[instance_reducible] def shufflePreserving : BuilderInvariant where
  rel s t := t.circuit.shuffles = s.circuit.shuffles
  refl _ := rfl
  trans st tu := tu.trans st
  free := by rintro _ _ _ _ ⟨⟩; rfl
  constant := by
    intro s t v i run
    cases h : s.constants[v]? <;> simp [Word.constant,h,Word.free] at run <;> obtain ⟨_,rfl⟩ := run <;> rfl
  join := by rintro _ _ _ _ ⟨⟩; rfl
  gate _ eq _ _ := eq

attribute [local instance] shufflePreserving

end VerifierCircuit.Proof
