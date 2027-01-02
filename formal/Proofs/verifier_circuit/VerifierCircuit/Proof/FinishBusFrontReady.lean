module

public import VerifierCircuit.Proof.FinishMultilinearInputs
public import VerifierCircuit.Proof.BusRecordFront
import VerifierCircuit.Proof.FinishAnnouncedInputs

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem assertNonzero_ready {s : Builder} (a : Val) (ha : ValBound a s) :
    ReadyStep s a.assertNonzero (fun _ _ => True) := by
  unfold Val.assertNonzero
  apply (valueStep a _).bind; intro v _ _ z₁ _
  apply (freeValStep _ _).bind; intro inv _ _ z₂ hi
  apply (readyMul _ _ (valBound_grow ha (z₁.trans z₂)) hi).bind; intro p _ _ _ hp
  exact readyAssertEq _ _ hp (constant_bound _ _)

theorem indexMle_ready {s : Builder} {pt : List Val} (hp : ListBound pt s) :
    ReadyStep s (indexMle pt) ValBound := by
  unfold indexMle
  apply (StateStep.forList _ _ _ (fun (v : Val × E) b => ValBound v.1 b) (constant_bound _ _) ?_).bind
  · intro p _ _ _ h; exact .pure h
  rintro r hr ⟨acc,g⟩ b sz h
  apply (readyMul _ _ (valBound_grow (hp _ hr) sz) (constant_bound _ _)).bind; intro v _ _ z₁ hv
  apply (readyAdd _ _ (constant_bound _ _) hv).bind; intro y _ _ z₂ hy
  apply (readyMul _ _ (valBound_grow h (z₁.trans z₂)) hy).bind; intro result _ _ _ ok
  exact .pure ok

end VerifierCircuit.Proof
