module

public import VerifierCircuit.Proof.WalkGrouped
public import VerifierCircuit.Proof.ComposeReadSizes
public import VerifierCircuit.Proof.WalkDigest

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)
open LeanVM.Parameters.Whir (Level)

theorem splitRecordedWalk {α β : Type} (f : Walk α) (g : α → Walk β) {s b : Builder} {t u : Transcript} {z : β}
    (run : (((f >>= g).run t).run s) = some ((z,u),b)) :
    ∃ a x e, (f.run t).run s = some ((a,x),e) ∧ ((g a).run x).run e = some ((z,u),b) := by
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a,x⟩,e⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a,x,e,left,right⟩

end VerifierCircuit.Proof
