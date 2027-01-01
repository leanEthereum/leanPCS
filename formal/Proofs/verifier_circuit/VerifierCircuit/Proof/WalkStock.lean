module

public import VerifierCircuit.Proof.WalkGrouped
public import VerifierCircuit.Proof.ComposeReadSizes
public import VerifierCircuit.Proof.WalkDigest

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables)
open LeanPCS.Spec.Verifier.Whir (Level)

theorem splitRecordedWalk {α β : Type} (f : Walk α) (g : α → Walk β) {s b : Builder} {t u : Transcript} {z : β}
    (run : (((f >>= g).run t).run s) = some ((z,u),b)) :
    ∃ a x e, (f.run t).run s = some ((a,x),e) ∧ ((g a).run x).run e = some ((z,u),b) := by
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a,x⟩,e⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨a,x,e,left,right⟩

end VerifierCircuit.Proof
