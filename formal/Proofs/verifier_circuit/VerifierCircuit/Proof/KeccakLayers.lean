module

public import VerifierCircuit.Proof.KeccakLayerCheck

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr Spec.Verifier.Compile

theorem CheckedAt.imp {α β : Type} {w : Word → UInt64} {s t} {f : Walk α} {p : VerifierProgram β}
    {v : α → β} {B C : α → Builder → Prop} {pre pre' : Prop} {post post' : α → Prop}
    (hf : CheckedAt w s t f p v B pre post) (hB : ∀ a b, B a b → C a b)
    (hp : pre' → pre) (hq : ∀ a, pre' → post a → post' a) : CheckedAt w s t f p v C pre' post' := by
  constructor
  intro a u b run
  obtain ⟨hb,sb,hu,ha,law⟩ := hf.check run
  refine ⟨hb,sb,hu,hB a b ha,?_⟩
  intro sat
  obtain ⟨back,next⟩ := law sat
  refine ⟨back,?_⟩
  intro ok
  obtain ⟨p',spec⟩ := next (hp ok)
  exact ⟨hq a ok p',spec⟩

end VerifierCircuit.Proof
