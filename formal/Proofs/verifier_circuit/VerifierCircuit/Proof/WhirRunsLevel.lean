module

public import VerifierCircuit.Proof.WhirRunsMerkle

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile

theorem challenge_zero (p : Spec.VerifierCircuit.Sponge) : BuildReturns p.challenge (fun v => v.offset = 0) :=
  (add_offset _ _).imp fun _ h => by rw [h]; exact neg_add_cancel 0

theorem RecordingStage.withRun {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α → Builder → Prop}
    {Q : α → Prop} (h : RecordingStage s t f P) (q : ∀ a u b, (f.run t).run s = some ((a, u), b) → Q a) :
    RecordingStage s t f (fun a b => P a b ∧ Q a) :=
  let ⟨a, u, b, re, hb, sb, hu, hp⟩ := h
  ⟨a, u, b, re, hb, sb, hu, hp, q a u b re⟩

end VerifierCircuit.Proof
