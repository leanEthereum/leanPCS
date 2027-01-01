module

public import VerifierCircuit.Proof.WhirRunsMerkle

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem challenge_zero (p : Spec.VerifierCircuit.Sponge) : BuildReturns p.challenge (fun v => v.offset = 0) :=
  (add_offset _ _).imp fun _ h => by rw [h]; exact neg_add_cancel 0

theorem RecordingStage.withRun {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α → Builder → Prop}
    {Q : α → Prop} (h : RecordingStage s t f P) (q : ∀ a u b, (f.run t).run s = some ((a, u), b) → Q a) :
    RecordingStage s t f (fun a b => P a b ∧ Q a) :=
  let ⟨a, u, b, re, hb, sb, hu, hp⟩ := h
  ⟨a, u, b, re, hb, sb, hu, hp, q a u b re⟩

end VerifierCircuit.Proof
