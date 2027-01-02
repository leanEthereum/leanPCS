module

public import VerifierCircuit.Proof.WalkSwitch
public import VerifierCircuit.Proof.WalkAt

/-! # Present extract lemmas at one assignment over the active front words

A present `CheckedAt` lemma of a walk with no switched step holds over the active front words. The lemma sits apart
from `WalkSwitch` because `WalkAt` comes late in the build.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A present checked walk with no switched step reads the same over the active front words. -/
theorem CheckedAt.toU {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAt w s t f p v B pre post) (keeps : KeepsUnits f) : CheckedAtU w s t f p v B pre post := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok =>
    (go ok).imp_right fun front => front.toU (keeps.run run).1⟩

end VerifierCircuit.Proof
