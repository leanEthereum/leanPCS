module

import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WalkStack
public import VerifierCircuit.Proof.BusRaw

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def WalkRaw {α : Type} (w : Word → UInt64) (f : Walk α) := ∀ t, RawAction w (f.run t)

theorem WalkRaw.bind {α β : Type} {w : Word → UInt64} {f : Walk α} {g : α → Walk β} (hf : WalkRaw w f)
    (hg : ∀ a, WalkRaw w (g a)) : WalkRaw w (f >>= g) := by
  intro t
  rw [StateT.run_bind]
  exact (hf t).bind (fun (a,u) => hg a u)

theorem WalkReads.raw {α β : Type} {w : Word → UInt64} {f : Walk α} {p : VerifierProgram β} {v : α → β}
    (hf : WalkReads w f p v) : WalkRaw w f := fun t => (hf t).raw

theorem WalkRaw.ret {α : Type} (w : Word → UInt64) (a : α) : WalkRaw w (pure a) :=
  fun _ => Reads.pure _ _ trivial

end VerifierCircuit.Proof
