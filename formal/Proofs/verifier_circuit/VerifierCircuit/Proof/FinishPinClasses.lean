module

public import VerifierCircuit.Proof.FinishCoverage

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- Only representatives absent from the compact circuit need an independent pin check. -/
def ErasedPinsConsistent (b : Builder) : Prop := ∃ read : Word → UInt64, ∀ kv ∈ (prepare b).pins,
  (uses (prepare b).body b.values.size)[kv.1]! = 0 → read kv.1 = kv.2

theorem finish_extends_of_erased {b : Builder} (ready : FinishReady b) (erased : ErasedPinsConsistent b)
    {cells pub : Array UInt64} (sat : b.finishWithWires.circuit.Satisfied cells pub) :
    ∃ w, Holds w b ∧ b.circuit.ports.map w = pub ∧
      ∀ (e : Encoding), e.wires = b.finishWithWires.wires →
        ∀ i < b.parent.size, Addressable b i → e.read cells i = some (w i) := by
  obtain ⟨read,live⟩ := finish_used_pins sat
  obtain ⟨missing,dead⟩ := erased
  let u := uses (prepare b).body b.values.size
  apply finish_extends ready (fun i => if 0 < u[i]! then read i else missing i) _ sat
  intro kv h
  split
  · exact live kv h ‹_›
  · exact dead kv h (Nat.eq_zero_of_not_pos ‹_›)

end VerifierCircuit.Proof
