module

public import VerifierCircuit.Proof.FinishWhirUHeightsSelect
public import VerifierCircuit.Proof.FinishPoolPorts
public import VerifierCircuit.Proof.FinishDescriptorClasses
import VerifierCircuit.Proof.FinishWhirUClassesReach
import VerifierCircuit.Proof.FinishPermutation
import VerifierCircuit.Proof.FinishBooleanWires
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Merkle
open Pins.Front (build_bind)
attribute [local instance] growthInvariant

/-- A gate made between `s` and `t` reads `i` as an operand, and its first output limb reaches a word of `P` through
the gates of `t`. -/
def ReadBetween (s t : Builder) (P : Word → Prop) (i : Word) : Prop :=
  ∃ g ∈ t.circuit.gates, (i ∈ g.a.toList ∨ i ∈ g.b.toList ∨ i ∈ g.c.toList) ∧ s.values.size ≤ g.d[0] ∧
    g.d[0] < t.values.size ∧ Reaches t P g.d[0]

theorem ReadBetween.move {s t u : Builder} {P Q : Word → Prop} {i : Word} (h : ReadBetween s t P i)
    (g : RecordingGrowth t u) (f : ∀ j, P j → Reaches u Q j) : ReadBetween s u Q i :=
  let ⟨G, hG, read, low, high, r⟩ := h
  ⟨G, g.gates _ hG, read, low, high.trans_le g.size, r.move g.gates f⟩

theorem ReadBetween.before {s s' t : Builder} {P : Word → Prop} {i : Word} (h : ReadBetween s t P i)
    (le : s'.values.size ≤ s.values.size) : ReadBetween s' t P i :=
  let ⟨G, hG, read, low, high, r⟩ := h
  ⟨G, hG, read, le.trans low, high, r⟩

/-- A word that a gate reads reaches what the output of the gate reaches. -/
theorem ReadBetween.reaches {s t : Builder} {P : Word → Prop} {i : Word} (h : ReadBetween s t P i) :
    Reaches t P i :=
  let ⟨_, hG, read, _, _, r⟩ := h
  .gate hG r (by simp only [gateSlots, List.mem_append]; tauto)

theorem growth {a b c : Builder} (x : RecordingGrowth a b) (y : RecordingGrowth b c) : RecordingGrowth a c :=
  growthInvariant.trans x y

end VerifierCircuit.Proof
