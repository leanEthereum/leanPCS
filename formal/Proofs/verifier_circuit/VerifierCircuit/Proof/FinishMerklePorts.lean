module

public import VerifierCircuit.Proof.FinishShuffleDestinations
public import VerifierCircuit.Proof.FinishPathRead
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.VerifierCircuit.Merkle

-- The lemmas hold for each instance of their classes, not only for the global instance.
set_option linter.concreteInstances false
variable [inv : BuilderInvariant]

private theorem getB : PortsKept (get : Build Builder) := by constructor; rintro s _ _ ⟨⟩; exact inv.refl s

theorem shuffle_ports [ShuffleInvariant inv] (rows : List (Val × Val)) (dest : List Nat) : PortsKept
    (shuffle rows dest) := by
  unfold shuffle
  exact PortActions.bind getB fun s => assignShuffle_growth rows (shuffleHints rows dest (s.values[·]!))

theorem merkleHash_ports [PermutationInvariant inv] (ws : List Word) : PortsKept (Merkle.hash ws) := by
  simp only [Merkle.hash,Std.Legacy.Range.forIn_eq_forIn_range']
  apply PortActions.bind
  · apply keepPorts_for; intro i state
    apply PortActions.bind
    · apply keepPorts_vec; intro j; split <;> repeat port_step
    · intro input; cases state <;> simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_true,
        ite_false]
      all_goals repeat port_step
  · intro st; cases st <;> repeat port_step

theorem paths_ports (qs : List Nat) (h r leaf : Nat) : PortsKept (readPaths qs h r leaf) := by
  intro x; constructor; rintro s t ⟨ps,y⟩ run
  rw [readPaths_builder run]; exact inv.refl _

end VerifierCircuit.Proof
