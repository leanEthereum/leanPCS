module

public import VerifierCircuit.Proof.MerkleAbsorb

public import VerifierCircuit.Proof.FinishShuffleDestinations
public import VerifierCircuit.Proof.FinishPathRead
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Merkle
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable [inv : BuilderInvariant]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
private theorem getB : PortsKept (get : Build Builder) := by constructor; rintro s _ _ ⟨⟩; exact inv.refl s

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem shuffle_ports [ShuffleInvariant inv] (rows : List (Val × Val)) (dest : List Nat) : PortsKept
    (shuffle rows dest) := by
  unfold shuffle
  exact PortActions.bind getB fun s => assignShuffle_growth rows (shuffleHints rows dest (s.values[·]!))

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem absorbBlock_ports [PermutationInvariant inv] (s : Option Lanes) (v : Vector Word 17) :
    PortsKept (Spec.VerifierCircuit.Merkle.absorbBlock s v) := by
  have mix (l : Lanes) (i : Nat) : PortsKept (Spec.VerifierCircuit.Merkle.mix v l i) := by
    unfold Spec.VerifierCircuit.Merkle.mix
    dsimp only
    repeat port_step
  cases s <;> unfold Spec.VerifierCircuit.Merkle.absorbBlock <;> repeat first | with_reducible apply mix | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem merkleHash_ports [PermutationInvariant inv] (ws : List Word) : PortsKept (Merkle.hash ws) := by
  rw [HashBlocks.by_round]
  unfold HashBlocks.pads HashBlocks.padWord HashBlocks.hashRound HashBlocks.hashResult
  repeat first | with_reducible apply absorbBlock_ports | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem paths_ports (qs : List Nat) (h r : Nat) : PortsKept (readPaths qs h r) := by
  intro x; constructor; rintro s t ⟨ps,y⟩ run
  rw [readPaths_builder run]; exact inv.refl _

end VerifierCircuit.Proof
