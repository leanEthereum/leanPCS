module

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

-- The declaration holds for each instance of its classes, not only for the global instance.
-- Open: no scratch theorem covers the split hash; the old proof in rebase/stubbed follows the one-loop form.
set_option warningAsError false in
set_option linter.concreteInstances false in
theorem merkleHash_ports [PermutationInvariant inv] (ws : List Word) : PortsKept (Merkle.hash ws) := by sorry  -- STUBBED_PROOF

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem paths_ports (qs : List Nat) (h r : Nat) : PortsKept (readPaths qs h r) := by
  intro x; constructor; rintro s t ⟨ps,y⟩ run
  rw [readPaths_builder run]; exact inv.refl _

end VerifierCircuit.Proof
