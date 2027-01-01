module

public import VerifierCircuit.Proof.FinishPoolClasses
public import VerifierCircuit.Proof.ComposeDescriptorClasses

/-! # Compact addresses and tree bounds of the Merkle pool

A word with address evidence keeps a compact address in the finished circuit. So the words that the serializer reads
from a pool with `PoolReached` are the words of `EncodingWordsPool`, and the trees of its openings have the number and
the height bounds of `TreeReads`.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open Spec.VerifierCircuit.Universal (PoolEncoding)
open LeanPCS.Spec.VerifierCircuit.Universal.Merkle

/-- A word with address evidence is allocated and has a compact address. -/
theorem Reached.address {b : Builder} (hb : ForestReady b) {j : Word} (h : Reached b j) :
    j < b.parent.size ∧ Addressable b j := by
  have bound : j < b.parent.size := hb.allocated.size ▸ h.1
  refine ⟨bound,?_⟩
  rcases h.2 with covered | wire | ⟨dep,d,src⟩
  · exact covered.address hb
  · exact booleanWire_address hb.toFinishReady wire
  · rcases dep.address_or_product hb.toFinishReady bound with address | product
    · exact address
    · exact d.product_address hb src product

end VerifierCircuit.Proof
