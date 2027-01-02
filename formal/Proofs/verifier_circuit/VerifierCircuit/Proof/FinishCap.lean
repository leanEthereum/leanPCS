module

public import VerifierCircuit.Proof.FinishMerkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem related_indices {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (rel : List.Forall₂ R xs ys) (start : Nat := 0) :
    List.Forall₂ (fun a b => R a.1 b.1 ∧ a.2 = b.2) (xs.zipIdx start) (ys.zipIdx start) := by
  induction rel generalizing start with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h,rfl⟩ (ih _)

end VerifierCircuit.Proof
