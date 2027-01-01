module

public import VerifierCircuit.Proof.ComposeAnnounced
public import VerifierCircuit.Proof.ComposePrefix
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WalkRoundAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash (digestHalves)

theorem size_fields {α : Type} {vs : List α} (n : Nat) (len : vs.length = 2+n) :
    ∃ mem rows rate, vs = mem :: (rows ++ [rate]) ∧ rows.length = n := by
  cases vs with
  | nil => simp at len; omega
  | cons mem tail =>
    rcases List.eq_nil_or_concat tail with rfl | ⟨rows,rate,eq⟩
    · simp at len; omega
    · rw [List.concat_eq_append] at eq
      subst tail
      exact ⟨mem,rows,rate,rfl,by simp at len; omega⟩

end VerifierCircuit.Proof
