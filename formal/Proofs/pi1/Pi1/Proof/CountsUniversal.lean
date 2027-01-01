module

public import Pi1.Proof.CountsNodes
public import Pi1.Proof.Parts.Counts
public import VerifierCircuit.Count.Walk
public import VerifierCircuit.Count.WellFormed
import Pi1.Proof.HonestTablesShuffle

/-!
# The sizes of the verifier circuit that π1's setup takes

`counts_universal` derives all of π1's circuit bounds from `VerifierCircuit.Count` and the counts of π1's nodes.
-/

open LeanPCS

@[expose] public section

namespace Pi1.Proof

open Spec.LeanIsa (LeanIsaProgram bytecodeWords)
open VerifierCircuit
open VerifierCircuit.Statement (Admitted)
open LeanPCS.Spec.VerifierCircuit (Circuit)

variable {p : LeanIsaProgram} {cap : Security.Pi1.Capacity} {c : Circuit}
  {e : Spec.VerifierCircuit.Universal.PoolEncoding}

/-- The verifier circuit of an admitted program of at most `2^27` instructions fits π1's setup. -/
theorem counts_universal (ha : Admitted p cap) (hlog : p.logSize ≤ 27)
    (hc : Statement.circuit (bytecodeWords p) cap = some (c, e)) :
    Statement.Counts c (p.logSize + 4) := by
  have gates : c.gates.size ≤ 2 ^ 22 := VerifierCircuit.Count.circuit_gates hlog hc
  obtain ⟨calls, records, shuffles⟩ := VerifierCircuit.Count.circuit_sizes hlog hc
  have ports := VerifierCircuit.Count.ports ha hc
  have sides := List.map_congr_left (Honest.dst_length shuffles)
  have packed := packedOf_length_le c
  have constants := constantsOf_length_le c
  rw [sides, ports, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)] at packed
  rw [sides, portNodes_length ports, Spec.Pi1.inputPorts] at constants
  refine ⟨ports, shuffles, VerifierCircuit.Count.wellFormed ha hc, calls, ?_, records, ?_, ?_⟩ <;> omega

end Pi1.Proof

end
