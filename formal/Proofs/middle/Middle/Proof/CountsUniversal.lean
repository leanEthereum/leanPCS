module

public import Middle.Proof.CountsNodes
public import Middle.Proof.Parts.Counts
public import VerifierCircuit.Count.Walk
public import VerifierCircuit.Count.WellFormed
import Middle.Proof.HonestTablesShuffle

/-!
# The sizes of the verifier circuit that M's setup takes

`counts_universal` derives all of M's circuit bounds from `VerifierCircuit.Count` and the counts of M's nodes.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.LeanIsa (LeanIsaProgram bytecodeWords)
open VerifierCircuit
open VerifierCircuit.Statement (Admitted)
open LeanPCS.Spec.VerifierCircuit (Circuit)

variable {p : LeanIsaProgram} {cap : Security.Middle.Capacity} {c : Circuit}
  {e : Spec.VerifierCircuit.Universal.PoolEncoding}

/-- The verifier circuit of an admitted program of at most `2^27` instructions fits M's setup. -/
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
  rw [sides, portNodes_length ports, Spec.Middle.inputPorts] at constants
  refine ⟨ports, shuffles, VerifierCircuit.Count.wellFormed ha hc, calls, ?_, records, ?_, ?_⟩ <;> omega

end Middle.Proof

end
