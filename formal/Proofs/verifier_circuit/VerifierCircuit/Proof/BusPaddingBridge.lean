module

public import VerifierCircuit.Proof.BusLayoutRows

open LeanPCS

/-! # Two forms of the row bits

`padBits` reads the bits of the row count by `testBit` and `rowBit` by a shift. They give the same list. -/

@[expose] public section

namespace VerifierCircuit.Proof

theorem padBits_eq_rowBits (n k : Nat) : padBits n k = (List.range (k + 1)).map (rowBit n) := by
  rw [padBits, show rowBit n = fun i => if n.testBit i then 1 else 0 from funext (rowBit_eq n)]

end VerifierCircuit.Proof
