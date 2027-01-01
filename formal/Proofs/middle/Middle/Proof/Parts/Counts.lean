module

public import Middle.Proof.Parts.Decode
public import Middle.Statement.Setup

/-!
# The sizes of a circuit that M's setup takes

`Counts` bounds the sizes of a circuit that the layout of `Spec.Middle.Setup.new` reads. With them the setup exists at
each root of `F` and fits M's argument and its error bound (`Middle.Proof.setup_fits`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Statement

open Spec.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- **The sizes of a circuit that M's setup takes**, with `L` the variables of the bytecode. The circuit has the public
cells of the input and of the bytecode's point and value, the two sides of each shuffle have one length, and the circuit
is well formed. It has at most `2^16` Keccak-f calls, `2^26` gates, `2^19` shuffle records, `2^26` packed elements and
`2^26` constants. -/
structure Counts (c : Circuit) (L : ℕ) : Prop where
  ports : c.ports.size = inputPorts + 3 * (L + 1)
  shuffles : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true
  wellFormed : WellFormed c
  calls : c.permutations.size ≤ 2 ^ 16
  gates : c.gates.size ≤ 2 ^ 26
  records : (c.shuffles.toList.map (·.src.length)).sum ≤ 2 ^ 19
  packed : (packedOf c).length ≤ 2 ^ 26
  constants : (constantsOf c).length ≤ 2 ^ 26

end Middle.Statement

end
