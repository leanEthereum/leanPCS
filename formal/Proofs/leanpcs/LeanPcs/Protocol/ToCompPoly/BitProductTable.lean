/-
  LeanPcs.Protocol.ToCompPoly.BitProductTable

  The geometric hypercube table. Candidate for CompPoly.
-/

module

public import CompPoly.Multilinear.Basic

/-!
# The geometric table

`powersTable a n`: the table of `2^n` entries whose entry `i` is `a ^ i`. Nothing here
transcribes a source.
-/

namespace LeanPcs.Protocol

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The geometric table: entry `i` is `a ^ i`. -/
def powersTable (a : R) (n : ℕ) : CMlPolynomialEval R n :=
  Vector.ofFn fun i ↦ a ^ i.val

end
end LeanPcs.Protocol
