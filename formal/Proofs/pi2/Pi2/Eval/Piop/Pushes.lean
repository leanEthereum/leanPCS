module

public import LeanPCS.Spec.Pi2.Verifier
public import LeanPCS.Spec.Pi2.VerifierSpec

/-!
# `Pi2.Piop.Pushes`: the definitions of the evaluated checks

The definitions of `Pi2.Piop.Pushes` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Piop.Pushes`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Piop

open Spec.Pi2

variable (c : Circuit)

/-- Pair `i` of the circuit. -/
def pairAt (i : Nat) : Pair := c.pairs.getD i default

/-- Pair `i`'s formula. -/
def formulaAt (i : Nat) : Formula := c.formulas.getD (pairAt c i).formula default

end Pi2.Piop

end
