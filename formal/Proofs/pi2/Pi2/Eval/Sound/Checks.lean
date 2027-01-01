module

public import Pi2.Eval.Sound.Circuit.Check
public import LeanPCS.Spec.Pi2.Verifier
public import LeanPCS.Spec.Pi2.VerifierSpec

/-!
# The block fold's evaluated condition

`blockCheck`: the block fold's condition on a circuit's view, a part of the evaluated checks. The module has no proof,
so that the runner of the checks compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Pi2 Pi2.Circuit

/-- **The block fold's condition** on a circuit's view (`Spec::block_diagonal`, which the Rust asserts): none with
the fold values. -/
def blockCheck : Fold → Circuit → Bool
  | .values, _ => true
  | .block, c => (VerifierSpec.of c).blockDiagonal

end Pi2.Sound

end
