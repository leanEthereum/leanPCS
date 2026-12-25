/-
  LeanPcs.Protocol.EndToEnd.Front.OodBind

  The stack's multilinear extension at a point, what an out-of-domain claim reads.
-/

module

import LeanPcs.Protocol.EndToEnd.Front.LayoutArith
import LeanPcs.Protocol.ToArkLib.Whir.Ood
import LeanPcs.Protocol.Whir.Sound.Prob
public import LeanPcs.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.Compile.SpecRules.Leaves
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Data.Set.Card

/-!
# The stack's extension at a point

`stackAt q z`: the multilinear extension of the stack `q` at `z`, with the verifier's `eq_eval`
against the cube points (`boolPoint`): what an out-of-domain claim `(eq(z, ·), y)` reads.
-/

namespace LeanPcs.Protocol.EndToEnd.Front

open Spec.Field LeanPcs.Protocol.Compile Spec.Verifier Spec.Verifier.Compile.VerifierProgram
open CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

variable {μ : ℕ}

/-- The stack's multilinear extension at `z`, with the verifier's `eq_eval`. -/
def stackAt (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

end
end LeanPcs.Protocol.EndToEnd.Front
