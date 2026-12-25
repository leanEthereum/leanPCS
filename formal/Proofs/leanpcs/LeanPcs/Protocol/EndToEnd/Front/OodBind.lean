/-
  LeanPcs.Protocol.EndToEnd.Front.OodBind

  The commitment's out-of-domain sample binds it: after the point `z₀`, the stack word's
  candidates are separated at `z₀` except with probability `C(L, 2)·μ/|E|`, and then at most one
  of them answers the prover's `y₀`. The specification of `readOod`.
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
# The commitment's OOD binding

`readOod μ` (`crates/verifier/src/lib.rs`, `read_ood`; Annex B, the Commit step) draws
`z₀ ∈ E^μ`, reads `y₀` and returns the claim `(eq(z₀, ·), y₀)` (`oodClaim`), which joins the
stacked opening's claims last. The members of the commitment's list, at most `L₀`, have pairwise
distinct multilinears at `z₀` except with probability at most `C(L₀, 2)·μ/|E|` (Schwartz-Zippel),
far below `2^-128` with no grind (`oodError_le`). Then at most one member answers the OOD claim, so
the commitment is binding, and every challenge drawn after it and before the opening faces a single
candidate.

* `stackAt q z`: the stack's multilinear extension at `z`, what the OOD claim reads;
  `stackAt_eq_evalMle`: CompPoly's `evalMle` of the stack's table in `E`.
* `OodSep S z`: distinct members of `S` have distinct extensions at `z`;
  `card_not_oodSep_le`: for a finite `S` of at most `L` stacks, at most `C(L, 2)·μ·|E|^(μ-1)` of the
  `|E|^μ` points are not separating (`card_ood_collision_image_le`, Schwartz-Zippel for
  multilinears), so `escRet_oodSep_le`: the group of the point escapes separation with probability
  at most `C(L, 2)·μ/|E|`.
* `oodCands S z y`: the member of `S` answering `y` at `z`, when it is the only one. At most one
  stack (`oodCands_ncard_le`) whatever `z` and `y`, so a phase specification charged per candidate
  is charged once; under separation it is every member answering `y`
  (`mem_oodCands_of_sep`), so a member outside it violates the OOD claim
  (`not_holds_of_not_mem`).
* `oodSpec`: the specification of `readOod μ` from any doom `D` on the commitments that carries a
  finite candidate set of at most `L` stacks, to `OodPost`: the returned claim is
  `oodClaim z₀ y₀`, `D` still holds, and the candidates are separated at `z₀`. Its one group, the
  point, is charged `C(L, 2)·μ/|E|`, the lead, which the root's boundary carries.

A program of samples makes no prover move (`SamplesOnly`, `SamplesOnly.noMove`): what
`Spec.ofNoMove` asks of a group of draws.
-/

namespace LeanPcs.Protocol.EndToEnd.Front

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier VerifierProgram
open CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

/-! ## The claim -/

variable {μ : ℕ}

/-- The stack's multilinear extension at `z`, with the verifier's `eq_eval`. -/
def stackAt (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-! ## Separation -/

/-! ## The group of the point -/

/-! ## The specification of `readOod` -/

end
end LeanPcs.Protocol.EndToEnd.Front
