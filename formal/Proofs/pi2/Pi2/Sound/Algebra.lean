module

public import Pi2.Sound.Trace
public import Spec.Pi2.Prover
public import Pi2.Piop.Block
public import Pi2.HashLimbs
public import Pi2.Eval.Sound.Algebra

/-!
# π2's soundness: the words, the claims and the bad sets

The interface between the games of π2's soundness (the Fiat–Shamir chain, leanPCS's extraction) and its algebra
(the PIOP's rounds on the compiled circuit). It gives `W`'s and `Q`'s words of an instance, a claim that holds of
words (`Holds`), and the **bad sets** of each challenge (`BadSets`), each a function of what precedes the challenge in
the transcript (the instance, the public scalars, `W`'s extracted words, the challenges before, `Q`'s extracted words
from `t` on, the fold values, or the block fold's coefficients and half row, before).

The verifier's view is in terms of `Spec.Pi2` and `Pi2.Piop` (`Head`, `valuesReduced`, `blockTail`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec.Pi2 Pi2.Piop
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM (bytecodeWords)
open Spec LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec.Pi2 Pi2.Piop
open Security.Recursion (StreamCells deployments instanceAt programIv)

/-! ## The words and the claims -/

/-- The shape of `Q`'s commitment for a circuit (`stack_vars`), at leanPCS's rate. -/
abbrev quotientShape (c : Spec.Pi2.Circuit) : Spec.LeanPcs.Shape := ⟨(stackVars c.logN).2.1⟩

/-- `W`'s words of an instance. -/
abbrev WWords (inst : Instance) : Type := Vector K (2 ^ inst.circuit.witnessShape.n)

/-- `Q`'s words of an instance. -/
abbrev QWords (inst : Instance) : Type := Vector K (2 ^ (quotientShape inst.circuit).n)

/-- **A claim holds of words**: their multilinear extension takes its value at its point (leanPCS's
`PcsClaim.Holds`). -/
def Holds {n : Nat} (words : Vector K (2 ^ n)) (c : Spec.Pi2.Claim) : Prop :=
  multilinearEval (words.toList.map ofK) c.1 = c.2

/-! ## The bad sets -/

/-- **The bad sets of the challenges**, each a function of what precedes it: `α` of the instance, the public scalars
and `W`'s words; `γ` of those and `α`; `t` of those, `γ` and `Q`'s words; D8t's `ρ` of those, `t`, the fold values and
`σ(t)`; the block fold's `x` of those, `t` and `P`'s coefficients, its `ρ` of those, `x` and the half row. -/
structure BadSets where
  alpha : (inst : Instance) → List E → WWords inst → E → Prop
  gamma : (inst : Instance) → List E → WWords inst → E → E → Prop
  t : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → Prop
  rho : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → Array E → E → E → Prop
  x : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → List E → E → Prop
  rhoBlock : (inst : Instance) → List E → WWords inst → E → E → QWords inst → E → List E → E → Array E → E → Prop

end Pi2.Sound

end
