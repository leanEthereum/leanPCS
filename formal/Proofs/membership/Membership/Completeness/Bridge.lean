-- New here, after leanVM's `LeanPcs.Complete.fwdOnly_eval` (`LeanVM/Pcs/Complete/ExpReplay.lean`), with coins.
module

public import Membership.Completeness.Accept
public import LeanVM.Pcs.Complete.ExpTools
public import PcsUse.Run
public import PcsUse.Honest

/-!
# A run against the lazy permutation is a run at a function

A computation that asks coins and forward calls of the permutation only (`FComp`, embedded in the model by `embed`),
run against the lazily sampled permutation from edges `E`: every outcome keeps `E`'s answers, and its value is the
computation's value at any function `g` that agrees with the final edges, its coins read off some tape
(`evalAt g`, in `StateT (List ℕ) Id`): **`bridge`**. The model's interpretation at a function is a monad morphism,
so the membership prover's and verifier's specifications evaluate there to themselves over `pure ∘ g`
(`Natural.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open PcsUse.Honest

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics Spec

/-! ## Coins and forward calls -/

/-! ## The bridge -/

end Membership.Completeness

end
