module

public import Pi2.Eval.Sound.Circuit.Check
public import Spec.Pi2.Verifier
public import Spec.Pi2.VerifierSpec
public import Spec.Pi1.Data.Shapes
public import Spec.Recursion

/-!
# `Pi2.Sound.Checks`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Checks` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Checks`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Sound

open Spec.Field Spec Spec.Pi2 Pi2.Circuit


/-- **The block fold's condition** on a circuit's view (`Spec::block_diagonal`, which the Rust asserts): none with
the fold values. -/
def blockCheck : Fold → Circuit → Bool
  | .values, _ => true
  | .block, c => (VerifierSpec.of c).blockDiagonal

/-- **The evaluated check of a deployment at π1's setup commitment**: the compiled circuit's and its layout's, on
π1's verifier recorded there, with π1's contract IV there, and the block fold's condition on its view. -/
def setupCheck (d : Spec.Recursion.Deployment) (s : Spec.LeanPcs.Commitment) : Bool :=
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape Spec.Pi1.Data.programIv s
  acceptsCheck d.fold.rows graph iv &&
    layoutCheck d.fold graph (compileLayout d.fold.rows graph iv) (runFlow d.fold.rows graph iv)
      (runTrace d.fold.rows graph iv) &&
    blockCheck d.fold (adapt (compileLayout d.fold.rows graph iv))

/-- **The deployed π1 setup commitments** of a fold's deployments: the reference's (`SetupRoots::REFERENCE`) and the
benchmark's. -/
def deployedSetups (fold : Fold) : List (Spec.Recursion.Deployment × Spec.LeanPcs.Commitment) :=
  [(Spec.Recursion.reference fold, Spec.Pi1.Data.setupReference),
      (Spec.Recursion.bench8 fold, Spec.Pi1.Data.setupBench8)]

end Pi2.Sound

end
