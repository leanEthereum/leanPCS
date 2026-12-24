-- New here: π1-rec4's verifier as its prefix (the prover's `reduceCombined`) followed by its batch.
module

public import Spec.Pi1.Prover.Claims

/-!
# The verifier, split before its batch

`Spec.Pi1.Prover.reduceCombined` (`Spec/Pi1/Prover/Claims.lean`, the Rust's `reduce_combined`) is `Spec.Pi1.reduce`'s
code before its `batch`, line for line. **`reduce_eq`**: in every lawful monad and for every scalar, `reduce` is
`reduceCombined` followed by `batch` on what it leaves (`finish`): the prover's `combinedOn` runs the verifier's own
prefix.
-/

@[expose] public section

namespace Pi1.Complete

open Spec Spec.Pi1 Spec.Pi1.Prover

variable {S : Type} {M : Type → Type} [Monad M] [LawfulMonad M] [Channel S M] [Inhabited S]

/-- **What `reduce` does after its prefix**: the batch on the combined claims, then the reduction's result. -/
def finish (out : CombinedOut S) : M (Reduced S) := do
  let openings ← batch out.combined out.layouts out.ringMap out.lambda
  pure ⟨out.roots, out.oods, openings, out.relations, out.layouts.map fun (c, l) ↦ (c, l.vars)⟩

/-- **`reduce` is its prefix, then the batch.** -/
theorem reduce_eq (shape : Shape) (publicWords : List S) :
    (reduce shape publicWords : M (Reduced S)) =
      (reduceCombined shape publicWords : M (CombinedOut S)) >>= finish := by
  unfold reduce reduceCombined finish
  cases hv : shape.validate <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl

end Pi1.Complete

end

/-- info: 'Pi1.Complete.reduce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.reduce_eq
