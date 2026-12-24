-- New here: the column marginal with its size a variable (no Mathlib: the prover's own instances).
module

public import Spec.Pi1.Prover.Flock

/-!
# The column marginal, its size a variable

`marginalN N` is `Spec.Pi1.FlockProver.columnMarginal`'s code with its `2^17` positions a variable `N`
(`columnMarginal_eq`, by `rfl`): its loops are then read as folds without the kernel unrolling `2^17` positions.
Mathlib-free, so that its terms carry the prover's own instances.
-/

@[expose] public section

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Keccak

/-- **`columnMarginal` on `N` positions.** -/
def marginalN (N : Nat) (alpha : E) (e : Array E) : Array E := Id.run do
  let mut out : Array E := Array.replicate N 0
  for s in List.range N do
    let weight := e[s]!
    let (fa, fb) := FlockBlock.rowForm s
    let weightB := alpha * weight
    for col in fa.columns do
      out := out.modify col (· + weight)
    if fa.one then out := out.modify constantColumn (· + weight)
    for col in fb.columns do
      out := out.modify col (· + weightB)
    if fb.one then out := out.modify constantColumn (· + weightB)
  let alpha2 := alpha * alpha
  for s in List.range N do
    out := out.modify s (· + alpha2 * e[s]!)
  pure (out.modify constantColumn (· + alpha2 * alpha))

theorem columnMarginal_eq (alpha : E) (e : Array E) : columnMarginal alpha e = marginalN (2 ^ logSize) alpha e := rfl

theorem ite_pure_yield' {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- **One row's step** of the column marginal: its left form's columns and constant at its weight, its right
form's at `α` times it. -/
def rowStep (alpha : E) (e : Array E) (b : Array E) (a : Nat) : Array E :=
  if (FlockBlock.rowForm a).1.one = true then
    if (FlockBlock.rowForm a).2.one = true then
      (List.foldl (fun b a_1 => b.modify a_1 fun x => x + alpha * e[a]!)
            ((List.foldl (fun b a_1 => b.modify a_1 fun x => x + e[a]!) b
                  (FlockBlock.rowForm a).1.columns).modify
              constantColumn fun x => x + e[a]!)
            (FlockBlock.rowForm a).2.columns).modify
        constantColumn fun x => x + alpha * e[a]!
    else
      List.foldl (fun b a_1 => b.modify a_1 fun x => x + alpha * e[a]!)
        ((List.foldl (fun b a_1 => b.modify a_1 fun x => x + e[a]!) b
              (FlockBlock.rowForm a).1.columns).modify
          constantColumn fun x => x + e[a]!)
        (FlockBlock.rowForm a).2.columns
  else
    if (FlockBlock.rowForm a).2.one = true then
      (List.foldl (fun b a_1 => b.modify a_1 fun x => x + alpha * e[a]!)
            (List.foldl (fun b a_1 => b.modify a_1 fun x => x + e[a]!) b
              (FlockBlock.rowForm a).1.columns)
            (FlockBlock.rowForm a).2.columns).modify
        constantColumn fun x => x + alpha * e[a]!
    else
      List.foldl (fun b a_1 => b.modify a_1 fun x => x + alpha * e[a]!)
        (List.foldl (fun b a_1 => b.modify a_1 fun x => x + e[a]!) b (FlockBlock.rowForm a).1.columns)
        (FlockBlock.rowForm a).2.columns

/-- **`marginalN`'s loops as folds.** -/
theorem marginalN_eq_fold (N : Nat) (alpha : E) (e : Array E) : marginalN N alpha e =
    ((List.range N).foldl (fun b a => b.modify a fun x => x + alpha * alpha * e[a]!)
      ((List.range N).foldl (rowStep alpha e) (Array.replicate N 0))).modify constantColumn
        (fun x => x + alpha * alpha * alpha) := by
  unfold marginalN
  simp only [ite_pure_yield', List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  rfl

end Pi1.Complete.FlockCore

end
