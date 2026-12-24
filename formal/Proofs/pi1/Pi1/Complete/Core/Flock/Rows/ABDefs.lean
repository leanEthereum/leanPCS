-- New here: the block's `A₀ z`, `B₀ z` loops as folds (no Mathlib: the prover's own instances).
module

public import Spec.Pi1.Prover.Flock.Block

/-!
# `blockAB`'s loops as folds

`Spec.Pi1.FlockBlock.blockAB z` (`derive_block`) is its port loop (`portStep`) then its round loops (`roundAB`,
`laneStep`) as folds: `blockAB_eq`. Mathlib-free, so that its terms carry the prover's own instances.
-/

@[expose] public section

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Spec.Pi1.Keccak

/-- One port word's writes. -/
def portStep (z : Array UInt64) (s : Array UInt64 × Array UInt64) (w : Nat) : Array UInt64 × Array UInt64 :=
  match (w / 4, w % 4) with
  | (q, r) =>
    if r = roleY ∨ q = xQuad ∧ r ≠ roleC then (s.fst.set! w z[w]!, s.snd.set! w z[w]!)
    else if q < lanes then (s.fst.set! w z[w]!, s.snd.set! w (~~~0)) else (s.fst, s.snd)

/-- The state before round `j`, read from `z`. -/
def stateOf (z : Array UInt64) (j : Nat) : Array UInt64 :=
  Array.ofFn (n := lanes) fun l ↦ z[stateWord ((j : Int) - 1) l.val]!

/-- One lane's writes in round `j`. -/
def laneStep (z bl : Array UInt64) (j : Nat) (s : Array UInt64 × Array UInt64) (l : Nat) :
    Array UInt64 × Array UInt64 :=
  match (l % 5, l / 5) with
  | (x, y) =>
    if j + 1 < rounds then
      (((s.fst.set! (tWord j l) (~~~bl[(x + 1) % 5 + 5 * y]!)).set! (tWord j l + 32) z[tWord j l + 32]!),
        ((s.snd.set! (tWord j l) bl[(x + 2) % 5 + 5 * y]!).set! (tWord j l + 32) (~~~0)))
    else (s.fst.set! (tWord j l) (~~~bl[(x + 1) % 5 + 5 * y]!), s.snd.set! (tWord j l) bl[(x + 2) % 5 + 5 * y]!)

/-- Round `j`'s writes. -/
def roundAB (z : Array UInt64) (s : Array UInt64 × Array UInt64) (j : Nat) : Array UInt64 × Array UInt64 :=
  (List.range lanes).foldl (laneStep z (piRhoTheta (stateOf z j)) j) (s.fst, s.snd)

/-- `blockAB` as folds. -/
def abFold (z : Array UInt64) : Array UInt64 × Array UInt64 :=
  (List.range rounds).foldl (roundAB z)
    ((List.range (4 * quads)).foldl (portStep z) (Array.replicate words 0, Array.replicate words 0))

/-- An `if` of two `yield`s is the `yield` of the `if`. -/
theorem ite_pure_yield2 {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- **`blockAB` is its folds.** -/
theorem blockAB_eq (z : Array UInt64) : blockAB z = abFold z := by
  unfold blockAB abFold roundAB laneStep portStep stateOf
  simp only [ite_pure_yield2, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]

end Pi1.Complete.FlockCore.RowsProof

end
