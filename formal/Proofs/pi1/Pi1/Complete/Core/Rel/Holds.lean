-- New here: what it means for one of π1's relations to hold on the stacks.
module

public import Spec.Pi1.Prover

/-!
# A relation holds on the stacks

A relation `Σ terms = value` (`Spec.Pi1.Relation`) **holds** on the three stacks (`RelationHolds`) when its value is
the sum of its terms' values (`termValue`): a term `coefficient · column(point)` is the coefficient times the column's
multilinear extension at the point (`columnAt`: its limbs' blocks' multilinear extensions, least significant variable
first (`Spec.Pi1.Prover.mleB`), combined by `1, y, y²`), the point's coordinates squared `twist` times; a `q_flock`
slot term `coefficient · q_flock_j(point)` is the coefficient times the multilinear extension at the point of slot `j`
of every block of `q_flock` (words `(i << slotBits) | j`, `slotBits` the variables the point leaves).

This is what the batch's weights compute (`Spec.Pi1.weightAt`: each term's eq weight on its column's blocks), the
ring-switch term (`twist = ringTwist`, Flock's claim) excepted: its value is the ring switch's weight, not a twisted
point's, and Flock's own facts state it.
-/

@[expose] public section

namespace Pi1.Complete.Core

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- A stack: its layout and its words. -/
abbrev StackWords := StackLayout × Array K

/-- The three stacks, by commitment. -/
abbrev Stacks := Commitment → StackWords

/-- `x` squared `n` times. -/
def frobN (n : Nat) (x : E) : E := (List.range n).foldl (fun y _ ↦ y * y) x

/-- **A column's value** at a point: `Σ_limb y^limb · mle(limb's block)(point)` (`Spec.Pi1.Prover.mleLimbs`). -/
def columnAt (s : StackWords) (column : Column) (point : List E) : E := mleLimbs s.1 s.2 column point

/-- **Slot `j` of `q_flock`'s blocks** at a point: the multilinear extension of the words `(i << slotBits) | j`. -/
def slotAt (s : StackWords) (j : Nat) (point : List E) : E :=
  let qf := stackK s.1 s.2 .qflock
  let vars := log2Ceil qf.size
  let slotBits := vars - point.length
  mleB (Array.ofFn (n := 2 ^ (vars - slotBits)) fun i ↦ qf.getD ((i.val <<< slotBits) ||| j) 0) point

/-- **A term's value** on the stacks. -/
def termValue (st : Stacks) (t : Term E) : E :=
  match t.column with
  | .qflockSlot j => t.coefficient * slotAt (st .c1) j t.point
  | column => t.coefficient * columnAt (st column.commitment) column (t.point.map (frobN t.twist))

/-- **The relation holds** on the stacks: its terms' values sum to its value. -/
def RelationHolds (st : Stacks) (r : Relation E) : Prop :=
  (r.terms.map (termValue st)).sum = r.value

/-- **The honest stacks**: `C1`'s, `C2`'s and the setup's layouts and words. -/
def honestStacks (shape : Shape) (c1 setup : Array K) (c2 : C2Data) : Stacks
  | .c1 => (StackLayout.new (c1Columns shape), c1)
  | .c2 => (c2.layout shape, c2.words)
  | .setup => (StackLayout.new (setupColumns shape), setup)

end Pi1.Complete.Core

end
