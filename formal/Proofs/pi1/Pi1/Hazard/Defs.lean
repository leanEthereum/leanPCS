-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Split
public import Pi1.Ids.Model
public import Pi1.Ids.EvalKinds
public import Spec.Pi1.Record
public import Security.Pi1

/-!
# The merge hazard

π2's circuit is compiled from π1's recorded graph (`Spec.Pi1.record`), which merges `combine`'s points by node; π1's
verifier merges them by value. The two differ only where a merge by value strictly extends `y(t)`, at a root of
`Z_bad = (y_0 + X)(y_0 + p_0)` (`Pi1.Ids.zBad`, `p_0` Flock's point's first coordinate).

* `MergeSafe`: what the merges' comparison reads of the relations at `t`: each relation's kind (on `C1`, its terms at
  prefixes of the digits `w`, `y(t)` or Flock's point; its slots at `y(t)`), each term on its relation's commitment,
  each term but a slot at a point at least as long as its column's variables;
* `relsWith`: the verifier's prefix before its merges (`reduceRels`) on a stream, from the seed, over `π`;
* `zbAt`: `Z_bad` at the prefix's `t`;
* **`HazardRun`**: on the stream, the prefix completes and `t` is a root of `Z_bad`;
* **`GraphOrHazard`**: at the reference shapes, over every permutation of the identity monad, wherever the recorded
  graph returns claims, the verifier accepts with the same claims, or the stream is a merge hazard.
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-- **A layout of a commitment** among the stacks' layouts (`batch`'s). -/
def layoutAt (layouts : List (Commitment × StackLayout)) (c : Commitment) : StackLayout :=
  ((layouts.find? (·.1 == c)).map (·.2)).getD default

/-- **A column's variables** in its commitment's layout (`weightPart`'s). -/
def colVars (layouts : List (Commitment × StackLayout)) (col : Column) : Nat :=
  (((layoutAt layouts col.commitment).limbs col).head?.map (·.2.1)).getD 0

/-- **The relations at `t` are safe to merge by node**: each relation's kind (`Pi1.Ids.Kind`, at the digits
`wOf shape t`, `y(t)` and Flock's point `fp`); each term on its relation's commitment; each term but a slot at a point
at least as long as its column's variables. -/
def MergeSafe (shape : Shape) (layouts : List (Commitment × StackLayout)) (t : E) (fp : List E)
    (rels : List (Relation E)) : Prop :=
  (∀ r ∈ rels, Pi1.Ids.Kind (Pi1.Ids.wOf shape t) (Pi1.Ids.yOf shape t) fp r) ∧
    ∀ r ∈ rels, ∀ tm ∈ r.terms, tm.column.commitment = r.commitment ∧
      ((∀ j, tm.column ≠ .qflockSlot j) → colVars layouts tm.column ≤ tm.point.length)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The verifier's prefix on a stream**, over `π`: the seed of the contract's IV `iv` and the public input, then
`reduceRels` (as `Spec.Pi1.reduceWith` runs `reduce`). -/
def relsWith (shape : Shape) (iv publicInput stream : Bytes) : m (Except Error (RelsOut E) × KeccakChannel) := do
  let channel ← KeccakChannel.initWith π name iv publicInput stream
  ((reduceRels shape (publicWords publicInput) : ChannelM m (RelsOut E)).run π).run.run channel

end With

/-- **`Z_bad` at the prefix's `t`**, `p_0` the first coordinate of its Flock point. -/
noncomputable def zbAt (shape : Shape) (out : RelsOut E) : E :=
  (Pi1.Ids.zBad shape (out.flockPoint.getD 0 0)).eval out.t

/-- **The merge hazard on a stream**, over `π`: the verifier's prefix completes, and its `t` is a root of `Z_bad`. -/
def HazardRun (π : KeccakState → Id KeccakState) (shape : Shape) (iv publicInput stream : Bytes) : Prop :=
  ∃ out, (Id.run (relsWith π shape iv publicInput stream)).1 = .ok out ∧ zbAt shape out = 0

/-- **The recorded graph is the verifier off the merge hazard**: at the reference shapes, over every permutation of
the identity monad, wherever `record`'s graph returns claims, the verifier accepts with those claims, or the stream
is a merge hazard. -/
def GraphOrHazard : Prop :=
  ∀ (π : KeccakState → Id KeccakState) (shape : Shape), shape ∈ Security.Pi1.shapes →
    ∀ (setup : LeanPcs.Commitment) (iv publicInput stream : Bytes) (claims : List Bytes),
      Id.run ((record shape setup).runWith π iv publicInput stream) = some claims →
        (accepted (Id.run (reduceWith π shape iv publicInput stream))).map (Spec.Pi1.claims setup) = some claims ∨
          HazardRun π shape iv publicInput stream

end Pi1.Hazard

end
