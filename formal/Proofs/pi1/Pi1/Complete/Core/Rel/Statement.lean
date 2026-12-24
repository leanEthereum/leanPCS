-- New here: the relations at `t` on the honest values, their degenerate challenges, and what is claimed of them.
module

public import Pi1.Complete.Core.Rel.TraceFacts
public import Pi1.Complete.Core.Rel.Holds
public import Pi1.Sound.Code.Program
public import Security.Pi1

/-!
# The relations at `t`, stated

**`honestRelations`**: the relations the verifier states at `t` (`Pi1.Sound.Code.mainRelsE`, `heapRelationsE`: the
code link's pure verifier, which `Pi1.Sound.Code.reduce_obsEq` shows `Spec.Pi1.reduce` computes), on the values the
honest prover sends (`Spec.Pi1.Prover.valuesAt`) and the row counts it sends; Flock's ring-switch claim excepted
(Flock's facts). **`honestStacks`** are the words it commits.

The degenerate challenges:

* **`BadBeta`**: a pulled tuple's fingerprint, or the initial state's, vanishes (then a table's pull product, a
  memory cell's or an instruction's final fingerprint, or `expected_root`'s denominator is zero). For given weights
  at most `|pulled| + 1` values of `β` (`badBeta_card`);
* **`BadT`**: `t` is a point `ω_j` of `V_R`, `R = tDigits shape` the count of `t`'s digits the verifier takes: a root
  of `w_R`, hence of every `w_r`, `r ≤ R`. At most `2^R` values (`badT_card`).

**`RelationsAtT`** is what this part proves: on a trace with its facts (`TraceFacts`) and non-degenerate `β`, `t`,
`C2` is made (`c2Of` is some) and every relation at `t` holds on the honest stacks.
-/

@[expose] public section

namespace Pi1.Complete.Core

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-! ## The honest values and relations -/

/-- **The digits of `t`** the verifier takes (`max h (r_W + 4) + 2` of them). -/
def digitsAt (shape : Shape) (t : E) : List E := digitsE t (max shape.heap.h (shape.constraintVars + 4) + 2)

/-- **The row counts as the verifier reads them** (`next_integer(4)`: big-endian, in limb `0`). -/
def countsE (shape : Shape) : List E := shape.tableRows.map fun rows ↦ eK rows.toUInt64

/-- **The relations at `t`** (`mainRelsE`, then `heapRelationsE`) on the honest values: the shape the trace's, the
counts its rows, `vals` what the prover sends at `t`. -/
def relationsWith (shape : Shape) (publicInput : Bytes) (alphas : List E) (beta gamma t : E) (vals : List E) :
    List (Relation E) :=
  let heights := shape.heights
  let w := digitsAt shape t
  let weights := (UniStatement.eqKernel alphas).toList
  let countBits := countBitsE heights (countsE shape)
  let active := (countBits.zip heights).map fun (bs, r) ↦ activeVanishingFromBitsE w bs r
  let m := mainRelsE shape (publicWords publicInput) alphas weights beta gamma t w vals
  (heapRelationsE shape active weights beta w m m.relations).1.toList

/-- `C1`'s honest words. -/
def c1Of (trace : Trace) : Array K := (c1Words trace (qflockOf trace)).toArray

/-- The setup's honest words. -/
def setupOf (trace : Trace) (program : Spec.KeccakVm.Program) : Array K := (setupWords program trace.shape).toArray

/-- **The honest relations at `t`**: on the values `valuesAt` sends from the honest stacks. -/
def honestRelations (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta gamma t : E) : List (Relation E) :=
  relationsWith trace.shape trace.publicInput alphas beta gamma t
    (valuesAt trace (c1Of trace) (setupOf trace program) c2 alphas beta t)

/-! ## The degenerate challenges -/

/-- A tuple's fingerprint `β + Σ_s w_s u_s`. -/
def fingerprint (weights : Array E) (beta : E) (u : List E) : E :=
  u.zipIdx.foldl (fun acc (x, s) ↦ acc + weights.getD s 0 * x) beta

/-- **A degenerate `β`**: a pulled tuple's fingerprint vanishes, or the initial state's. -/
def BadBeta (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) (beta : E) : Prop :=
  ∃ u ∈ stateTuple 1 :: pulledTuples trace program, fingerprint (eqTableE alphas) beta u = 0

/-- The count of `t`'s digits the verifier takes at a shape (`digitsAt`'s). -/
def tDigits (shape : Shape) : Nat := max shape.heap.h (shape.constraintVars + 4) + 2

/-- **A degenerate `t`**: a point of `V_R`, `R = tDigits shape`. -/
def BadT (shape : Shape) (t : E) : Prop := ∃ j < 2 ^ tDigits shape, t = ofK (Spec.Membership.point j)

/-! ## The claim -/

/-- **A deployed shape's sizes**: the trace's heights, memory and bytecode sizes are those of a shape of
`Security.Pi1.shapes` (`traceOf_shape`). -/
def DeployedSizes (trace : Trace) : Prop :=
  ∃ shape ∈ Security.Pi1.shapes, trace.shape.heights = shape.heights ∧ trace.shape.logMemory = shape.logMemory ∧
    trace.shape.logBytecode = shape.logBytecode

/-- **The relations at `t` hold**: on a trace with its facts, at a deployed shape's sizes, and non-degenerate `β` and
`t`, `C2` is made and every relation at `t` holds on the honest stacks. -/
def RelationsAtT : Prop :=
  ∀ (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes),
    TraceFacts trace program publicInput → DeployedSizes trace →
  ∀ (c beta gamma t : E), ¬ BadBeta trace program (busSquares c 4) beta → ¬ BadT trace.shape t →
    ∃ c2, c2Of trace program (qflockOf trace) (busSquares c 4) beta gamma = some c2 ∧
      ∀ r ∈ honestRelations trace program c2 (busSquares c 4) beta gamma t,
        RelationHolds (honestStacks trace.shape (c1Of trace) (setupOf trace program) c2) r

end Pi1.Complete.Core

end
