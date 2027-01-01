module

public import Pi2.Eval.Circuit.Sem
public import LeanPCS.Spec.Pi2.Compile.Builder

/-!
# `Pi2.Circuit.Flow`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Flow` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Flow`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Pi2 Spec.Pi2.Compile Lay

/-- `f i` for every `i` from `i₀` below `n`, tail-recursively. -/
def allFrom (f : Nat → Bool) (i n : Nat) : Bool :=
  if i < n then f i && allFrom f (i + 1) n else true
termination_by n - i

/-- **A flow**: per final position, the value placed there (`noneV` if none); per value, its producing position
(`noneV`: free) and a free value's anchor placement; per position, a rank along its value's chain and the position
whose push `σ` sends there. -/
structure Flow where
  cell : Array Nat
  producer : Array Nat
  anchor : Array Nat
  rank : Array Nat
  inv : Array Nat
  deriving Inhabited

def isExpr : Layout.Formula → Bool
  | .expr _ => true
  | _ => false

def isForward : Layout.Formula → Bool
  | .forward => true
  | _ => false

namespace Flow

variable (c : Layout.Circuit) (F : Flow)

/-- The value placed at `q`. -/
def cellAt (q : Nat) : Nat := F.cell.getD q noneV

/-- A value's producer. -/
def producerOf (u : Nat) : Nat := F.producer.getD u noneV

/-- **Placement `q` is reached** by `σ` from its value's producer, from a forward of the same value at a lower rank,
or is a free value's anchor. -/
def placeOk (q : Nat) : Bool :=
  let u := F.cellAt q
  u == noneV ||
    (let i := F.inv.getD q 0
     decide (i < size c) && sigmaAt c i == q &&
      ((F.producerOf u == i && isExpr (formulaAt c i)) ||
       (F.producerOf u == noneV && F.anchor.getD u noneV == q) ||
       (isForward (formulaAt c i) && F.cellAt i == u && decide (F.rank.getD i 0 < F.rank.getD q 0))))

/-- **The flow check**: every position's placement is reached (and the positions are fewer than `noneV`). -/
def ok : Bool := decide (size c ≤ noneV) && allFrom (F.placeOk c) 0 (size c)

end Flow

end Pi2.Circuit

end
