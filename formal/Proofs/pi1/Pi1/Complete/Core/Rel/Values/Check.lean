-- New here: the tables' flushes as the prover's and the verifier's readings of them need, an evaluated check.
module

public import Pi1.Complete.Core.Rel.Count
public import Pi1.Sound.Code.Values

/-!
# The tables' flushes, checked

**`flushesAgree`** (evaluated on the six tables, like `readsAgree`): each table's sent columns are columns of the
table and the prover's marks of them are the verifier's pattern (`sentPatternE`); every flush's pulled and pushed
tuple has at most sixteen forms, each monomial of nonzero coefficient of degree at most two, on columns of the table,
not both unsent (`tupleExact`: `linearise` then drops nothing); and the prover sends a fingerprint exactly where the
verifier reads one (`readsUnsent` against `lineariseColsE`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Rel.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-- A monomial `linearise` keeps whole: zero, or of degree at most two on the table's columns, not both unsent. -/
def monoExact (pattern : Array Bool) (width : Nat) (mc : List Nat × E) : Bool :=
  mc.2 == 0 || (mc.1.length ≤ 2 && mc.1.all (· < width) &&
    !(mc.1.length == 2 && !pattern.getD (mc.1.getD 0 0) false && !pattern.getD (mc.1.getD 1 0) false))

/-- A tuple `linearise` keeps whole: at most sixteen forms, every monomial `monoExact`. -/
def tupleExact (pattern : Array Bool) (width : Nat) (tuple : List Form) : Bool :=
  tuple.length ≤ 16 && tuple.all fun f ↦ f.terms.all (monoExact pattern width)

/-- **A table's flushes as the readings need.** -/
def tableAgrees (t : Spec.KeccakVm.Table) : Bool :=
  sentMarks t == sentPatternE t && (sentColumns t).all (· < t.width) &&
    (t.flushes.pull.zip t.flushes.push).all fun (pulled, pushed) ↦
      tupleExact (sentPatternE t) t.width pulled && tupleExact (sentPatternE t) t.width pushed &&
        (readsUnsent pulled (sentMarks t) == !(lineariseColsE pulled 16 (sentPatternE t)).isEmpty) &&
        (readsUnsent (flushDifference pushed pulled) (sentMarks t) ==
          !(lineariseColsE (flushDifference pushed pulled) 16 (sentPatternE t)).isEmpty)

/-- **The six tables' flushes as the readings need**: an evaluated check. -/
def flushesAgree : Bool := Spec.KeccakVm.tables.all tableAgrees

end Pi1.Complete.Core.Rel.Values

end
