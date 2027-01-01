module

public import Pi2.Eval.Circuit.Flow

/-!
# `Pi2.Circuit.Rows`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Rows` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Rows`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Pi2 Lay

/-- The roles of the row holding position `q`: its region's, none in no block. -/
def rowRoles (c : Layout.Circuit) (q : Nat) : List Layout.Formula :=
  match regionAt c (q / width c) with
  | none => []
  | some r => (c.regions.getD r default).roles

end Pi2.Circuit

end
