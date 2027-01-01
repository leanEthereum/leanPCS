module

public import Pi2.Eval.Sound.Checks
public import Pi2.Eval.Complete.Witness.Check

/-!
# The evaluated check on a recorded graph

`witnessCheckAt fold graph iv` is π2's evaluated check of a fold on a recorded graph and its IV. At a target's root it
is the target's check (`Chain.Complete.witnessCheck_eq`). The module imports no proof, so a runner compiles it.
-/

open LeanPCS

@[expose] public section

namespace Chain.Eval

open Spec Spec.Pi2 Pi2.Circuit

/-- π2's evaluated check of a fold on a recorded graph and its IV: the compiled circuit and its layout, the block fold's
condition, and the honest witness plan's check. -/
def witnessCheckAt (fold : Fold) (graph : Spec.Record.Graph) (iv : Bytes) : Bool :=
  acceptsCheck fold.rows graph iv &&
    Pi2.Sound.layoutCheck fold graph (compileLayout fold.rows graph iv) (runFlow fold.rows graph iv)
      (runTrace fold.rows graph iv) &&
    Pi2.Sound.blockCheck fold (adapt (compileLayout fold.rows graph iv)) &&
    Pi2.Complete.planCheck (planOf fold.rows graph iv) (runFlow fold.rows graph iv) (runTrace fold.rows graph iv) graph

end Chain.Eval

end
