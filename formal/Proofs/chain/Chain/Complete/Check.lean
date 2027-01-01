module

public import Chain.Target
public import Pi2.Eval.Complete.Witness.Check
public import Chain.Eval.Check

/-!
# The evaluated check at a target

This file generalizes `Pi2.Eval.Complete.Witness.Check` to a target.
-/

open LeanPCS

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2 Pi2.Circuit Pi2.Complete

/-- The evaluated check of a target at a first-setup root (`Pi2.Complete.witnessCheck`). It is soundness's check
`Target.setupCheck` and the plan's check `Pi2.Complete.planCheck`. -/
def witnessCheck (T : Target) (s : Spec.LeanPcs.Commitment) : Bool :=
  T.setupCheck s &&
    planCheck (T.planAt s) (runFlow T.fold.rows (T.graph s) (T.iv s)) (runTrace T.fold.rows (T.graph s) (T.iv s))
      (T.graph s)

/-- The check at a root is the evaluated check on the target's graph and IV there. -/
theorem witnessCheck_eq (T : Target) (s : Spec.LeanPcs.Commitment) :
    witnessCheck T s = Chain.Eval.witnessCheckAt T.fold (T.graph s) (T.iv s) := rfl

/-- The check reads the target's fold, recorded graph and IV, and no word of the first table. -/
theorem witnessCheck_congr {T T' : Target} (hf : T.fold = T'.fold) (hg : T.graph = T'.graph) (hi : T.iv = T'.iv)
    (s : Spec.LeanPcs.Commitment) : witnessCheck T s = witnessCheck T' s := by
  obtain ⟨⟩ := T
  obtain ⟨⟩ := T'
  subst hf hg hi
  rfl

end Chain.Complete

end
