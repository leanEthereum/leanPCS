module

public import Chain.Target
public import Pi2.Complete.Iface

/-!
# π2's completeness at a target

This file generalizes `Pi2.Complete.Iface` to a target.
-/

open LeanPCS

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2 Pi2.Sound Pi2.Complete

/-- The witness at a target (`Pi2.Complete.WitnessFacts`). At every first-setup root, whenever the graph accepts a
32-byte public input and a stream with claims `claims`, the plan's witness holds π2's relation with the reads'
scalars and with every public term, its reads are the claims' hashes, the contract encodes no claim, and `σ` stays in
`2 ^ extBasis`. -/
def WitnessFacts (T : Target) : Prop :=
  ∀ (s : Spec.LeanPcs.Commitment) (publicInput stream : Bytes) (claims : List Bytes), publicInput.length = 32 →
    (T.graph s).run (T.iv s) publicInput stream = some claims →
    let plan := T.planAt s
    let w := plan.witness (plan.words publicInput stream)
    plan.layout.calls = [] ∧ plan.reads w = (claims.map Frame.claimHash).flatten ∧
      Holds (adapt plan.layout) w (scalarsOf (VerifierSpec.of (adapt plan.layout)) publicInput (plan.reads w)) ∧
      SatAll (adapt plan.layout) (fun i ↦ (adapt plan.layout).sigma.getD i 0)
        (scalarsOf (VerifierSpec.of (adapt plan.layout)) publicInput (plan.reads w))
        (wPoly (adapt plan.layout).logN w) ∧
      ∀ i < 2 ^ (adapt plan.layout).logN, (adapt plan.layout).sigma.getD i 0 < 2 ^ extBasis

end Chain.Complete

end
