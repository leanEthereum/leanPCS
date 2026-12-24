-- New here: the batch's target from the relations (WP-π1c, core fork D3).
module

public import Pi1.Complete.Core.Batch.Inner.Sum
public import Pi1.Complete.Core.Batch.Inner.Rels
public import Pi1.Complete.Core.Batch.Inner.Mle
public import Pi1.Complete.Core.Batch.Inner.Term
public import Pi1.Complete.Core.Batch.Inner.Finish
public import Pi1.Complete.Core.Batch.Inner.Compose
public import Pi1.Complete.Core.Batch.Inner.Slot

/-!
# The batch's target from the relations

* `Inner/Sum.lean`: **`htarget_of_inner`**: the batch's target is the prover's sum of products when each combined
  claim's weight summed against its stack is its value (`InnerHolds`).
-/
