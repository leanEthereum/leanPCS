-- New here: the batch's target from the relations (WP-π1c, core fork D3).
module

public import Pi1.Complete.Core.Batch.Inner.Sum
public import Pi1.Complete.Core.Batch.Inner.Rels
public import Pi1.Complete.Core.Batch.Inner.Mle
public import Pi1.Complete.Core.Batch.Inner.Term
public import Pi1.Complete.Core.Batch.Inner.Finish
public import Pi1.Complete.Core.Batch.Inner.Compose
public import Pi1.Complete.Core.Batch.Inner.Slot
public import Pi1.Complete.Core.Batch.Inner.End
public import Pi1.Complete.Core.Batch.Inner.Layout

/-!
# The batch's target from the relations, and the verifier's end

* `Inner/Sum.lean`: **`htarget_of_inner`**: the batch's target is the prover's sum of products when each combined
  claim's weight summed against its stack is its value (`InnerHolds`), the weight tables being the weights on the cube
  (`WeightsOnCube`).
* `Inner/Rels.lean`: **`inner_of_relDiffs`**: a combined claim's inner product holds when its relations' differences
  vanish (π1s3's `comm_start`); `relDiff_zero_of`.
* `Inner/Mle.lean`: `mleB` (the Rust's `eval_k`) is the table's fold, `Σ_u eq(w, u) b_u` (`mleB_eq_sum`).
* `Inner/Term.lean`: **`termInner_column`**: a column term's weight against the stack is the column's value at its
  twisted point (`Core.columnAt`), for aligned blocks (`ColBlocks`).
* `Inner/Layout.lean`: **`colBlocks_new`**: every column listed once in `StackLayout.new`'s columns is aligned
  blocks (`ColBlocks`).
* `Inner/Slot.lean`: **`termInner_slot`**, `termReads_slot`: a `q_flock` slot term's, the slot's multilinear extension
  (`Core.slotAt`).
* `Inner/Compose.lean`: **`inner_of_reads`**, **`inner_of_combined`**: a combined claim holds when every relation is
  read (`RelReads`: Flock's ring-switch relation with its claim `RingInnerHolds`, or a relation that holds,
  `Core.RelationHolds`, whose terms read their values, `TermReads`; `termReads_column`).
* `Inner/Finish.lean`, `Inner/End.lean`: **`finish_honest`**, **`finish_of_reads`**: the verifier's end (`finish`,
  `reduce_eq`) on the honest proof returns the openings of the stacks' multilinear extensions (`honestOpenings`), the
  batch's terminal zero.
-/
