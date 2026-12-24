-- New here: the end of π1-rec4's verifier on the honest proof (WP-π1c, core fork D).
module

public import Pi1.Complete.Core.Batch.Split
public import Pi1.Complete.Core.Batch.End
public import Pi1.Complete.Core.Batch.Cube
public import Pi1.Complete.Core.Batch.Inner
public import Pi1.Complete.Core.Batch.Weights
public import Pi1.Complete.Core.Batch.Good

/-!
# π1's completeness: the verifier's end on the honest proof

From the combined claims to the openings:

* `Batch/Split.lean`: `reduce` is the prover's `reduceCombined` followed by the batch (`reduce_eq`): the prover's
  `combinedOn` runs the verifier's own prefix.
* `Batch/Reads.lean`: the verifier's reads of scalars and narrow draws on the written stream (`R`).
* `Batch/Pair.lean`, `Batch/Tables.lean`: a pair round's algebra; the prover's tables as the folds of a sum of
  products (`TabsAt`), a pair round's polynomial `P.T` at the pair point (`pairPolynomial_roundG`).
* `Batch/Rounds.lean`: every round, prover and verifier (`pairs_sync`, `rounds_sync`).
* `Batch/Prove.lean`: **`batch_sync`**: `batchProve` writes what the verifier's `batch` reads, given the target is
  the sum of products (the claims' values hold of the weights and stacks).
* `Batch/Cube.lean`: the prover's eq tables and table additions entry by entry (`eqTable_getD`, `addScaledAt_getD`),
  toward `WeightsOnCube`.
* `Batch/End.lean`: **`batchEnd_honest`**: the batch's terminal is zero and its openings are the stacks' multilinear
  extensions at the point, given the weight tables are the weights on the cube (`WeightsOnCube`).
-/
