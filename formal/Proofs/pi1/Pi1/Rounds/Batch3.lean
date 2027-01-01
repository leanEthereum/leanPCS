-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Pairs
public import Pi1.Rounds.Piop3

@[expose] public section

/-!
# π1-rec3's batch, round by round: the `PairBatch` instance

**`pairBatchRec3 np`**: the paired batching sumcheck of π1-rec3 (`np` pair rounds at `β_1 = cantorBeta1`, then one
plain round, each challenge the hash's) as `Piop3.lean`'s `PairBatch np`: its state `BatchState3 cantorBeta1`
(`Pairs.lean`), a pair round's error `8 / |E|` (degree `8`), the last plain round's `2 / |E|`.
-/

namespace Pi1.Rounds

open LeanVM.Parameters
open scoped ENNReal

/-- **π1-rec3's batch** as the PIOP's `PairBatch`. -/
noncomputable def pairBatchRec3 (np : ℕ) : PairBatch np where
  St := BatchState3 cantorBeta1
  St_nil := batchState3_nil cantorBeta1
  errPair := ((8 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)
  errLast := ((2 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)
  step := fun P tg rs m hv hr => batchState3_step_rec3 P np tg rs m hv hr

end Pi1.Rounds

end
