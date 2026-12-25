-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Piop
public import Pi1.Rounds.FlockInterface
public import Pi1.Rounds.RecStatement

@[expose] public section

/-!
# π1-rec3's batch rounds, abstractly

`PairBatch np`: a state on the records of the batching sumcheck's `np` pair rounds (`8` scalars each, one narrow
challenge) and its last plain round (`c0, c2`, one narrow challenge), the claim being the partial sum at the point
so far; at the start the target being the sum; each round's error (`errPair` for a pair, `errLast` for the plain
round). `pairBatchRec3` (`Pi1.Rounds.Batch3`) instantiates it (`8 · 2^32 / |E|`, `2 · 2^32 / |E|`: narrow challenges,
a pair's polynomial of degree `8`).
-/

namespace Pi1.Rounds

open LeanVM.Parameters Pi1.Rounds Finset
open scoped ENNReal

/-! ## The batch's rounds, abstractly -/

/-- **The batching sumcheck at π1-rec3, round by round**: on a sum of products `P` over `2 np + 1` variables and its
claimed sum `tg`, a state on the rounds' records (each round's scalars and its challenges); before any round the
claim is the sum; a pair round errs with probability at most `errPair`, the last plain round `errLast`. -/
structure PairBatch (np : ℕ) where
  St : ProdSum → E → List (List E × List E) → Prop
  St_nil : ∀ P tg, St P tg [] ↔ tg = P.T []
  errPair : ℝ≥0∞
  errLast : ℝ≥0∞
  step : ∀ (P : ProdSum) (tg : E) (rs : List (List E × List E)) (m : List E), P.vars = 2 * np + 1 →
    rs.length ≤ np → Pr{let c ← Pi1.Rounds.draws E 1}[¬ St P tg rs ∧ St P tg (rs ++ [(m, c)])] ≤
      if rs.length < np then errPair else errLast

end Pi1.Rounds

end
