-- Ported from b928045d:formal/legacy/UniSound/UniSound/Rec3/Piop3.lean: leanVM module style, imports renamed, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The round-by-round form is `UniSound.Piop`'s
-- (`formal/Compose/Compose/ListChainK.lean`'s `Piop`), for π1-rec3's rounds.
module

public import Pi1.Rounds.Piop
public import Pi1.Rounds.FlockInterface
public import Pi1.Rounds.RecStatement

@[expose] public section

/-!
# π1-rec3's PIOP, round by round: rounds, identity model, states, errors

π1-rec3's rounds as the chain sees them (`rec3Rounds`):

| round | message | challenges |
|---|---|---|
| `0` | `C1`'s root | `c` (`α = (c, c², c⁴, c⁸)`), `β`, `γ` |
| `1 … nF` | Flock's rounds (`FlockSound3.prog.rounds`: the zerocheck's squares from one challenge, the walk's zero) | Flock's |
| `nF + 1` | `C2`'s root | `t` |
| `nF + 2` | the `nV` values at `t` | `ρ`, `λ` |
| `nF + 3 … nF + 2 + np` | the batch's pair rounds, `8` scalars each | one narrow `z` each |
| `nF + 3 + np` | the batch's last plain round, `c0, c2` | one narrow challenge |

then the three stacks' values at the batch's point (the tail) and three openings.

**The batch's rounds** are given abstractly (`PairBatch np`): a state on their records (the claim is the partial
sum at the point so far), at the start the target being the sum, and each round's error (`errPair` for a pair,
`errLast` for the plain round); `UniSound.Rec3.Pairs` instantiates it (`8 · 2^32 / |E|`, `2 · 2^32 / |E|`: narrow
challenges, a pair's polynomial of degree `8`).

**The identity model** (`UniIds3`) is the main line's (`UniIds`) at π1-rec3's transcripts: round `0`'s three
challenges (`MainOK`, `mainSound` over `3` draws: the bus at `α = (c, c², c⁴, c⁸)`), Flock read through
`FlockSound3.outM` (its end and its pending claim), the batch's products **without** the pending matrices' term
(`prod`, `target`), whose start (`batch_start`) holds when the pending claim is its sum: there the main line's
`λ³` term and its claim cancel.

**The states** (`uniPre3`, `uniPost3`): as the main line's (`uniS`), and from `C2`'s round on **the pending claim is
its sum** (`PendingHolds` of `outM`, a function of Flock's transcript, which the walk's zero gives at the end):
the `ρ, λ` step needs it to start the batch without the `λ³` term.
-/

namespace UniSound

open LeanVM.Parameters UniStatement Finset
open scoped ENNReal

/-! ## The rounds -/

section Rounds

variable (Fr : List Compose.RoundSpec) (nV np : ℕ) {o : ℕ}

end Rounds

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
    rs.length ≤ np → Pr{let c ← Compose.draws E 1}[¬ St P tg rs ∧ St P tg (rs ++ [(m, c)])] ≤
      if rs.length < np then errPair else errLast

/-! ## The identity model -/

/-! ## The states -/

end UniSound

end
