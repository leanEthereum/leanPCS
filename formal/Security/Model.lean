module

public import Security.Probability

/-!
# Additions to the random-permutation model

The query cost of a computation before its continuation, and coins asked in the model.
-/

@[expose] public section

namespace Rpm

namespace Free

variable {Q : Type} {A : Q → Type} {α : Type}

/-- **A computation's query cost before its continuation**: on every path the queries cost at most
`budget`, and the value `a` it returns with `rest` of the budget left satisfies `next a rest`. It
charges a computation that returns another computation, to be run after it, with that one's
queries too. -/
def QueryCostWithin (cost : Q → Nat) : Free Q A α → Nat → (α → Nat → Prop) → Prop
  | pure a, budget, next => next a budget
  | query q k, budget, next =>
    cost q ≤ budget ∧ ∀ r, QueryCostWithin cost (k r) (budget - cost q) next

end Free

/-- **Coins flipped in the model**: a computation of coins (`Coins`) asked as coin queries. -/
def liftCoins {α : Type} (c : Coins α) : Comp α :=
  c.interp fun n ↦ Free.ask (Query.coin n)

end Rpm
