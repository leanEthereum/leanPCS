module

public import Recursion.Complete.Defs
public import Recursion.Complete.ProverNatural
public import Recursion.Complete.Trace
public import Recursion.Complete.Post
public import Recursion.Complete.Accept
public import Recursion.Complete.Zero
public import Recursion.Complete.End

/-!
# The recursion's completeness (WP-RC)

`Defs`: what the recursion's completeness takes (`Pi1Honest`, `Deployed`) and its statement at a bound
(`CompletenessWith`). `ProverNatural`: π2's honest prover through a monad morphism. `Trace`: the experiment traced
(`expT_eq`). `Post`: channel runs' results. `Accept`: the honest frame accepted at any permutation off a degenerate
`α` (`honest_accepts`). `Zero`: never rejected for no reason (`zero`). `End`: `completeness_of_needs`,
`completeness_of` (`Security.Recursion.Completeness .values`, given the honest run's bound `Needs`).
-/
