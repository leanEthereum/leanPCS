module

public import Recursion.Complete.Defs
public import Recursion.Complete.ProverNatural
public import Recursion.Complete.Trace
public import Recursion.Complete.Post
public import Recursion.Complete.Accept
public import Recursion.Complete.Zero
public import Recursion.Complete.End
public import Recursion.Complete.Needs.Bound
public import Recursion.Complete.Needs.ChainProb
public import Recursion.Complete.Needs.End
public import Recursion.Complete.Needs.ChainBlockProb
public import Recursion.Complete.Needs.ChainNeeds
public import Recursion.Complete.Main

/-!
# The recursion's completeness

One proof for both folds. `Defs`: what the recursion's completeness takes (`Pi1Honest`, proved:
`Pi1Honest.pi1Honest`; `Deployed`; the algebra's claims `AlgebraClaims`; `WitnessNonzero`) and its statement at a bound
(`CompletenessWith`). `ProverNatural`: π2's honest prover through a monad morphism. `Trace`: the experiment traced
(`expT_eq`). `Post`: channel runs' results. `Accept`: the honest frame accepted at any permutation off a degenerate
`α` (`honest_accepts`). `Zero`: never rejected for no reason (`zero`). `End`: `completeness_of_needs` (the
completeness at a bound, given the honest run's bound `Needs`). `Needs.Stream`: π2's honest stream staged at its
commitments (`streamWith_eq`). `Needs.Staged`: the experiment with its stops named (`expN`, `expT_eq_expN`).
`Needs.Bound`: `Needs` at `proposedBound` (membership's form) from the bounds of π2's refused openings (`OpenNeeds`),
the chain's degenerate challenges (`ChainNeeds`) and the stops that never happen (`NeverNeeds`): `needs_of`,
`completeness_with`. `Needs.Never`, `Needs.Open` (with `PcsUse.Opening`, an opening whose shape the run chooses, and
`Needs.Cost`), `Needs.End`: two bounds and the calls proved (`neverNeeds`, `openNeeds`, `costN`). `Needs.ChainNeeds`:
the chain's bound (`chainNeeds`) from a fold's `ChainFold` (`Needs.ChainProb`): D8t's (`chainValues`; its hits
`Needs.ChainBad`, `ChainHit`, `ChainCore`, `ChainV`, `ChainRuns`) and the block fold's (`Needs.ChainBlockProb`,
`chainBlock`; the witness read back under `W`'s root, `Needs.WordsUnique`, `Needs.TreeKnown`, `Needs.ChainBlockBad`;
the degenerate `t` and `x` as hits, `Needs.ChainBlockCore`, `ChainBlockHit`, `ChainBlockV`, `ChainBlockRuns`).
`Main`: `completeness`.
-/
