module

public import Pi2.Sound.Trace
public import Pi2.Sound.Algebra
public import Pi2.Sound.Chan
public import Pi2.Sound.Chals
public import Pi2.Sound.View
public import Pi2.Sound.Frame
public import Pi2.Sound.Core
public import Pi2.Sound.Bound
public import Pi2.Sound.Claims
public import Pi2.Sound.PcsSplit
public import Pi2.Sound.Openings
public import Pi2.Sound.End
public import Pi2.Sound.NeedsSetup
public import Pi2.Sound.Bad
public import Pi2.Sound.Rel
public import Pi2.Sound.Table
public import Pi2.Sound.Slots
public import Pi2.Sound.Good
public import Pi2.Sound.S32
public import Pi2.Sound.Holds
public import Pi2.Sound.Cells
public import Pi2.Sound.CommitRun
public import Pi2.Sound.CommitFacts
public import Pi2.Sound.ChainDefs
public import Pi2.Sound.ChainGame
public import Pi2.Sound.ChainRounds
public import Pi2.Sound.ChainMain
public import Pi2.Sound.ChainEnd
public import Pi2.Sound.CircuitSetup
public import Pi2.Sound.Circuit.Check
public import Pi2.Sound.Circuit.Pairs
public import Pi2.Sound.Circuit.PortLimbs
public import Pi2.Sound.Circuit.Public
public import Pi2.Sound.Circuit.Stream
public import Pi2.Sound.CircuitSound
public import Pi2.Sound.Checks

/-!
# π2's soundness in the recursion

* `Trace`: the recursion's experiment traced, and the event π2's soundness bounds (`Pi2Fails`, `Pi2Sound`).
* The games: `Chan`, `Chals` (the verifier as a chain of hashes, then arithmetic), `View`, `Frame`, `Core`
  (`PcsBreak`, `ChainHit`, `good_of`), `Claims`, `PcsSplit`, `Openings` (leanPCS's extraction of the openings),
  `Bound`, `End` (`pi2Sound_of` from `Algebra` and `Needs`), `NeedsSetup` (`Needs.setup` proved: `needs_setup`,
  `needs_of`). The interface: `Algebra`.
* The chain's bound (`Needs.chain`, `NeedsChain`): `CommitRun`, `CommitFacts` (π1's honest setup commitment read off
  the hash answers, and its own out-of-domain Keccak-256 evaluations), `ChainDefs` (the bad answers, `allBad2`),
  `ChainGame` (the event before the openings, the cut experiment's record), `ChainRounds` (each round's bad set, its
  count, the lists), `ChainMain` (`chainHitV_bad`), `ChainEnd` (`needsChain`).
* The algebra: `Bad`, `Rel` (the rounds of `α` then `γ`), `Table`, `Slots` (the committed words as the verifier's
  polynomials), `Good`, `S32` (each fold's chain to the relation), `Cells` (where W holds π1's stream), `Holds`
  (`algebra_holds` from `Checks`).
* `CircuitSetup`: the setup's words (`Spec.Pi2.setupWords`) take `σ`'s points on `V_m`.
* The checks: `Circuit.Check` (the layout's evaluable checks), `Circuit.Pairs` (the PIOP's pushes are the layout's),
  `Circuit.PortLimbs`, `Circuit.Public` (the ports' limbs are the public input and the claim hashes),
  `Circuit.Stream` (π2's witness holds π1's stream at its cells), `CircuitSound` (the circuit part, `circuit_sound`),
  `Checks` (`Checks` from the evaluated check at every setup commitment: `checks_of`).
-/
