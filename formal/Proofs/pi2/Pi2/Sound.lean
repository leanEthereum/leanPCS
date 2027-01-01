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

/-!
# π2's soundness: the parts a target's soundness uses

* `Trace`: what a traced frame check reads, the block's verdict and a traced outcome.
* The games' parts: `Chan`, `Chals` (the verifier as a chain of hashes, then arithmetic), `View`, `Frame`, `Core` (the
  view, `badHit`), `Claims`, `PcsSplit`, `Openings` (the records and the calls), `Bound`, `End` (the bound, term by
  term), `NeedsSetup` (the setup's parts). The interface: `Algebra`.
* The chain's parts: `CommitRun`, `CommitFacts` (an honest setup commitment read off the hash answers, and its own
  chain evaluations), `ChainDefs` (the rounds, `roundBad`), `ChainGame` (the verifier's calls recorded),
  `ChainRounds` (each round's bad set, its count, the lists), `ChainMain` (the steps off the bad answers), `ChainEnd`
  (the counts and the arithmetic).
* The algebra: `Bad`, `Rel` (the rounds of `α` then `γ`), `Table`, `Slots` (the committed words as the verifier's
  polynomials), `Good`, `S32` (each fold's chain to the relation), `Cells` (where W holds the inner proof's stream).
* `CircuitSetup`: the setup's words (`Spec.Pi2.setupWords`) take `σ`'s points on `V_m`.
* The checks: `Circuit.Check` (the layout's evaluable checks), `Circuit.Pairs` (the PIOP's pushes are the layout's),
  `Circuit.PortLimbs`, `Circuit.Public` (the ports' limbs are the public input and the claim hashes),
  `Circuit.Stream` (π2's witness holds the inner proof's stream at its cells), `CircuitSound` (the circuit part,
  `circuit_sound`).
-/
