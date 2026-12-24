-- New here: Flock's completeness on the honest prover.
module

public import Pi1.Complete.Core.Flock.Rounds
public import Pi1.Complete.Core.Flock.Main
public import Pi1.Complete.Core.Flock.Complete
public import Pi1.Complete.Core.Flock.End
public import Pi1.Complete.Core.Flock.Term
public import Pi1.Complete.Core.Flock.Witness
public import Pi1.Complete.Core.Flock.Lin
public import Pi1.Complete.Core.Flock.Skip
public import Pi1.Complete.Core.Flock.Witness.Holds
public import Pi1.Complete.Core.Flock.Rows

/-!
# Flock's completeness on the honest prover

The verifier's Flock (`Spec.Pi1.verifyWalked`) on the stream the honest prover (`Spec.Pi1.Prover.flockProve`)
writes: the run calculus (`Run`), the rounds' algebra (`Algebra`), the zerocheck's and the lincheck's rounds
synchronised (`Rounds`), the prover's phases named without Mathlib (`Defs`), and what is left stated (`Main`:
`ZcInit`, `LinInit`, `TermEq`) with the sizes and outputs the composition needs. The skip's interpolation
(`Skip`): `ZcInitHolds` from the block witness (`zcInitHolds_of`, `BlockWitness`).
-/
