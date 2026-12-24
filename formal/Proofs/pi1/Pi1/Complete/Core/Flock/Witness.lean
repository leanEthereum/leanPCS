-- New here: the Keccak-f blocks of `q_flock` are witnesses of their rows.
module

public import Pi1.Complete.Core.Flock.Witness.Main

/-!
# The block witness

`Pi1.Complete.FlockWitness.blockWitness_holds : BlockWitness`: for every trace, `A₀ z ∧ B₀ z = z` at every word of
`q_flock`'s lanes `z` (`abWords`, `derive_ab`), the zerocheck's rows holding on the honest witness. The folds of writes
(`Fold`), one block's `A₀`, `B₀` (`AB`) and witness (`Block`) read word by word, the blocks assembled (`Main`).
-/
