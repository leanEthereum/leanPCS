-- New here: `q_flock` is a block witness (`Pi1.Complete.FlockCore.BlockWitness`), so the zerocheck's skip
-- interpolates on the honest prover.
module

public import Pi1.Complete.Core.Flock.Witness.Main
public import Pi1.Complete.Core.Flock.Skip

/-!
# `q_flock` is a block witness

**`blockWitness : BlockWitness`**: on every trace, `A₀ z ∧ B₀ z = z` word by word for `z` `q_flock`'s lanes
(`FlockWitness.blockWitness`; past its words all three read `0`, `A₀ z` and `B₀ z` having its size). Hence
**`zcInitHolds : ZcInitHolds`** (`zcInitHolds_of`).
-/

@[expose] public section

namespace Pi1.Complete.FlockCore

open Spec.Pi1.Prover Spec.Pi1.FlockBlock Pi1.Complete.FlockWitness

/-- **`q_flock` is a block witness.** -/
theorem blockWitness : BlockWitness := by
  intro trace _ w
  obtain ⟨hA, hB, -⟩ := FlockWitness.blockWitness trace
  by_cases hw : w < (lanesOf trace).size
  · exact blockWitness! trace w hw
  · change (abWords (lanesOf trace)).1[w]! &&& (abWords (lanesOf trace)).2[w]! = (lanesOf trace)[w]!
    rw [FlockWitness.getElem!_eq_getD, FlockWitness.getElem!_eq_getD, FlockWitness.getElem!_eq_getD,
      Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    exact FlockWitness.and_self' 0

/-- **The zerocheck's skip interpolates on every trace's `q_flock`.** -/
theorem zcInitHolds : ZcInitHolds := zcInitHolds_of blockWitness

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.blockWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.blockWitness

/-- info: 'Pi1.Complete.FlockCore.zcInitHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.zcInitHolds
