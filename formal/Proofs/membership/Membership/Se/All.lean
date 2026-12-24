module

public import Membership.Se.Ideal
public import Membership.Se.Holds

/-!
# Membership v5d's simulation-extractability

* `Ideal.lean`: knowledge soundness in the simulator's world (`idealExperiment_le`);
* `Step.lean`, `Extend.lean`: a call of membership's simulator as a draw, then the bookkeeping of its answer; a run of
  the game extends its state;
* `Taint.lean`: the public part of the simulator's state, without what simulated proofs programmed;
* `Setup.lean`: the setup run again in the simulator's world;
* `Reduction.lean`: the reduction to knowledge soundness in the simulator's world (`reduction`), and its calls;
* `Main.lean`: the two experiments coupled (`se_le_ideal`);
* `Holds.lean`: **`simExtractable_holds`**.
-/
