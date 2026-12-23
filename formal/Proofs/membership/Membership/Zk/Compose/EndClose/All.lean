module

public import Membership.Zk.Compose.EndClose.Verifier

/-!
# Membership v5d's zero knowledge: the last step (WP-ZK4)

* `Flat.lean`: `hybT2` and the ideal world written flat (`gameA`, `gameB`, `gameLate`; `hybT2_pr`, `ideal_pr`); the
  simulator reveals from columns with no cell (`blankColumns`).
* `Hops.lean`: `gameA` to `gameB` until the run is not good (`gameA_le`, `gameB_le`), `gameB` to `gameLate` with the
  witness's cells (`gameB_pr`, the padding draw commuted).
* `Padding.lean`: the padding rows hide the witness's columns (`gameLate_le`, `badX_le`).
* `Close.lean`: `EndClose` from one statement on the honest run of `hybT2` (`endClose_of_run`, `HonestRun`: the run is
  good, `RunGoodS`, but rarely).
* `Algebra.lean`: on the honest run, the claims claim the data's values, read through `W`'s and `T`'s layouts
  (`claims_good`, from `Completeness`'s algebra, given the evaluated `wiringCheck`).
* `Run.lean`: `HonestRun` from the challenges' statement (`honestRun_of`, `HonestChallenges`: `α ∉ alphaBad`, `s ∉ K`,
  the verifier's claims at the prover's challenges, but rarely); `endClose_of_challenges`.
* `Verifier.lean`: the verifier recomputes the prover's challenges (`verifier_agrees`: runs with no inverse call keep
  the simulator's forward calls, `fwd_edgesLe`, `lazyCommit_fwd`); `HonestChallenges` from `HonestAccepts` (the honest
  run is accepted, `α ∉ alphaBad`, `s ∉ K`, but rarely not); **`endClose_of_accepts`**,
  `zeroKnowledge_both_of_accepts`.
-/
