module

public import Membership.Zk.Compose.EndClose.Final
public import Membership.Zk.Compose.EndClose.VerifierRun


/-!
# Membership v5d's zero knowledge: the last step (WP-ZK4)

* `Flat.lean`: `hybT2` and the ideal world written flat (`gameA`, `gameB`, `gameLate`; `hybT2_pr`, `ideal_pr`); the
  simulator reveals from columns with no cell (`blankColumns`).
* `Hops.lean`: `gameA` to `gameB` until the run is not good (`gameA_le`, `gameB_le`), `gameB` to `gameLate` with the
  witness's cells (`gameB_pr`, the padding draw commuted).
* `Padding.lean`: the padding rows hide the witness's columns (`gameLate_le`, `badX_le`).
* `Close.lean`: `EndClose` from two statements on the honest run of `hybT2` (`endClose_of`: `HonestRunGood`, the run
  is good, `RunGood`, and `FreshS`, `s ∉ K`, each but rarely).
* `Algebra.lean`: on the honest run, the claims claim the data's values, read through `W`'s and `T`'s layouts
  (`claims_good`, from `Completeness`'s algebra, given the evaluated `wiringCheck`).
* `Run.lean`: `HonestRunGood` from the challenges' statement (`honestRunGood_of_challenges`, `HonestChallenges`:
  `α ∉ alphaBad`, the verifier's claims at the prover's challenges, but rarely).
* `Verifier.lean`: the verifier recomputes the prover's challenges (`verifier_agrees`: runs with no inverse call keep
  the simulator's forward calls, `fwd_edgesLe`, `lazyCommit_fwd`); `HonestChallenges` from `HonestAccepts` (the honest
  run is accepted, `α ∉ alphaBad`, but rarely not).
* `FreshS.lean`: a challenge drawn after a Merkle-lazy commitment of two attempts is a uniform coordinate but rarely
  (`commit_chal_le`, `commitBoundF`).
* `FreshSRun.lean`: `s` on the honest run (`pr_preA_s_le`); **`freshS`**, `FreshS` proved.
* `Final.lean`: `endClose_of_good`, `endClose_of_accepts`; `s` degenerate at `α` but rarely (`pr_preA_sBad_le`);
  `HonestAccepts` from `AlphaFresh` and `VerifierAccepts` (`honestAccepts_of`); **`endClose_of_fresh`**,
  `zeroKnowledge_both_of_fresh`.
-/
