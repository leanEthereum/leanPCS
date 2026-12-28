module

public import Membership.Zk.Compose.EndClose.Final

/-!
# Membership's zero knowledge: the last step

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
* `SimOk.lean`: the indifferentiability simulator's bookkeeping holds on every run (`SimOk`, its paths `ChainsOk`);
  distinct inputs are asked at distinct points (`simKey_injective`).
* `Shake.lean`: the chain's hash over the simulator: its challenge (`shakeCoord`), its calls, one block from a new input
  (`chainOneCall_le`), a message free in `H` (`HFreeAt`, `hFreeAt_step`), two blocks from a new first input
  (`chainTwoCalls_le`).
* `PlantRoot.lean`: a planted tree's root is a fresh answer of `H` (`plantRun_root_le`, `runS_lazyCommit`).
* `FreshS.lean`: a challenge drawn after a Merkle-lazy commitment is a uniform coordinate but rarely
  (`commit_readyG_le`, `prEvent_chal_le`, `commitBoundF`).
* `FreshSRun.lean`: `s` on the honest run (`commit_chal_le`, `pr_preA_s_le`); **`freshS`**, `FreshS` proved.
* `Label.lean`: a chain hash run after a family of new inputs keeps it new but rarely (`absorb_readyF_pre`),
  and `α`'s challenge after the label's hash is a uniform coordinate (`alpha_chal_le`).
* `AlphaCommit.lean`: `W`'s commitment plants a root whose challenge inputs are new and avoid the label's inputs the
  edges answer (`commit_readyG_le`, `commit_alpha_le`).
* `AlphaRun.lean`: `α` on the honest run (`pr_preA_alpha_le`); **`alphaFresh`**, `AlphaFresh` proved.
* `TChal.lean`: a challenge of two blocks after a fresh answer: its first input new and its message free but rarely
  (`prEvent_tGood_le`).
* `VerifierRun.lean`: the verifier recomputes `α` and `s` (`rerun`), then `t` (with `r`, one wide step) after `s`'s
  answer (`pr_verify_le`, `pr_sRest_le`, `pr_tRest_le`, `pr_preA_t_le`); **`verifierAccepts`**, `VerifierAccepts`
  proved.
* `Final.lean`: `s` degenerate at `α` but rarely (`pr_preA_sBad_le`); `HonestAccepts` (`honestAccepts_of`,
  **`honestAccepts`**); **`endClose`** and **`zeroKnowledge_both`**, given the evaluated `wiringCheck`.
-/
