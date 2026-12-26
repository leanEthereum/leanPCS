module

public import Membership.Zk.Compose.Real.Unif
public import Membership.Zk.Compose.Real.BadHit
public import Membership.Zk.Compose.Real.Hides
public import Membership.Zk.Compose.Real.BadCost
public import Membership.Zk.Compose.Real.Assembly
public import Membership.Zk.Compose.Real.FirstAttempt
public import Membership.Zk.Compose.Real.Stops
public import Membership.Zk.Compose.Real.ChalAfter
public import Membership.Zk.Compose.Real.FlagsW1T1Sn
public import Membership.Zk.Compose.Real.FlagsStops
public import Membership.Zk.Compose.Real.GapArith

/-!
# Membership v5f's zero knowledge: the first step

* `Honest.lean`: the deployed prover with leanPCS's tree hash a call (`proveCellsH`).
* `Transfer.lean`: the transfer of leanPCS's hash for any game of the transfer's oracles (`transferZ`).
* `Masked.lean`: `hybW1`'s prover in any monad (`maskedProverWith`; `realGameE_envWWith`).
* `Close.lean`: `RealClosePre` from the deployed prover's step in the random-permutation model (`DeployedClose`) and
  the masked prover's calls (`MaskedCost`): `realClosePre_of`.
* `Cost.lean`: the masked prover's calls, `maskedCost_holds`.
* `Deployed.lean`: `DeployedClose` from a coupling at every fixed permutation (`DeployedCoupled`) and the deployed
  prover's degenerate runs (`DeployedBad`): `deployedClose_of`, `realClosePre_of_parts`.
* `Pieces.lean`: the masked commitment and opening are the deployed ones off the degenerate runs, at a function
  (`maskedCommitH_first`, `zkProveStopH_eq_proveH`).
* `Report.lean`: the reporting prover's proof is the deployed prover's at every fixed permutation; `RealClosePre` from
  the provers' coupling (`ProverCoupling`) and the bad runs (`DeployedBad`): `realClosePre_of_provers`.
* `Coins.lean`: the model's coins at a fixed permutation; the deployed and masked provers' tables of `W` and `T`
  coupled equal (`wTables_coupled`, `tTables_coupled`).
* `Pure.lean`: the provers' pieces at functions for the oracles, as values; the mask draws at a fixed permutation.
* `Couple.lean`: the deployed prover has the law of its form on uniform tables (`deployedF_relTriple_unif`);
  `RealClosePre` from that form's coupling with the masked prover (`UnifCoupling`) and the bad runs
  (`DeployedBad`): `realClosePre_of_unif`.
* `Points.lean`: the layouts' points of the data points are the deployed prover's (`wPoint_eq`, `tPoint_eq`);
  `toWords` read back (`toWords_toArray_of_size`, in `Coupling/Deployed.lean`).
* `Hides.lean`: the verifier's claim points hide the data off a small set of challenges (`hides_of_claimsAt`,
  `sNear`, `card_sNear_le`).
* `Unif.lean`: `UnifCoupling` holds (`unifCoupling_holds`), so `RealClosePre` follows from `DeployedBad`
  (`realClosePre_of_bad`).
* `BadCost.lean`: the reporting prover's calls, at most `2^33` for a well-formed statement (`deployedF_cost`), and
  its game's (`deployedGameF_cost`).
* `BadHit.lean`: the chain's challenges as SHAKE256-320 answers of the transcript and the out-of-domain coordinates
  as Keccak-256 ones (`sRun_bad`, `always_recorded_oodBad`, `always_recorded_verifyWith_some`); `T`'s data missing
  only at `alphaBad` (`tData_none_mem`, `TDataOnlyBad`).

The reported runs, each charged once (`DeployedBad`):

* `Causes.lean`: the reporting prover with its second report set apart, `α ∈ alphaBad` or `t = 1`
  (`proveCellsHFG2`, `deployedGameF2`).
* `BadAt.lean`: the second report by a union over the game's calls (`atBad_le`, `atError`: `2^-168` a call).
* `Flags.lean`: the masked prover's run with its flags (`maskedFl`, `KFlags`): a first attempt refused (`W`, `T`),
  `s ∈ sNear`, a stopped opening at a hiding point (`W`, `T`).
* `Couple2.lean`: at a fixed permutation every other report raises a flag (`tail_flags`, `unifFlags_at`).
* `FlagGame.lean`: the flags' game in the model and in the transfer's oracles, its calls, its transfer
  (`flGame_transfer`).
* `FirstAttempt.lean`: an honest masked commitment's first attempt is refused rarely, in the random-oracle model
  (`realFirst_le`).
* `ChalAfter.lean`: a chain challenge right after an honest commitment (`chalEnv`, `romChal_le`).
* `Stops.lean`: the refusals of an environment that counts them, with the honest tree (`romFalse_le`,
  `romFalse_le_t`).
* `FlagsW1T1Sn.lean`, `FlagsStops.lean`: the five flags bounded (`flag_w1_le`, `flag_t1_le`, `flag_sn_le`,
  `flag_ws_le`, `flag_ts_le`).
* `GapArith.lean`: their sum within `gapError` (`gapSum_le`).
* `BadAssembly.lean`: `DeployedBad` from the flags' coupling (`deployedBad_of_unif`).
* `Assembly.lean`: `deployedBad_holds` and the first step, `realClosePre_holds`, given `wiringCheck`.
-/
