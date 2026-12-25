module

public import Membership.Zk.Compose.Real.Unif
public import Membership.Zk.Compose.Real.BadHit
public import Membership.Zk.Compose.Real.Hides
public import Membership.Zk.Compose.Real.Bad
public import Membership.Zk.Compose.Real.BadCost
public import Membership.Zk.Compose.Real.Assembly
public import Membership.Zk.Compose.Real.FirstAttempt
public import Membership.Zk.Compose.Real.Stops
public import Membership.Zk.Compose.Real.ChalAfter
public import Membership.Zk.Compose.Real.FlagsW1T1Sn
public import Membership.Zk.Compose.Real.FlagsStops
public import Membership.Zk.Compose.Real.GapArith

/-!
# Membership v5d's zero knowledge: the first step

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
  `toWords` read back (`toWords_toArray_of_size`).
* `Hides.lean`: the verifier's claim points hide the data off a small set of challenges (`hides_of_claimsAt`,
  `sNear`, `card_sNear_le`).
* `Unif.lean`: `UnifCoupling` holds (`unifCoupling_holds`), so `RealClosePre` follows from `DeployedBad`
  (`realClosePre_of_bad`).
* `BadCost.lean`: the reporting prover's calls, at most `2^33` for a well-formed statement (`deployedF_cost`), and
  its game's (`deployedGameF_cost`).
* `BadHit.lean`: the chain's challenges and the out-of-domain coordinates as Keccak-256 answers of the transcript
  (`kRun_bad`, `always_recorded_oodBad`, `always_recorded_verifyWith_some`); `T`'s data missing only at `alphaBad`
  (`tData_none_mem`).
* `BadRun.lean`: the reporting prover's reports are degenerate events of its transcript (`Ev`, `good_proveCellsHFG`,
  `hit_of_ev`).
* `Bad.lean`: `DeployedBad` holds given `wiringCheck` (`deployedBad_holds`), so does `RealClosePre`
  (`realClosePre_holds`).
-/
