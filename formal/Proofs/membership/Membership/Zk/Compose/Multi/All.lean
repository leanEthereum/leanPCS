module

public import Membership.Zk.Compose.Multi.Hyb
public import Membership.Zk.Compose.Multi.Chain
public import Membership.Zk.Compose.Multi.Step
public import Membership.Zk.Compose.Multi.HybR
public import Membership.Zk.Compose.Multi.StepR
public import Membership.Zk.Compose.Multi.ChainR
public import Membership.Zk.Compose.Multi.Transfer
public import Membership.Zk.Compose.Multi.Abort
public import Membership.Zk.Compose.Multi.Arith
public import Membership.Zk.Compose.Multi.Cost

/-!
# Membership v5d's zero knowledge for several proofs (WP-ZK4)

* `Hyb.lean`: the hybrids over the requests (`hyb`), the distinguisher cut at a request (`cut`), each hybrid step as
  one first phase of the one-proof chain (`cut_honest`, `cut_fake`).
* `Chain.lean`: the hybrid argument (`zeroKnowledgeMulti_of`), from one step a request (`StepClose`), the transfer
  for the whole game (`MultiTransfer`) and a proof's calls (`ProofCost`).
* `Cost.lean`: a proof's calls, at most `2^33` (`proofCost_holds`, `proofCostR_holds`, `maskedZ_cost`), from leanPCS's
  counts level by level (`PcsUse.Cost`).
* `Arith.lean`: the errors fit `zkMultiBound` (`multi_arith`).
* `Step.lean`: one step from the one-proof chain, with `hybW1`'s prover (`stepClose_of_end`: `StepClose maskedE` from
  `EndClose`; a refusal of `W` or `T` at every attempt is as rare as the chain's error, `abort_le`).
-/
