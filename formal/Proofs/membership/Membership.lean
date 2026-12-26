module

public import PcsUse
public import Security.Membership
public import Security.Contracts
public import Membership.F1.Cantor
public import Membership.F0.Deployed
public import Membership.Claims.Accepts
public import Membership.Soundness.Deployed
public import Membership.Soundness.Holds
public import Membership.Soundness.Bytes
public import Membership.Contract.Main
public import Membership.Zk.All
public import Membership.Se.All
public import Membership.Completeness.End
public import Membership.Tree

/-!
# Membership

Membership v5f's proofs.

* `Membership.F1`, `Membership.F0`, `Membership.Claims`, `Membership.Soundness`: knowledge soundness, with no
  hypothesis (`Membership.Soundness.knowledgeSoundness_holds`).
* `Membership.Contract`: the deployed contract is its verifier on every input
  (`Membership.Contract.contractIsVerifier`, `Security.Contracts.MembershipContractIsVerifier`).
* `Membership.Completeness`: completeness, given the evaluated `wiringCheck`
  (`Membership.Completeness.completeness_holds`).
* `Membership.Zk`: zero knowledge, one proof and with a pre-proof phase, given the evaluated `wiringCheck`
  (`Membership.Zk.Compose.zeroKnowledge_holds`, `zeroKnowledgePre_holds`).
* `Membership.Se`: simulation-extractability (`Membership.Se.simExtractable_holds`).
* `Membership.Tree`: the statement's message binds `x` and the root in the random-permutation model, within a
  SHAKE256-320 collision (`Membership.Tree.msgCollision_le`).
-/
