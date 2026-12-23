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
public import Membership.Completeness.End

/-!
# Membership

Membership v5d's proofs (WP-M1 to WP-M4 and WP-SE fill it). Port in progress.

* `Membership.F1`, `Membership.F0`, `Membership.Claims`, `Membership.Soundness`: knowledge soundness
  (`Membership.Soundness.knowledgeSoundness`, given the PCS layer's bounds `Membership.Soundness.Needs`).
* `Membership.Contract`: the deployed contract is its verifier on every input
  (`Membership.Contract.contractIsVerifier`, `Security.Contracts.MembershipContractIsVerifier`).
* `Membership.Completeness`: completeness (`Membership.Completeness.completeness_of_needs`, given the evaluated
  `wiringCheck`, the honest second message's consistency `ConsistentHonest` and the PCS layer's bounds
  `Membership.Completeness.Needs`; the honest cells satisfy the instance, `sat_honest`).
-/
