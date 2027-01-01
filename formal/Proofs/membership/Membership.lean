module

public import PcsUse
public import LeanPCS.Security.Membership
public import LeanPCS.Security.Contracts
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

Membership v5g's proofs.

* `Membership.F1`, `Membership.F0`, `Membership.Claims`, `Membership.Soundness`: knowledge soundness, with no
  hypothesis (`Membership.Soundness.knowledgeSoundness_holds`).
* `Membership.Contract`: the deployed contract is its verifier on every input
  (`Membership.Contract.contractIsVerifier`, `Security.Contracts.MembershipContractIsVerifier`).
* `Membership.Completeness`: completeness, given the evaluated `wiringCheck`
  (`Membership.Completeness.completeness_holds`).
* `Membership.Zk`: zero knowledge, one proof and with a pre-proof phase, given the evaluated `wiringCheck`
  (`Membership.Zk.Compose.zeroKnowledge_holds`, `zeroKnowledgePre_holds`).
* `Membership.Se`: simulation-extractability (`Membership.Se.simExtractable_holds`).
* `Membership.Tree`: in the random-permutation model, each at about `Q² / 2^320` (160 bits), the message binds
  `(y, root)` (`msgCollision_le`), the tree binds the leaf at its position (`treeCollision_le`), the leaf binds `x`
  (`leafCollision_le`) and so does `y` (`yCollision_le`, a collision on the rate's bytes `40 … 79`), and composed, what
  a consumer's message binds (`consumer_binds`); the tree and message over a permutation are the relation's at
  Keccak-f[1600] (`msgWith_keccakPerm`).
-/
