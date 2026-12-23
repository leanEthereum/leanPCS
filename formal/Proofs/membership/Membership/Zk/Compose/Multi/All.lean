module

public import Membership.Zk.Compose.Multi.Hyb
public import Membership.Zk.Compose.Multi.Chain

/-!
# Membership v5d's zero knowledge for several proofs (WP-ZK4)

* `Hyb.lean`: the hybrids over the requests (`hyb`), the distinguisher cut at a request (`cut`), each hybrid step as
  one first phase of the one-proof chain (`cut_honest`, `cut_fake`).
* `Chain.lean`: the hybrid argument (`zeroKnowledgeMulti_of`), from one step a request (`StepClose`), the transfer
  for the whole game (`MultiTransfer`) and a proof's calls (`ProofCost`).
-/
