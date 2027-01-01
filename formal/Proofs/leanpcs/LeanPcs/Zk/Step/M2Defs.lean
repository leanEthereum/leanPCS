module

public import LeanPcs.Zk.Masks

/-!
# The leaves the commitments plant

The Merkle-lazy commitment on the honest table plants the tree of the rows of level `0` of the
table of the data and the masks. `plantedLeaves` is the bytes of these rows, and `PlantedCollide`
says that two of them are equal.
-/

@[expose] public section

namespace LeanPcs.Zk

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover
  LeanVM.Protocol
open LeanVM.Prover (stackWordFast)

/-- **The leaves a commitment plants**: the bytes of the `2^(n - 4 + logInvRate)` rows of level
`0` of the table of the data and the masks. -/
def plantedLeaves (n logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) : List Bytes :=
  leafContents (n - 4 + logInvRate)
    (stackWordFast (n + 2) logInvRate 64 (Zk.table data masks).toArray)

/-- **Two planted leaves are equal.** -/
def PlantedCollide (n logInvRate : Nat) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) : Prop :=
  ¬ (plantedLeaves n logInvRate data masks).Nodup

end LeanPcs.Zk

end
