module

public import LeanVM.Pcs.Zk.Masks
public import PcsUse.Zk.Hybrids

/-!
# The leaves the commitments plant

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M2Defs.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

The Merkle-lazy commitment on the honest table plants, for each masks it tries, the tree of the
rows of level `0` of the table of the data and these masks. `plantedLeaves` is the bytes of these
rows, and `PlantedCollide` says that two leaves among those of all the masks are equal.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Prover (stackWordFast)

/-- **The leaves a commitment plants**: the bytes of the `2^(n - 4 + logInvRate)` rows of level
`0` of the table of the data and the masks. -/
def plantedLeaves (n logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) : List Bytes :=
  leafContents (n - 4 + logInvRate)
    (stackWordFast (n + 2) logInvRate (ZkLayout.table data masks).toArray)

/-- **Two planted leaves are equal**, among those of all the masks. -/
def PlantedCollide (n logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n))
    (masks : List (Vector K (2 ^ (n + 2)))) : Prop :=
  ¬ (masks.flatMap (plantedLeaves n logInvRate data)).Nodup

open OracleComp
open scoped ENNReal

/-- **Two planted leaves are equal rarely** over the masks, at every admitted shape: in leanPCS's
layout, vendored `Step/M2Rows.lean`'s `plantedCollide_le`. -/
class ZkLayoutM2 : Prop where
  plantedCollide : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ data : Vector K (ZkLayout.dataLen n),
    Pr{let masks ← masksLaw (n + 2)}[PlantedCollide n logInvRate data masks] ≤
      ENNReal.ofReal m2Error

end LeanPcs.Zk.Masked

end
