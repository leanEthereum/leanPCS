module

public import LeanPcs.Zk.Masks
public import LeanPcs.Zk.Masked.Hybrids

/-!
# The leaves the commitments plant

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.M2Defs`'s, which this module imports.

The Merkle-lazy commitment on the honest table plants the tree of the rows of level `0` of the
table of the data and the masks. `plantedLeaves` is the bytes of these rows, and `PlantedCollide`
says that two of them are equal.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol
open LeanVM.Prover (stackWordFast)

variable (L) in
/-- **The leaves a commitment plants**: the bytes of the `2^(n - 4 + logInvRate)` rows of level
`0` of the table of the data and the masks. -/
def plantedLeaves (n logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) : List Bytes :=
  leafContents (n - 4 + logInvRate)
    (stackWordFast (n + 2) logInvRate 64 (L.table data masks).toArray)

variable (L) in
/-- **Two planted leaves are equal.** -/
def PlantedCollide (n logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) : Prop :=
  ¬ (plantedLeaves L n logInvRate data masks).Nodup

open OracleComp
open scoped ENNReal

/-- **Two planted leaves are equal rarely** over the masks, at every admitted shape: in leanPCS's
layout, `LeanPcs.Zk.Step.M2Rows`' `plantedCollide_le`. -/
class ZkLayoutM2 (L : ZkLayout) : Prop where
  plantedCollide : ∀ {n logInvRate : Nat}, L.Valid n logInvRate → ∀ data : Vector K (L.dataLen n),
    Pr{let masks ← masksLaw (n + 2)}[PlantedCollide L n logInvRate data masks] ≤
      ENNReal.ofReal m2Error

end LeanPcs.Zk.Masked

end
