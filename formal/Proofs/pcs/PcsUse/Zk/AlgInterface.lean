module

public import PcsUse.Zk.Hybrids

/-!
# What the zero-knowledge proof takes from the algebra of the layout

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/AlgInterface.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The steps of `Hybrids.lean` rest on facts of linear algebra over `K` and `E` about the layout,
which `LeanVM/Pcs/Zk/Alg/` proves for leanPCS's own. This module states them on the
specification's functions, for any layout, as the class `ZkLayoutFacts` that the steps' proofs
assume.

* `Invisible`: a table adds nothing to the view of level `0` (`Level0Coins`): its six round
  messages of level `0` are zero, its folded table is zero, its opened rows are zero, and it is
  zero at the out-of-domain point. The prover's moves are a function of the view, linear in the
  table over `K` at level `0`, so a table and its sum with an invisible one have the same moves.
* `ZkLayoutFacts`: for challenges that are `good`, every data that is zero at the point is
  completed by masks into an invisible table (`cancel`); masks alone make an invisible table with
  any words `rowBlock` of the row of a leaf that is not opened, for challenges that are good with
  that leaf among the opened positions (`moveBlock`); masks of no data make `2^1088` distinct rows
  at a leaf (`freeRows`) and any first round message at an out-of-domain point the layout admits
  (`firstMessage`, `oodOk`, which good challenges have: `oodOk_of_good`); and the facts on the
  layout's points and values.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (stackWordFast stackTableA basisTableA prodRound prodFold wire)

/-- The weight table of level `0`: `eq(point, ·) + ε eq(oodPoint, ·)`. -/
def level0Weight (m : Nat) (epsilon : E) (point oodPoint : List E) : Array E :=
  basisTableA m [1, epsilon] [.ood point 0, .ood oodPoint 0]

/-- The weight and the table of `2^m` words after the fold challenges `alphas`. -/
def level0Fold {m : Nat} (epsilon : E) (point oodPoint : List E) (table : Vector K (2 ^ m))
    (alphas : List E) : Array E × Array E :=
  alphas.foldl prodFold (level0Weight m epsilon point oodPoint, stackTableA m table.toArray)

/-- **A table of `2^m` words is invisible** at the claim's point and the out-of-domain point,
for the challenges `coins`: each of its six round messages of level `0` is zero, its table folded
by the six challenges is zero, its rows at the opened positions are zero, and its value at the
out-of-domain point is zero. -/
structure Invisible (m logInvRate : Nat) (point oodPoint : List E) (coins : Level0Coins)
    (table : Vector K (2 ^ m)) : Prop where
  rounds : ∀ i < Whir.initialFold, ∀ x ∈ wire none (prodRound
    (level0Fold coins.epsilon point oodPoint table (coins.alphas.take i))), x = 0
  folded : ∀ x ∈ (level0Fold coins.epsilon point oodPoint table
    (coins.alphas.take Whir.initialFold)).2.toList, x = 0
  rows : ∀ q ∈ coins.queries, ∀ x ∈ stackWordFast m logInvRate table.toArray q, x = 0
  ood : evalWords table oodPoint = 0

/-- **The algebra of a masked layout**: the facts of linear algebra over `K` and `E` on the layout
that the proof takes, at every admitted shape. In leanPCS's own layout they are `AlgFacts`
(vendored `LeanVM/Pcs/Zk/AlgInterface.lean`), `free_family` (`Step/M1Leaf.lean`) and
`exists_masks_firstMessage` (`FirstMessage.lean`), proved from `LeanVM/Pcs/Zk/Alg/`. -/
class ZkLayoutFacts : Prop where
  /-- The table takes at the point of the table the value of the data at the point, whatever the
  masks. -/
  layoutEval : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate →
    ∀ (data : Vector K (ZkLayout.dataLen n)) (masks : Vector K (2 ^ (n + 2))) (p : Vector E n),
      evalWords (ZkLayout.table data masks) (ZkLayout.point p).toList = ZkLayout.value data p
  /-- Good challenges are at a point that hides the data. -/
  hides_of_good : ∀ {n logInvRate : Nat} {p : Vector E n} {oodPoint : List E} {coins : Level0Coins},
    ZkLayout.good n logInvRate p oodPoint coins → ZkLayout.hides p = true
  /-- Good challenges are at an out-of-domain point where masks set the first round message. -/
  oodOk_of_good : ∀ {n logInvRate : Nat} {p : Vector E n} {oodPoint : List E} {coins : Level0Coins},
    ZkLayout.good n logInvRate p oodPoint coins → ZkLayout.oodOk oodPoint
  /-- Some point hides the data. -/
  existsHiding : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate →
    ∃ p : Vector E n, ZkLayout.hides p = true
  /-- At a point that hides the data, some data takes any value. -/
  existsData : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ p : Vector E n,
    ZkLayout.hides p = true → ∀ value : E, ∃ data : Vector K (ZkLayout.dataLen n), ZkLayout.value data p = value
  /-- At an out-of-domain point with no coordinate in `K`, some masks cancel any data. -/
  existsOodMask : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ oodPoint : List E,
    oodPoint.length = n + 2 → (oodPoint.all fun x ↦ !inK x) = true →
    ∀ data : Vector K (ZkLayout.dataLen n), ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (ZkLayout.table data masks) oodPoint = 0
  /-- For good challenges, data that is zero at the point is completed by masks into an
  invisible table. -/
  cancel : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ (p : Vector E n)
    (oodPoint : List E) (coins : Level0Coins), ZkLayout.good n logInvRate p oodPoint coins →
    ∀ data : Vector K (ZkLayout.dataLen n), ZkLayout.value data p = 0 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (ZkLayout.point p).toList oodPoint coins (ZkLayout.table data masks)
  /-- For challenges that are good with a leaf added to the opened positions, masks alone make an
  invisible table whose row at that leaf, which is not opened, has any words `rowBlock` of it. -/
  moveBlock : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ (p : Vector E n)
    (oodPoint : List E) (coins : Level0Coins) (leaf : Nat),
    ZkLayout.good n logInvRate p oodPoint { coins with queries := leaf :: coins.queries } →
    leaf < 2 ^ (n - 4 + logInvRate) →
    (∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) →
    ∀ block : List K, block.length = 17 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (ZkLayout.point p).toList oodPoint coins
        (ZkLayout.table (Vector.replicate _ 0) masks) ∧
      ZkLayout.rowBlock (stackWordFast (n + 2) logInvRate
        (ZkLayout.table (Vector.replicate _ 0) masks).toArray leaf) = block
  /-- At a leaf, `2^1088` masks of no data whose rows there are pairwise different. -/
  freeRows : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ x : Nat,
    x < 2 ^ (n - 4 + logInvRate) →
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (n + 2))), 2 ^ 1088 ≤ Fintype.card T ∧
      ∀ t t', stackWordFast (n + 2) logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t)).toArray x =
        stackWordFast (n + 2) logInvRate (ZkLayout.table (Vector.replicate _ 0) (κ t')).toArray x →
          t = t'
  /-- At an out-of-domain point with no coordinate in `K` that the layout admits (`oodOk`), and a
  nonzero batching challenge, masks alone, zero at the out-of-domain point, give the first round
  message of level `0` any constant coefficient. -/
  firstMessage : ∀ {n logInvRate : Nat}, ZkLayout.Valid n logInvRate → ∀ (p : Vector E n)
    (oodPoint : List E), oodPoint.length = n + 2 → (∀ x ∈ oodPoint, inK x = false) →
    ZkLayout.oodOk oodPoint →
    ∀ epsilon : E, epsilon ≠ 0 → ∀ c : E,
    ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (ZkLayout.table (Vector.replicate _ 0) masks) oodPoint = 0 ∧
      (prodRound (level0Fold epsilon (ZkLayout.point p).toList oodPoint
        (ZkLayout.table (Vector.replicate _ 0) masks) [])).headD 0 = c

end LeanPcs.Zk.Masked

end
