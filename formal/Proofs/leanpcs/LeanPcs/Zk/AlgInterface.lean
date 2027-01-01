module

public import LeanPcs.Zk.Hybrids

/-!
# What the zero-knowledge proof takes from the algebra of leanPCS's layout

The facts of linear algebra over `K` and `E` on leanPCS's zero-knowledge layout that `LeanPcs/Zk/Alg/` proves,
stated on the specification's functions. `Masked/Instance.lean` reads them as the masked layouts' facts
(`LeanPcs.Zk.Masked.ZkLayoutFacts`) at leanPCS's layout.

* `Level0Coins`: the challenges of an opening that the view of level `0` depends on: the fold
  challenges of level `0`, the opened positions of level `0`.
* `Invisible`: a table adds nothing to that view: its six round messages of level `0` are zero,
  its folded table is zero, and its opened rows are zero. The prover's moves are a function of the
  view, linear in the table over `K` at level `0`, so a table and its sum with an invisible one
  have the same moves.
* `AlgFacts good`: for challenges that are `good`, every data that is zero at the point is
  completed by masks into an invisible table (`AlgFacts.cancel`), and masks alone make an invisible table
  whose row at a leaf that is not opened has any words at the lanes `47 … 63`, its last `17`, for
  challenges that are good with that leaf among the opened positions (`AlgFacts.moveBlock`); and two
  facts on the layout.
-/

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Prover (stackWordFast stackTableA basisTableA prodRound prodFold wire)

/-- **The challenges the view of level `0` depends on**: the fold challenges of level `0`, in
order, and the opened positions of level `0`. -/
structure Level0Coins where
  alphas : List E
  queries : List Nat

/-- The weight table of level `0`: `eq(point, ·)`. -/
def level0Weight (m : Nat) (point : List E) : Array E :=
  basisTableA m [1] [.ood point 0]

/-- The weight and the table of `2^m` words after the fold challenges `alphas`. -/
def level0Fold {m : Nat} (point : List E) (table : Vector K (2 ^ m)) (alphas : List E) :
    Array E × Array E :=
  alphas.foldl prodFold (level0Weight m point, stackTableA m table.toArray)

/-- **A table of `2^m` words is invisible** at the claim's point, for the challenges `coins`: each
of its six round messages of level `0` is zero, its table folded by the six challenges is zero, and
its rows at the opened positions are zero. -/
structure Invisible (m logInvRate : Nat) (point : List E) (coins : Level0Coins)
    (table : Vector K (2 ^ m)) : Prop where
  rounds : ∀ i < LeanVM.Parameters.Whir.initialFold, ∀ x ∈ wire none (prodRound
    (level0Fold point table (coins.alphas.take i))), x = 0
  folded : ∀ x ∈ (level0Fold point table
    (coins.alphas.take LeanVM.Parameters.Whir.initialFold)).2.toList, x = 0
  rows : ∀ q ∈ coins.queries, ∀ x ∈ stackWordFast m logInvRate 64 table.toArray q, x = 0

/-- **The algebra of the layout**, for a set `good` of data points and challenges. -/
structure AlgFacts (good : (n logInvRate : Nat) → Vector E n → Level0Coins → Prop) :
    Prop where
  /-- The table takes at the point of the table the value of the data at the point. -/
  layoutEval : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (p : Vector E n),
    evalWords (Zk.table data masks) (Zk.point p).toList = evalWords data p.toList
  /-- At a point that hides the data, some data takes any value. -/
  existsData : ∀ (n : Nat) (p : Vector E n), Zk.hides p = true → ∀ value : E,
    ∃ data : Vector K (2 ^ n), evalWords data p.toList = value
  /-- For good challenges, data that is zero at the point is completed by masks into an
  invisible table. -/
  cancel : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (p : Vector E n)
    (coins : Level0Coins), good n logInvRate p coins →
    ∀ data : Vector K (2 ^ n), evalWords data p.toList = 0 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (Zk.point p).toList coins (Zk.table data masks)
  /-- For challenges that are good with a leaf added to the opened positions, masks alone make an
  invisible table whose row at that leaf, which is not opened, has any words at the lanes
  `47 … 63`. -/
  moveBlock : ∀ (n logInvRate : Nat), ZkValid n logInvRate → ∀ (p : Vector E n)
    (coins : Level0Coins) (leaf : Nat),
    good n logInvRate p { coins with queries := leaf :: coins.queries } →
    leaf < 2 ^ (n - 4 + logInvRate) →
    (∀ q ∈ coins.queries, q < 2 ^ (n - 4 + logInvRate) ∧ q ≠ leaf) →
    ∀ block : List K, block.length = 17 →
    ∃ masks : Vector K (2 ^ (n + 2)),
      Invisible (n + 2) logInvRate (Zk.point p).toList coins
        (Zk.table (Vector.replicate _ 0) masks) ∧
      (stackWordFast (n + 2) logInvRate 64 (Zk.table (Vector.replicate _ 0) masks).toArray
        leaf).drop 47 = block

end LeanPcs.Zk

end
