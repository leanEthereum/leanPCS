module

public import LeanPCS.Spec.Verifier.Parameters

open LeanPCS

/-! # The stock ladders of a range of classes

The circuit selects the ladder of a class among the stock ladders of the range. The selection needs facts of each
stock ladder (`StockLadder`) and of each pair of a ladder and a ladder of a larger stack (`StockLadderBelow`). A kernel
table over the admissible window proves both.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Verifier.Whir

/-- The facts of the stock ladder `levels` at the stack log `logN` and the rate `rate`. Its first level has the rate,
and it has no more levels than the stack log. Each level has queries, leaves at least two variables, and has a tree
height between `logN + rate - 17` and `63`. -/
def StockLadder (logN rate : Nat) (levels : List Level) : Prop :=
  (levels.map (·.logInvRate)).head? = some rate ∧ levels.length ≤ logN ∧ ∀ i < levels.length,
    0 < (levels.map (·.queries))[i]! ∧ ((levels.map (·.fold)).take (i + 1)).sum + 2 ≤ logN ∧
    logN + rate ≤ logN - ((levels.map (·.fold)).take (i + 1)).sum + (levels.map (·.logInvRate))[i]! + 17 ∧
    logN - ((levels.map (·.fold)).take (i + 1)).sum + (levels.map (·.logInvRate))[i]! < 64

/-- The stock ladder `levels` at `logN` and `rate` against the stock ladder `top` at `topLogN` and `topRate`. Its folds
are a prefix of the folds of `top`, and the tree height of each of its levels minus `logN + rate` is the tree height of
`top` minus `topLogN + topRate`. -/
def StockLadderBelow (logN rate topLogN topRate : Nat) (levels top : List Level) : Prop :=
  (levels.map (·.fold)).isPrefixOf (top.map (·.fold)) = true ∧ ∀ i < levels.length,
    logN - ((levels.map (·.fold)).take (i + 1)).sum + (levels.map (·.logInvRate))[i]! + (topLogN + topRate) =
      topLogN - ((top.map (·.fold)).take (i + 1)).sum + (top.map (·.logInvRate))[i]! + (logN + rate)

instance (logN rate : Nat) (levels : List Level) : Decidable (StockLadder logN rate levels) := by
  unfold StockLadder; infer_instance

instance (logN rate topLogN topRate : Nat) (levels top : List Level) :
    Decidable (StockLadderBelow logN rate topLogN topRate levels top) := by
  unfold StockLadderBelow; infer_instance

private theorem window_stock : ∀ logN < 31, ∀ rate < 5, ∀ levels ∈ (ladder logN rate).toList,
    StockLadder logN rate levels := by
  decide +kernel

private theorem window_below : ∀ topLogN < 31, ∀ logN ≤ topLogN, ∀ topRate < 5, ∀ rate < 5,
    ∀ top ∈ (ladder topLogN topRate).toList, ∀ levels ∈ (ladder logN rate).toList,
      StockLadderBelow logN rate topLogN topRate levels top := by
  decide +kernel

theorem admissible_of_ladder {logN rate : Nat} {levels : List Level} (h : ladder logN rate = some levels) :
    Admissible logN rate := by
  unfold ladder at h; split at h
  · assumption
  · cases h

theorem ladder_stock {logN rate : Nat} {levels : List Level} (h : ladder logN rate = some levels) :
    StockLadder logN rate levels := by
  have admissible := admissible_of_ladder h
  unfold Admissible maxLogStack at admissible
  exact window_stock logN (by omega) rate (by omega) levels (by simp [h])

theorem ladder_stockBelow {logN rate topLogN topRate : Nat} {levels top : List Level} (hle : logN ≤ topLogN)
    (h : ladder logN rate = some levels) (htop : ladder topLogN topRate = some top) :
    StockLadderBelow logN rate topLogN topRate levels top := by
  have admissible := admissible_of_ladder htop
  have small := admissible_of_ladder h
  unfold Admissible maxLogStack at admissible small
  exact window_below topLogN (by omega) logN hle topRate (by omega) rate (by omega) top (by simp [htop]) levels
    (by simp [h])

end VerifierCircuit.Proof
