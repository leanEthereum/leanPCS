module

public import LeanPCS.Spec.Verifier.Whir

open LeanPCS

/-!
# The pool size of a capacity

The pool of hash units holds the path hashes of each stock opening that the circuit replays. A
level of `q` queries in a tree of height `h` hashes at most `unionBound h q` pairs
(`pathNodes_length_le`). `poolSize` adds these bounds over the levels of a ladder. A kernel table
over the admissible window shows that the sum is largest at rate 1/2 (`poolSize_le_half`) and that
it grows with the stack log. Thus a capacity `cap` needs a pool of `poolSize cap 1` units
(`poolSize_le_capacity`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open Spec.Verifier Spec.Verifier.Whir

/-- The union bound of `q` positions in a tree of height `height`. At depth `j` from the root the
paths have at most `min (2 ^ j) q` nodes. -/
def unionBound (height q : Nat) : Nat := ((List.range height).map fun j ↦ min (2 ^ j) q).sum

/-- The trees that the levels of a ladder open, as pairs of the height and the queries, with `k` of
the `logN` variables folded before the first level. -/
def ladderTrees (logN : Nat) : Nat → List Level → List (Nat × Nat)
  | _, [] => []
  | k, l :: levels => (levelHeight (logN - k) l, l.queries) :: ladderTrees logN (k + l.fold) levels

/-- The pool of a stack log and a rate, the sum of the union bounds of the trees of its ladder. A
stack log or a rate without a ladder needs no pool. -/
def poolSize (logN rate : Nat) : Nat :=
  match ladder logN rate with
  | some levels => ((ladderTrees logN 0 levels).map fun (h, q) ↦ unionBound h q).sum
  | none => 0

private theorem window_half : ∀ logN < 31, ∀ rate < 5, poolSize logN rate ≤ poolSize logN 1 := by
  decide +kernel

private theorem window_grows : ∀ cap < 31, ∀ logN ≤ cap, poolSize logN 1 ≤ poolSize cap 1 := by
  decide +kernel

private theorem poolSize_eq_zero {logN rate : Nat} (h : ¬ Admissible logN rate) :
    poolSize logN rate = 0 := by
  simp [poolSize, ladder, h]

/-- The pool of a stack log is largest at rate 1/2. -/
theorem poolSize_le_half (logN rate : Nat) : poolSize logN rate ≤ poolSize logN 1 := by
  by_cases h : logN < 31 ∧ rate < 5
  · exact window_half logN h.1 rate h.2
  · rw [poolSize_eq_zero (by unfold Admissible maxLogStack; omega)]
    exact Nat.zero_le _

/-- Each stack log up to `cap` at each rate needs at most the pool of `cap` at rate 1/2. -/
theorem poolSize_le_capacity {logN cap : Nat} (rate : Nat) (hle : logN ≤ cap)
    (hcap : cap ≤ maxLogStack) : poolSize logN rate ≤ poolSize cap 1 :=
  Nat.le_trans (poolSize_le_half logN rate)
    (window_grows cap (by unfold maxLogStack at hcap; omega) logN hle)

end VerifierCircuit.Proof.HashPool
