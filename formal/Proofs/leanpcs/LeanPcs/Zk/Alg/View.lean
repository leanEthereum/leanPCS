module

public import LeanPCS.Spec.LeanPcs.Prover
public import Mathlib.Data.Nat.Notation

/-!
# The view of an opening that a mask cancels

What an opening of leanPCS shows of the committed words besides what it computes from the folded
table: the claim's value, the round polynomials of level `0`, the folded table, and the rows of
level `0` at the queried positions. `ViewVanishes` says that all of them are zero, in the terms of
the honest prover (`Spec.LeanPcs.Prover.proveWhir`, `groundFoldRounds`).
-/

open LeanPCS

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk

open Spec.Field Spec.Verifier
open LeanPCS.Spec.Prover (prodRound foldPairsA basisTableA stackTableA stackWordFast ClaimDesc)

/-- A table after fold rounds at the challenges `αs`, each folding the low coordinate, as
`Spec.Prover.prodFold` folds the weight and the folded polynomial. -/
def foldedTable (αs : List E) (table : Array E) : Array E :=
  αs.foldl (fun table α ↦ foldPairsA α table) table

/-- **The view of level `0` vanishes** for `2^N` words, at the claim's point `P`, the fold
challenges `αs` of level `0` and the query positions `Q`, at the rate exponent `R`:

* the words' multilinear extension is zero at `P`;
* each round polynomial of level `0` is zero, for the weight `eq(P, ·)`;
* the folded table, which the rest of the opening is computed from, is zero;
* the row of level `0` at each position of `Q` is zero. -/
structure ViewVanishes (N R : ℕ) (P αs : List E) (Q : List ℕ) (words : Vector K (2 ^ N)) :
    Prop where
  /-- The claim's value. -/
  value : multilinearEval (words.toList.map ofK) P = 0
  /-- The round polynomials of level `0`. -/
  rounds : ∀ i : ℕ, i < αs.length →
    prodRound (foldedTable (αs.take i) (basisTableA N [1] [.ood P 0]),
      foldedTable (αs.take i) (stackTableA N words.toArray)) = [0, 0, 0]
  /-- The folded table. -/
  folded : foldedTable αs (stackTableA N words.toArray) = Array.replicate (2 ^ (N - αs.length)) 0
  /-- The opened rows. -/
  rows : ∀ q ∈ Q, stackWordFast N R words.toArray q = List.replicate 64 0

end LeanPcs.Zk

end
