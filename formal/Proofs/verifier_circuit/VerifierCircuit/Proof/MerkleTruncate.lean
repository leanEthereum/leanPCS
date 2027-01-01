module

public import VerifierCircuit.Proof.MerkleLabels
import Mathlib.Tactic.Ring

/-!
# Merkle openings of a class inside the openings of a larger tree

A circuit for a range of classes opens each WHIR tree in the shape of the largest class. These
lemmas give the stock opening of the class's tree from that shape.

`openWith_same_members` gives one opening function of the position for two position lists with the
same members. So a query slot that repeats a queried position reads no byte. `zeroTree_opens` makes
the stock reader accept the pruned bytes of the all-zero tree at any positions.

`opening_accepted_left` sees a tree of height `lower + spine` as `lower` path levels below the
subtree of height `spine` on the left spine of a cap of `cap` levels. The stock reader accepts the
tokens of paths that pass the checks of the circuit and have indices below `2 ^ (lower + spine)`.

`PathValue.dropLevels` removes the first `s` levels of a path. If these levels pass the node
unchanged and the low `s` index bits are zero, the result is a path of the class's tree
(`PathValue.node_dropLevels`, `AdjacentFrom.dropLevels`). `opening_accepted_left` at `spine = cap`
then opens the class's tree.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Compile (readLeaves distinctPositions distinctPositions_pairwise mem_distinctPositions
  siblingsOf)

/-! ## Positions with the same members -/

theorem distinctPositions_eq {ps ps' : List ℕ} (h : ∀ q, q ∈ ps ↔ q ∈ ps') :
    distinctPositions ps = distinctPositions ps' := by
  have sorted (ps : List ℕ) : (distinctPositions ps).Pairwise (· ≤ ·) :=
    (distinctPositions_pairwise ps).imp Nat.le_of_lt
  have nodup (ps : List ℕ) : (distinctPositions ps).Nodup :=
    (distinctPositions_pairwise ps).imp Nat.ne_of_lt
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ Nat.le_antisymm) (sorted ps) (sorted ps')
    ((List.perm_ext_iff_of_nodup (nodup ps) (nodup ps')).mpr fun q ↦ ?_)
  rw [mem_distinctPositions, mem_distinctPositions, h]

/-! ## The all-zero tree -/

/-! ## A tree below the left spine of a larger cap -/

/-! ## Levels that pass the node unchanged -/

end VerifierCircuit.Proof
