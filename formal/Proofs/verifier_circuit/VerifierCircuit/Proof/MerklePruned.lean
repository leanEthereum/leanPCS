module

public import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.WithHashBridge

/-!
# Pruned openings for the stock verifier

The verifier uses four-lane digests. The opening and its paths are those of
`LeanVM.Protocol.OpenPruned` at this width. The bridge specializes the hash to Keccak-256.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Semantics (keccakF1600)
open LeanVM.Protocol (Digest256 keccak256With_keccakF1600)
open LeanVM.Prover (sibling)

export LeanVM.Protocol.Compile (levelSiblings prunedSiblings prunedTokens prunedBytes pathAt prunedLevels
  parentsOf_pairwise mem_prunedLevels_snd siblingsOf_prunedLevels mapM_id)

theorem takeDigestBack_digestBytes (d : Digest256) (rest : Bytes) :
    takeDigestBack (rest ++ digestBytes d) = some (d, rest) := by
  rw [takeDigestBack_eq_merkle]
  exact Merkle.takeDigestBack_digestBytes d rest

theorem sibling_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

theorem parentsOf_cons_of_lt {i : ℕ} {tl : List ℕ} (h : ∀ k ∈ tl, i / 2 < k / 2) :
    parentsOf (i :: tl) = i / 2 :: parentsOf tl := by
  unfold parentsOf
  rw [List.map_cons, List.eraseDups_cons, List.filter_eq_self.mpr]
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  simp [(h k hk).ne']

/-- The stock reader pairs the nodes of a level with their pruned siblings. -/
theorem pairUp_pruned (lookup : ℕ → Digest256) : ∀ (is : List ℕ) (rest : Bytes),
    is.Pairwise (· < ·) →
    pairUp (is.map fun i ↦ (i, lookup i)) (rest ++ (levelSiblings lookup is).reverse.flatten) =
      some ((parentsOf is).map fun p ↦ (p, lookup (2 * p), lookup (2 * p + 1)), rest) := by
  intro is rest hasc
  rw [pairUp_eq_merkle]
  exact Merkle.pairUp_pruned lookup is rest hasc

theorem climbLevels_succ_id (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes) :
    climbLevels (m := Id) keccakF1600 (height + 1) nodes bytes =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        match climbLevels (m := Id) keccakF1600 height
          (pairs.map fun p ↦ (p.1, keccak256 (digestBytes p.2.1 ++ digestBytes p.2.2))) bytes with
        | none => none
        | some (levels, top, bytes) => some (pairs :: levels, top, bytes) := by
  simp only [climbLevels_eq_withHash, pairUp_eq_merkle, digestBytes_eq_merkle, keccak256With_keccakF1600]
  rw [climbLevelsWithHash_succ_id]
  rcases Merkle.pairUp nodes bytes with _ | ⟨pairs, rest⟩
  · rfl
  · dsimp only
    rcases climbLevelsWithHash (m := Id) keccak256 height _ rest with _ | ⟨levels, top, bytes⟩ <;> rfl

/-- Starting at level `l`, the stock reader climbs to the labelled nodes `h` levels above it. -/
theorem climbLevels_pruned (node : ℕ → ℕ → Digest256) : ∀ (h l : ℕ) (is : List ℕ)
    (rest : Bytes), is.Pairwise (· < ·) →
    (∀ k < h, ∀ q ∈ is, node (l + k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)) + 1)))) →
    climbLevels (m := Id) keccakF1600 h (is.map fun i ↦ (i, node l i))
        (rest ++ (prunedSiblings node l h is).reverse.flatten) =
      some ((prunedLevels node l h is).1,
        (prunedLevels node l h is).2.map fun i ↦ (i, node (l + h) i), rest) := by
  intro h l is rest hasc hnode
  rw [climbLevels_eq_withHash]
  exact climbLevelsWithHash_pruned keccak256 node h l is rest hasc hnode

theorem siblingsOf_cons (pairs : List (ℕ × Digest256 × Digest256))
    (levels : List (List (ℕ × Digest256 × Digest256))) (q : ℕ) :
    siblingsOf (pairs :: levels) q = siblingIn pairs q :: siblingsOf levels (q / 2) := by
  rw [siblingIn_eq_merkle, LeanVM.Protocol.Compile.siblingsOf_cons]

theorem openWith_id_eq (root : Digest256) (height width : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    openWith (m := Id) keccakF1600 root height width ps bytes =
      match readLeaves width (distinctPositions ps) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match climbLevels (m := Id) keccakF1600 height
          (leaves.map fun p ↦ (p.1, keccak256 (p.2.flatMap K.toBytes))) bytes with
        | none => none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes)
          else none := by
  simp only [openWith_eq_withHash, climbLevels_eq_withHash]
  exact openWithHash_id_eq keccak256 root height width ps bytes

/-- The stock reader recovers the leaves and paths of a consistent labelling and leaves the prefix intact. -/
theorem openWith_pruned (node : ℕ → ℕ → Digest256) (leafAt : ℕ → List K) (root : Digest256)
    (height width : ℕ) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, (leafAt q).length = width)
    (h0 : ∀ q ∈ ps, node 0 q = keccak256 ((leafAt q).flatMap K.toBytes))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    Id.run (openWith (m := Id) keccakF1600 root height width ps
        (rest ++ prunedBytes node leafAt height ps)) =
      some (ps.map fun q ↦ ⟨q, leafAt q, pathAt node height q⟩, rest) := by
  rw [Id.run, openWith_eq_withHash]
  exact openWithHash_pruned keccak256 node leafAt root height width ps rest hleaf h0 hnode hroot

end VerifierCircuit.Proof
