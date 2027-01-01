module

public import VerifierCircuit.Proof.PoolHonest
public import VerifierCircuit.Proof.PoolOpens

/-! # The honest units of an opening

The stock walk of an opening that the stock reader accepts hashes one pair for each parent of its paths
(`treeNodes`, the units of `honestPool` for one tree). These units have distinct places (`treeNodes_nodup`). Units
that start with them give back the labelling of each tree on the siblings of its paths, so the serializer writes the
stock bytes (`prunedBytes_read`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanPcs.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Prover (sibling)

/-- The honest units of the opening `t` with the labelling `node`, one for each parent of the stock walk. -/
def treeNodes (t : Tree) (node : ℕ → ℕ → Digest256) : List (Node K K) :=
  (walkLevels 0 t.height (distinctPositions t.positions)).flatMap fun (l, is) ↦
    (parentsOf is).map (honestNode .field t.number t.height node l)

private theorem walkLevels_eq (l : ℕ) : ∀ (k : ℕ) (is : List ℕ),
    walkLevels l k is = (List.range k).map fun j ↦ (l + j, parentsOf^[j] is)
  | 0, _ => rfl
  | k + 1, is => by
    rw [walkLevels, walkLevels_eq (l + 1) k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 2
    funext j
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    congr 1
    omega

/-- A unit of the honest walk at `l` levels above the leaves and at a position `q` of the opening. -/
theorem mem_treeNodes {t : Tree} {node : ℕ → ℕ → Digest256} {x : Node K K} :
    x ∈ treeNodes t node ↔ ∃ l < t.height, ∃ q ∈ t.positions,
      x = honestNode .field t.number t.height node l (q / 2 ^ (l + 1)) := by
  simp only [treeNodes, walkLevels_eq, List.flatMap_map, List.mem_flatMap, List.mem_range, List.mem_map,
    Nat.zero_add, ← Function.iterate_succ_apply' parentsOf, mem_iterate_parentsOf, mem_distinctPositions]
  constructor
  · rintro ⟨l, hl, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨l, hl, q, hq, rfl⟩
  · rintro ⟨l, hl, q, hq, rfl⟩
    exact ⟨l, hl, _, ⟨q, hq, rfl⟩, rfl⟩

/-- The honest units of an opening with positions below `2 ^ 64` in a tree of height at most 64 are distinct. -/
theorem treeNodes_nodup {t : Tree} (node : ℕ → ℕ → Digest256) (fewTrees : t.number < 2 ^ 31)
    (height : t.height ≤ 64) (small : ∀ q ∈ t.positions, q < 2 ^ 64) : (treeNodes t node).Nodup := by
  have he := Encoding.field_exact
  have small : ∀ l < t.height, ∀ p ∈ parentsOf^[l + 1] (distinctPositions t.positions), p < 2 ^ 64 := by
    intro l hl p hp
    obtain ⟨q, hq, rfl⟩ := (mem_iterate_parentsOf (l + 1)).mp hp
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (small q (mem_distinctPositions.mp hq))
  rw [treeNodes, walkLevels_eq, List.flatMap_map]
  simp only [Nat.zero_add, ← Function.iterate_succ_apply' parentsOf]
  refine List.nodup_flatMap.mpr ⟨fun l hl ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab ↦ ?_⟩
  · have hl := List.mem_range.mp hl
    refine List.Nodup.map_on (fun p hp p' hp' e ↦ ?_)
      ((iterate_pairwise (l + 1) (distinctPositions_pairwise _)).imp Nat.ne_of_lt)
    simp only [honestNode, Node.mk.injEq] at e
    exact he.index_injective (small l hl p hp) (small l hl p' hp') e.2.1
  · refine List.disjoint_left.mpr fun {x} hx hx' ↦ ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p', -, e⟩ := List.mem_map.mp hx'
    simp only [honestNode, Node.mk.injEq] at e
    have ha := List.mem_range.mp ha
    have hb := List.mem_range.mp hb
    have := (he.level_injective (by omega) (by omega) (by omega) (by omega) e.1).2
    omega

/-- Units that start with the honest units of the trees give back the labelling of each tree on the siblings of its
paths, so the serializer writes the stock bytes. -/
theorem prunedBytes_read {pre post : List (Node K K)} {trees : List Tree} {node : ℕ → ℕ → ℕ → Digest256}
    (units : pre.Perm (trees.flatMap fun t ↦ treeNodes t (node t.number)))
    (numbers : (trees.map Tree.number).Nodup) (fewTrees : ∀ t ∈ trees, t.number < 2 ^ 31)
    (heights : ∀ t ∈ trees, t.height ≤ 64 ∧ ∀ q ∈ t.positions, q < 2 ^ t.height)
    {t : Tree} (ht : t ∈ trees) :
    prunedBytes (labels .field (pre ++ post) t) t.leafAt t.height t.positions =
      prunedBytes (node t.number) t.leafAt t.height t.positions := by
  have he := Encoding.field_exact
  rw [prunedBytes, prunedTokens, prunedBytes, prunedTokens, prunedSiblings_congr t.height 0 _ fun k hk q hq ↦ ?_]
  rw [Nat.zero_add]
  have hq := mem_distinctPositions.mp hq
  have half : sibling (q / 2 ^ k) / 2 = q / 2 ^ (k + 1) := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize q / 2 ^ k = i
    unfold sibling
    split <;> omega
  have small : ∀ t ∈ trees, ∀ q ∈ t.positions, ∀ j, q / 2 ^ (j + 1) < 2 ^ 64 := fun t ht q hq j ↦
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le ((heights t ht).2 q hq) (Nat.pow_le_pow_right (by decide) (heights t ht).1))
  have mine : honestNode .field t.number t.height (node t.number) k (q / 2 ^ (k + 1)) ∈ pre :=
    units.mem_iff.mpr (List.mem_flatMap.mpr ⟨t, ht, mem_treeNodes.mpr ⟨k, hk, q, hq, rfl⟩⟩)
  have only : ∀ n ∈ pre, n.level = Encoding.field.level t.number (t.height - (k + 1)) →
      n.index = Encoding.field.index (q / 2 ^ (k + 1)) →
      n = honestNode .field t.number t.height (node t.number) k (q / 2 ^ (k + 1)) := by
    intro n hn hl hi
    obtain ⟨t', ht', hn⟩ := List.mem_flatMap.mp (units.mem_iff.mp hn)
    obtain ⟨j, hj, q', hq', rfl⟩ := mem_treeNodes.mp hn
    have := (heights t' ht').1
    have := (heights t ht).1
    obtain ⟨hτ, hd⟩ := he.level_injective (fewTrees t' ht') (fewTrees t ht) (by omega) (by omega) hl
    obtain rfl := List.inj_on_of_nodup_map numbers ht' ht hτ
    obtain rfl : j = k := by omega
    rw [he.index_injective (small _ ht' q' hq' j) (small _ ht' q hq j) hi]
  unfold labels
  simp only [hk, ↓reduceIte, half, List.find?_append]
  obtain ⟨n, hn⟩ : ∃ n, pre.find? (fun n ↦ decide (n.level = Encoding.field.level t.number (t.height - (k + 1)) ∧
      n.index = Encoding.field.index (q / 2 ^ (k + 1)))) = some n :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, mine, by simp [honestNode]⟩)
  have found := List.find?_some hn
  simp only [decide_eq_true_eq] at found
  rw [hn, Option.some_or, only n (List.mem_of_find?_eq_some hn) found.1 found.2, ← half]
  unfold honestNode
  dsimp only
  split <;> congr 1 <;> omega

end VerifierCircuit.Proof.HashPool
