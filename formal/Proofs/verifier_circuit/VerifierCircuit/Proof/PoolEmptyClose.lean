module

public import VerifierCircuit.Proof.PoolForwardRead
public import VerifierCircuit.Proof.PoolRecords
public import VerifierCircuit.Proof.WhirOpeningUPoolFits
import VerifierCircuit.Proof.MerkleTruncate

open LeanPCS

/-! # The close of the pool after the levels of the empty proof

At the empty proof each level of the class opens a tree whose paths are labelled and whose distinct positions are at
most the queries of the level. Its root is the digest that the transcript gives, which is not the root of the
labelling, so the root take and the top of the paths are one free claim and one sink. `EmptyPool` holds these facts
after the first `k` levels, and at the last level the close of the pool records (`EmptyPool.records`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)

/-- The tree `t` of level `t.number` of the class `c` with the labelling `node` of its paths. Its height is the height
of the level, its positions are the members of a list of the queries of the level, and the labelling hashes its leaves
and the parents on its paths. -/
structure TreeFits (c : Config) (t : HashPool.Tree) (node : ℕ → ℕ → Digest256) : Prop where
  height : t.height = classHeight c t.number
  deep : t.height ≤ 64
  nonempty : t.positions ≠ []
  inside : ∀ q ∈ t.positions, q < 2 ^ t.height
  count : ∃ xs : List ℕ, xs.length = c.queries[t.number]! ∧ ∀ x, x ∈ t.positions ↔ x ∈ xs
  leaves : ∀ q ∈ t.positions, node 0 q = keccak256 ((t.leafAt q).flatMap K.toBytes)
  parents : ∀ k < t.height, ∀ q ∈ t.positions, node (k + 1) (q / 2 ^ (k + 1)) =
    keccak256 (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++ digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1)))

/-- The pool after the first `k` of the levels `levels` at the values of `b`, for the class `c`. It has a record for
each query slot and a take for each level. Its claims are those of the trees of the levels of `c` below `k`, with extra
given claims and dead taken claims, and its units are the units of the labelled paths of these trees. -/
structure EmptyPool (c : Config) (levels : List Level) (k : ℕ) (pool : Universal.Merkle.Pool) (b : Builder) :
    Prop where
  bound : HashPool.PoolBound pool b
  gives : pool.gives.size = ((levels.take k).map (·.queries.length)).sum
  takes : pool.takes.size = k
  trees : ∃ (trees : List HashPool.Tree) (extra : List (HashPool.Claim K K)) (dead : List (K × Digest256))
    (node : ℕ → ℕ → ℕ → Digest256), HashPool.Opened (b.values[·]!) pool trees extra dead ∧
    (pool.nodes.toList.map HashPool.nodeModel).Perm (trees.flatMap fun t => HashPool.treeNodes t (node t.number)) ∧
    trees.map (·.number) = List.range (min k c.folds.length) ∧ ∀ t ∈ trees, TreeFits c t (node t.number)

/-- The sizes of the pool of a ladder are the sizes of its most units, its levels and its query slots. -/
theorem Ladder.pool_new {ladder : Ladder} {sizes : Universal.Merkle.Sizes} (h : ladder.pool = some sizes) :
    Universal.Merkle.Sizes.new sizes.units ladder.levels.length (ladder.levels.map (·.queries.length)).sum =
      some sizes := by
  unfold Universal.Whir.Ladder.pool at h
  obtain ⟨most, -, h⟩ := Option.bind_eq_some_iff.mp h
  have units : sizes.units = most := by
    unfold Universal.Merkle.Sizes.new at h
    by_cases fits : most < 2 ^ 31 ∧ ladder.levels.length ≤ 2 ^ 31
    · simp only [guard, fits, and_self, ↓reduceIte] at h
      cases h
      rfl
    · simp only [guard, fits, ↓reduceIte] at h
      simp at h
  rw [units]
  exact h

private theorem pathNodes_le {height count : ℕ} {positions xs : List ℕ} (length : xs.length = count)
    (same : ∀ x, x ∈ positions ↔ x ∈ xs) (inside : ∀ x ∈ positions, x < 2 ^ height) :
    (HashPool.pathNodes height positions).length ≤ HashPool.unionBound height count := by
  have eq : HashPool.pathNodes height positions = HashPool.pathNodes height xs := by
    unfold HashPool.pathNodes
    rw [distinctPositions_eq same]
  rw [eq, ← length]
  exact HashPool.pathNodes_length_le height xs fun x hx => inside x ((same x).mpr hx)

/-- After all levels of a ladder whose class `c` is one of its configs, the close of the pool records. -/
theorem EmptyPool.records {b : Builder} (hb : Allocated b) (zero : b.constants[(0 : UInt64)]? = some 0)
    {ladder : Ladder} (shape : LadderShape ladder) {sizes : Universal.Merkle.Sizes} (hsizes : ladder.pool = some sizes)
    {c : Config} (hc : c ∈ ladder.configs.flatten) {pool : Universal.Merkle.Pool}
    (h : EmptyPool c ladder.levels ladder.levels.length pool b) :
    Records b (pool.close sizes) (HashPool.Closed pool sizes) := by
  obtain ⟨trees, extra, dead, node, opened, units, numbers, fits⟩ := h.trees
  have new : Universal.Merkle.Sizes.new sizes.units pool.takes.size pool.gives.size = some sizes := by
    rw [h.takes, h.gives, List.take_length]
    exact Ladder.pool_new hsizes
  obtain ⟨top, -, length, -, prefixes, -⟩ := shape.top
  have folds : c.folds.length ≤ ladder.levels.length := length ▸ (prefixes c hc).1.length_le
  let U := fun i => HashPool.unionBound (classHeight c i) c.queries[i]!
  have each : ∀ t ∈ trees, (HashPool.pathNodes t.height t.positions).length ≤ U t.number := fun t ht => by
    obtain ⟨xs, length, same⟩ := (fits t ht).count
    simp only [U, ← (fits t ht).height]
    exact pathNodes_le length same (fits t ht).inside
  have size : (trees.map fun t => (HashPool.pathNodes t.height t.positions).length).sum ≤ sizes.units :=
    calc (trees.map fun t => (HashPool.pathNodes t.height t.positions).length).sum
        ≤ (trees.map fun t => U t.number).sum := List.sum_le_sum each
      _ = ((trees.map (·.number)).map U).sum := by rw [List.map_map]; rfl
      _ = classUnits c := by rw [numbers, Nat.min_eq_right folds]; rfl
      _ ≤ sizes.units := Ladder.pool_fits hsizes hc
  exact HashPool.pool_records hb zero pool sizes h.bound (HashPool.planned_of_labelled opened units
    (fun t ht => ⟨(fits t ht).deep, (fits t ht).inside⟩) (fun t ht => (fits t ht).nonempty)
    (fun t ht => (fits t ht).leaves) (fun t ht => (fits t ht).parents) size new)

end VerifierCircuit.Proof
