module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.PoolFits

/-! # The pool sizes of a range against the trees of each class

The units of the pool of a range are the largest union bound of the trees of a class (`Ladder.pool`). The trees of a
class are the trees of its stock ladder (`ladderTrees`), so the union bound of a class is its pool size of the table
(`poolSize`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash (digestHalves)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

/-- The union bound of the trees of the class `c`. -/
def classUnits (c : Config) : Nat :=
  ((List.range c.folds.length).map fun i => HashPool.unionBound (classHeight c i) c.queries[i]!).sum

/-- The sizes of the pool of a ladder are its units, one root for each level and one entry for each query slot. -/
theorem Ladder.pool_new {ladder : Ladder} {sizes : Universal.Merkle.Sizes} (h : ladder.pool = some sizes) :
    Universal.Merkle.Sizes.new sizes.units ladder.levels.length (ladder.levels.map (·.queries.length)).sum =
      some sizes := by
  unfold Universal.Whir.Ladder.pool at h
  obtain ⟨units, -, h⟩ := Option.bind_eq_some_iff.mp h
  have e := h
  unfold Universal.Merkle.Sizes.new at e
  by_cases fits : units < 2 ^ 31 ∧ (List.length ladder.levels ≤ 2 ^ 31)
  · simp only [fits, guard, and_self, ↓reduceIte] at e
    cases e
    exact h
  · simp only [guard, fits, ↓reduceIte] at e
    simp at e

/-- The units of the pool of the ladder hold the trees of each class of the range. -/
theorem Ladder.pool_fits {ladder : Ladder} {sizes : Universal.Merkle.Sizes} (h : ladder.pool = some sizes)
    {c : Config} (hc : c ∈ ladder.configs.flatten) : classUnits c ≤ sizes.units := by
  unfold Universal.Whir.Ladder.pool at h
  obtain ⟨units, hmax, h⟩ := Option.bind_eq_some_iff.mp h
  unfold Universal.Merkle.Sizes.new at h
  by_cases fits : units < 2 ^ 31 ∧ (List.length ladder.levels ≤ 2 ^ 31)
  · simp only [fits, guard, and_self, ↓reduceIte] at h
    cases h
    exact (List.max?_eq_some_iff.mp hmax).2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · simp only [guard, fits, ↓reduceIte] at h
    simp at h

private theorem units_trees (logN : Nat) : ∀ (levels : List Whir.Level) (k : Nat),
    ((List.range levels.length).map fun i => HashPool.unionBound
      (logN - (k + ((levels.map (·.fold)).take (i + 1)).sum) + (levels.map (·.logInvRate))[i]!)
      (levels.map (·.queries))[i]!).sum =
    ((HashPool.ladderTrees logN k levels).map fun (h, q) => HashPool.unionBound h q).sum
  | [], _ => rfl
  | l :: levels, k => by
    rw [List.length_cons, List.range_succ_eq_map, HashPool.ladderTrees]
    simp only [List.map_cons, List.sum_cons, List.map_map]
    rw [← units_trees logN levels (k + l.fold)]
    congr 1
    · simp [levelHeight, Nat.sub_sub]
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      simp [List.take_succ_cons, Nat.add_assoc]

/-- The union bound of a class is its pool size of the table. -/
theorem classUnits_poolSize {c : Config} {r : Nat} (h : Whir.ladder c.logN r = some c.levels) :
    classUnits c = HashPool.poolSize c.logN r := by
  simp only [HashPool.poolSize, h]
  rw [← units_trees c.logN c.levels 0]
  simp [classUnits, classHeight, classMu, Universal.Whir.Config.folds, Universal.Whir.Config.queries,
    Universal.Whir.Config.logInvRates]

end VerifierCircuit.Proof
