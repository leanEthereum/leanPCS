module

public import PcsUse.Zk.Step.FreshOod
public import LeanVM.Pcs.Zk.Step.FreshRoot

/-!
# The root of a planted tree is a fresh answer of `H`

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/FreshRoot.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

A planted tree (`plantLevels`) draws uniform leaf digests and hashes the nodes above them through
the random oracle `H`. Its root is a fresh uniform answer of `H`, written last in the cache,
unless the pair of its two children was asked before; and so on down the rightmost path: the last
node of a level is fresh unless the last pair of the level below was asked before, and the last
leaf is a fresh draw.

* `hashRun`, `levelsRun`: the run of the hashes of a level and of the levels above it, on the
  cache alone (`runS_mapM_hash`, `runS_levelsH`); `runS_plantLevels`: the run of a planted tree.
* `LastGood`: the last pair of a level was not asked, by the cache or by the pairs before it.
* `levelsRun_root_le`: from such a level, an event of the root and the cache has at most its
  probability at a fresh uniform root, plus `(M + 1) / 2^320` for each level above the first,
  where the cache holds at most `M` answers before the root's.
* `plantRun_root_le`: the same for the planted tree, one more term for the leaves.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Draws with small point probabilities -/

/-! ## The hashes of a level, on the cache -/

/-- Calls of SHAKE256-320 in the game are `hashRun` at their inputs of the hash, the simulator
untouched. -/
theorem runS_mapM_hash {ι : Type} (key : ι → Bytes) (s : RomSim) :
    ∀ (l : List ι) (c : RomCache), runS (l.mapM fun j ↦ lazyOps.hash (key j)) s c =
      (fun r ↦ ((r.1.map digest320Equiv.symm, s), r.2)) <$>
        hashRun (l.map fun j ↦ hKey (key j)) c
  | [], c => by simp [hashRun, runS_pure]
  | j :: l, c => by
    rw [List.mapM_cons, runS_bind, runS_hash]
    simp only [bind_map_left, bind_pure_comp, runS_map, runS_mapM_hash key s l, List.map_cons,
      hashRun, map_bind, Functor.map_map]

/-! ## The levels, on the cache -/

/-- The levels of a tree in the game are `levelsRun`, the simulator untouched. -/
theorem runS_levelsH (s : RomSim) : ∀ (k : Nat) (level : Array Digest320) (c : RomCache),
    runS (levelsH lazyOps.hash k level) s c = (fun t ↦ ((t.1, s), t.2)) <$> levelsRun k level c
  | 0, level, c => by simp [levelsH, levelsRun, runS_pure]
  | k + 1, level, c => by
    have e : (Array.range (2 ^ k)).mapM (fun j ↦ hashPairH lazyOps.hash
        (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) =
        List.toArray <$> (List.range (2 ^ k)).mapM fun j ↦ lazyOps.hash (pairBytes level j) := by
      rw [Array.mapM_eq_mapM_toList, Array.toList_range]
      rfl
    have ek : (fun j ↦ hKey (pairBytes level j)) = pairKey level := rfl
    rw [levelsH, e, runS_bind, runS_map, runS_mapM_hash, ek]
    simp only [bind_map_left, Functor.map_map, runS_map, runS_levelsH s k, levelsRun,
      map_bind, bind_pure_comp]

/-- Coins drawn in a row in the game are drawn as they are, the states untouched. -/
theorem runS_mapM_liftCoins {α ι : Type} (coins : Rpm.Coins α) (s : RomSim) (c : RomCache) :
    ∀ l : List ι, runS (l.mapM fun _ ↦ lazyOps.lift (Rpm.liftCoins coins)) s c =
      (fun as ↦ ((as, s), c)) <$> l.mapM fun _ ↦ coins.toProbComp
  | [] => by simp [runS_pure]
  | j :: l => by
    rw [List.mapM_cons, runS_bind, runS_liftCoins]
    simp only [bind_map_left, bind_pure_comp, runS_map, runS_mapM_liftCoins coins s c l,
      List.mapM_cons, map_bind, Functor.map_map]

/-- **The run of a planted tree**: uniform leaf digests, then the levels above them on the cache,
the simulator untouched. -/
theorem runS_plantLevels (height : Nat) (s : RomSim) (c : RomCache) :
    runS (plantLevels lazyOps height) s c =
      (fun t ↦ ((t.1.toArray, s), t.2)) <$>
        (((List.range (2 ^ height)).mapM fun _ ↦ uniformDigest.toProbComp) >>= fun leaves ↦
          levelsRun height leaves.toArray c) := by
  rw [plantLevels, Array.mapM_eq_mapM_toList, Array.toList_range, runS_bind, runS_map,
    runS_mapM_liftCoins]
  simp only [bind_map_left, Functor.map_map, runS_map, runS_levelsH, bind_pure_comp, map_bind]

/-! ## The root -/

omit [ZkLayout] in
/-- **The next level's last pair is new**: after the hashes of a level's pairs but its last, the
next level, the last pair's answer drawn, has its own last pair asked before with probability at
most `(M + 1) / 2^320`, the cache holding at most `M + 1` answers. -/
theorem prEvent_not_lastGood_le {M k : Nat} {level : Array Digest320} {L : List HFS.Domain}
    {r : List Common.DigestBytes320 × RomCache}
    (hLr : KeysWithin r.2 (L ++ ((List.range (2 ^ (k + 1) - 1)).map (pairKey level)).map Sum.inl))
    (hlen : r.1.length = 2 ^ (k + 1) - 1) (hM : L.length + 2 ^ (k + 1 + 1) ≤ M + 2) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ LastGood
        (r.2.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d)
        ((r.1 ++ [d]).map digest320Equiv.symm).toArray k] ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
  have hp2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; omega
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans
    ((prEvent_mem_list_le_of_point _ prEvent_uniform_sDigest_eq
      ((lastKey_injective (r.1.map digest320Equiv.symm) k).comp
        digest320Equiv.symm.injective)
      ((Sum.inl (pairKey level (2 ^ (k + 1) - 1)) ::
        (L ++ ((List.range (2 ^ (k + 1) - 1)).map (pairKey level)).map Sum.inl)) ++
        (List.range (2 ^ k - 1)).map fun j ↦
          Sum.inl (pairKey (r.1.map digest320Equiv.symm).toArray j))).trans ?_)
  · rw [List.map_append, List.map_cons, List.map_nil] at hd
    exact mem_of_not_lastGood
      (hLr.cacheQuery (.inl (pairKey level (2 ^ (k + 1) - 1))) d)
      (by rw [List.length_map]; omega) hd
  · rw [one_div, div_eq_mul_inv]
    gcongr
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range]
    omega

end LeanPcs.Zk.Masked

end
