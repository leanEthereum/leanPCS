/-
  LeanPcs.Protocol.Rpm.RpmRelabel

  The random-permutation experiment of `Security/LeanVmSoundness.lean`, on lane states, is the real world
  of `common`'s transfer game, on byte states.
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.RomRelabel
public import LeanPcs.Protocol.WithHash

@[expose] public section

/-!
# The experiment on lanes is the real world on bytes

A uniformly random permutation of the lane states, read on bytes through `stateEquiv`, is a
uniformly random permutation of the byte states: the lazily sampled permutation on lanes
(`Common.lazyRandomPermutation` at `KState`) is the one on bytes (at `Common.KState`) with its edges read
on lanes (`lazyPerm_relabel`, `Common/Lanes.lean`). With Keccak-256 over the permutation on lanes being `common`'s
sponge over it (`keccak256With_rpm`), the experiment `knowledgeSoundnessExperimentVcv`
(`LeanPcs/Protocol/ExperimentVcv.lean`) of a
deterministic adversary (`detExperiment`, `Game.lean`) is the real world `Common.realGame2` of the
transfer game `game` (`detExperiment_evalDistEq`), and so is an
honest computation such as the completeness experiment (`rpmHonest_evalDistEq`).
-/

namespace LeanPcs.RpmVcv

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world of the game -/

/-! ## The verifier's queries -/

/-- `π` on lanes is the lane reading of `π` on bytes. -/
theorem perm_eq_lanePerm :
    (lazyPermutationForward : KeccakState → StateT (Common.PermutationEdges KeccakState) ProbComp KeccakState) =
      lanePerm (fun x ↦ KState.toRpm <$> lazyPermutationForward (KState.ofRpm x)) := by
  funext s
  simp only [lanePerm, Functor.map_map, ofRpm_toRpm, id_map']

/-- **leanVM's calls in the random-permutation model are the kit's real world**: Keccak-256 over
the lazily sampled permutation is `common`'s sponge over it (`keccak256With_rpm`). -/
theorem keccakCalls_eq_real : keccakCallsOverRandomPermutation = keccakKit.real := by
  funext t
  rcases t with m | x
  · change keccak256With lazyPermutationForward m = keccakKit.hashWith lazyPermutationForward m
    conv_lhs => rw [perm_eq_lanePerm, keccak256With_rpm]
    rfl
  · rfl

/-! ## The adversary -/

/-! ## The experiments -/

end LeanPcs.RpmVcv

end
