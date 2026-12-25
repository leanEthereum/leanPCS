/-
  LeanPcs.Protocol.Rpm.RpmRelabel

  The two calls in the random-permutation model, on lane states, are the real world of the
  Keccak-256 kit, on byte states.
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.RomRelabel
public import LeanPcs.Protocol.WithHash

@[expose] public section

/-!
# The calls on lanes are the real world on bytes

A uniformly random permutation of the lane states, read on bytes through `stateEquiv`, is a
uniformly random permutation of the byte states: the lazily sampled permutation on lanes is the one
on bytes with its edges read on lanes (`perm_eq_lanePerm`; `lazyPerm_relabel`,
`LeanPcs.Common.Lanes`). With Keccak-256 over the permutation on lanes being `LeanPcs.Common`'s
sponge over it (`keccak256With_rpm`), the two calls in the random-permutation model are the real
world of the Keccak-256 kit (`keccakCalls_eq_real`).
-/

namespace LeanPcs.RpmVcv

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The verifier's queries -/

/-- `π` on lanes is the lane reading of `π` on bytes. -/
theorem perm_eq_lanePerm :
    (lazyPermutationForward : KeccakState → StateT (Common.PermutationEdges KeccakState) ProbComp KeccakState) =
      lanePerm (fun x ↦ KState.toRpm <$> lazyPermutationForward (KState.ofRpm x)) := by
  funext s
  simp only [lanePerm, Functor.map_map, ofRpm_toRpm, id_map']

/-- **The calls in the random-permutation model are the kit's real world**: Keccak-256 over
the lazily sampled permutation is `LeanPcs.Common`'s sponge over it (`keccak256With_rpm`). -/
theorem keccakCalls_eq_real : keccakCallsOverRandomPermutation = keccakKit.real := by
  funext t
  rcases t with m | x
  · change keccak256With lazyPermutationForward m = keccakKit.hashWith lazyPermutationForward m
    conv_lhs => rw [perm_eq_lanePerm, keccak256With_rpm]
    rfl
  · rfl

end LeanPcs.RpmVcv

end
