/-
  LeanPcs.Protocol.Rpm.RpmRelabel

  The two calls in the random-permutation model, on lane states, are the real world of the
  Keccak-256 kit, on byte states.
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.RomRelabel
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Rpm.RpmRelabel

@[expose] public section

/-!
# The calls on lanes are the real world on bytes

A uniformly random permutation of the lane states, read on bytes through upstream's
`LeanVM.RpmVcv.stateEquiv`, is a uniformly random permutation of the byte states: the lazily
sampled permutation on lanes is the one on bytes with its edges read on lanes (upstream's
    `LeanVM.RpmVcv.perm_eq_lanePerm`). With
Keccak-256 over the permutation on lanes being `Common`'s sponge over it (upstream's
`LeanVM.RpmVcv.keccak256With_rpm`), the two calls in the random-permutation model are the real
world of the Keccak-256 kit (`keccakCalls_eq_real`).
-/

namespace LeanPcs.Protocol.Rpm
open LeanVM.Protocol

open LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Compile
open LeanVM.Semantics (KeccakState)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The verifier's queries -/

/-- **The calls in the random-permutation model are the kit's real world**: Keccak-256 over
the lazily sampled permutation is `Common`'s sponge over it (`keccak256With_rpm`). -/
theorem keccakCalls_eq_real : LeanVM.keccakCallsOverRandomPermutation = keccakKit.real := by
  funext t
  rcases t with m | x
  · change keccak256With LeanVM.lazyPermutationForward m = keccakKit.hashWith LeanVM.lazyPermutationForward m
    conv_lhs => rw [LeanVM.RpmVcv.perm_eq_lanePerm, LeanVM.RpmVcv.keccak256With_rpm]
    rfl
  · rfl

end LeanPcs.Protocol.Rpm

end
