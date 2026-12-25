/-
  LeanPcs.Protocol.Rpm.RomRelabel

  The random oracles of `common` (on bytes) against those of
  `LeanPcs/Protocol/Rom/Statement.lean` (on lanes): a computation read through the bijections of
  `common`'s `Common/Lanes.lean` has the same distribution, the caches related by `cmap`; and the
  query count of the transfer's random-oracle adversary.
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.KitTransfer
import LeanPcs.Common.RomComm
public import LeanPcs.Protocol.WithHash

@[expose] public section

/-!
# Relabelling the random oracles

* `run'_toRHF`: the verifier's queries read on bytes, against `common`'s two random oracles,
  give the verifier's outputs against the two random oracles of `Rom/Statement.lean`, the starting
  caches related by `cmap`.
* `run_ofRHF`: a computation on `common`'s oracles, its queries read on lanes, against the
  random oracles of `Rom/Statement.lean` (with coins), is the computation against `common`'s, its
  final cache read through `cmap`.
* `isWeightBound_romAdv`: the random-oracle adversary of the transfer (`romAdv`) makes at most
  one oracle query per query of the adversary to `π` or `π⁻¹`.
-/

namespace LeanPcs.RpmVcv

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec

/-! ## leanVM's Keccak-256 as a kit -/

/-- **leanVM's Keccak-256, as the transfer reads it**: Keccak-256's padding, on states with a
digest part of 32 bytes. -/
def keccakKit : SpongeKit Digest256 Common.DigestBytes Common.KRest where
  pad := Common.keccakPadding
  state := stateEquiv
  digest := digestEquiv
  iv := Common.KState.zero
  NF := Common.keccakNF

instance : keccakKit.pad.Lawful := inferInstanceAs Common.keccakPadding.Lawful

instance : DecidablePred keccakKit.NF := inferInstanceAs (DecidablePred Common.keccakNF)

theorem keccakKit_laws : keccakKit.Laws :=
  ⟨toRpm_zero, Common.not_keccakNF_of_pad, keccakNF_of_keep⟩

/-! ## Caches -/

@[simp] theorem cmap_inl (c : HFS.QueryCache) (m : Bytes) :
    cmap c (.inl m) = (c (.inl m)).map Digest256.ofRpm := rfl

@[simp] theorem cmap_inr (c : HFS.QueryCache) (s : KeccakState) :
    cmap c (.inr s) = (c (.inr (KState.toRpm s))).map KState.ofRpm := rfl

/-! ## The verifier's queries read on bytes -/

/-! ## Byte-oracle computations read on lanes -/

/-! ## The query count of the random-oracle adversary -/

end LeanPcs.RpmVcv

end
