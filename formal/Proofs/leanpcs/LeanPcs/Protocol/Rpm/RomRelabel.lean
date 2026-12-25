/-
  LeanPcs.Protocol.Rpm.RomRelabel

  Keccak-256 as a sponge kit of the transfer (`keccakKit`), and a cache of `LeanPcs.Common`'s byte
  oracles read on lanes (`cmap`).
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.KitTransfer
import LeanPcs.Common.RomComm
public import LeanPcs.Protocol.WithHash

@[expose] public section

/-!
# Keccak-256 as a kit, and the byte oracles' caches on lanes

* `keccakKit`, `keccakKit_laws`: Keccak-256 as the transfer reads it, a sponge kit on states with a
  digest part of 32 bytes, and its laws.
* `cmap_inl`, `cmap_inr`: a cache of `LeanPcs.Common`'s two byte oracles read on lanes (`cmap`).
-/

namespace LeanPcs.RpmVcv

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec

/-! ## Keccak-256 as a kit -/

/-- **Keccak-256, as the transfer reads it**: Keccak-256's padding, on states with a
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

end LeanPcs.RpmVcv

end
