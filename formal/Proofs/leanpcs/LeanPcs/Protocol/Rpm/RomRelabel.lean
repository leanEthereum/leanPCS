/-
  LeanPcs.Protocol.Rpm.RomRelabel

  Keccak-256 as a sponge kit of the transfer (`keccakKit`).
-/

module

public import LeanPcs.Protocol.Rpm.Game
public import LeanPcs.Protocol.Rpm.KitTransfer
import Common.RomComm
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Rpm.RomRelabel

@[expose] public section

/-!
# Keccak-256 as a kit

`keccakKit` and `keccakKit_laws` give Keccak-256 as the transfer reads it, a sponge kit on states
with a digest part of 32 bytes, and its laws. A cache of `Common`'s two byte oracles read on lanes
is upstream's `LeanVM.RpmVcv.cmap`.
-/

namespace LeanPcs.Protocol.Rpm
open LeanVM.Protocol

open LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open OracleComp OracleSpec

/-! ## Keccak-256 as a kit -/

/-- **Keccak-256, as the transfer reads it**: Keccak-256's padding, on states with a
digest part of 32 bytes. -/
def keccakKit : SpongeKit Digest256 Common.DigestBytes Common.KRest where
  pad := Common.keccakPadding
  state := LeanVM.RpmVcv.stateEquiv
  digest := LeanVM.RpmVcv.digestEquiv
  iv := Common.KState.zero
  NF := Common.keccakNF

instance : keccakKit.pad.Lawful := inferInstanceAs Common.keccakPadding.Lawful

instance : DecidablePred keccakKit.NF := inferInstanceAs (DecidablePred Common.keccakNF)

theorem keccakKit_laws : keccakKit.Laws :=
  ⟨LeanVM.RpmVcv.toRpm_zero, Common.not_keccakNF_of_pad, LeanVM.RpmVcv.keccakNF_of_keep⟩

end LeanPcs.Protocol.Rpm

end
