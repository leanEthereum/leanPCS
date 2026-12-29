module

public import Spec.Membership.Index

/-!
# ML-DSA-87's circuit: the deployed index commitment (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): the commitment of the wiring table of the circuit for OpenSSL's key
(`circuit::setup`, `2^23` rows, `2^25` words), its 40-byte root and its out-of-domain answer, a constant of the PIOP
contract's code. `lake exe mldsa-soundness-check` checks it is leanPCS's commitment with Keccak-f[1600] of the Lean's
index words (`Security.Mldsa.deployedIndexCheck`).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit.Data

open Spec.Field

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0xd4, 0x2e, 0xa9, 0x9b, 0xbd, 0x70, 0x21, 0x34, 0x30, 0x53, 0x76, 0x40, 0x83, 0x85, 0xde, 0x4a, 0xa2, 0x77, 0x4a, 0xc4, 0x58, 0xd0, 0x63, 0xc0, 0xbf, 0xf0, 0xcf, 0x4f, 0xfc, 0x85, 0x25, 0x8d, 0xf6, 0x84, 0xa8, 0x48, 0x78, 0x42, 0x85, 0x73]

/-- The index commitment's out-of-domain answer. -/
def indexOod : E :=
  E.ofLimbs (K.ofLane 0x7e1c6f744b1fafba) (K.ofLane 0x521802d7bf1bd1e4) (K.ofLane 0xcf63c75d16490901)

/-- **The deployed index commitment** (`circuit::setup`'s, of `build(&key, _)` for OpenSSL's key). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot, indexOod⟩

end Spec.Mldsa.Circuit.Data

end
