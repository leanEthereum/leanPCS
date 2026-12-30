module

public import Spec.Membership.Index

/-!
# ML-DSA-87's circuit: the deployed index commitment (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): the commitment of the wiring table of the circuit for OpenSSL's key
(`circuit::setup`, `2^23` rows, `2^25` words), its 40-byte root, a constant of the PIOP contract's code.
`lake exe mldsa-soundness-check` checks it is leanPCS's commitment with Keccak-f[1600] of the Lean's index words
(`Security.Mldsa.deployedIndexCheck`).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit.Data

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0xc9, 0x00, 0x88, 0x07, 0xaa, 0x06, 0xfd, 0xc2, 0x80, 0x18, 0x96, 0x54, 0xcc, 0xa5, 0x7f, 0x86, 0x5b, 0xaa, 0x7e, 0x23, 0x1e, 0xe2, 0x9e, 0x15, 0xe0, 0xf5, 0xae, 0xfb, 0x17, 0x8e, 0x86, 0xc5, 0x7e, 0x4a, 0xef, 0x33, 0x00, 0x86, 0x55, 0x75]

/-- **The deployed index commitment** (`circuit::setup`'s, of `build(&key, _)` for OpenSSL's key). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot⟩

end Spec.Mldsa.Circuit.Data

end
