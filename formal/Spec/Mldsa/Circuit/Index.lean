module

public import Spec.Membership.Index

/-!
# ML-DSA-87's circuit: the deployed index commitment (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): the commitment of the wiring table of the circuit for OpenSSL's key
(`circuit::setup`, `2^22` rows, `2^24` words), its 40-byte root, a constant of the PIOP contract's code.
`lake exe mldsa-soundness-check` checks it is leanPCS's commitment with Keccak-f[1600] of the Lean's index words
(`Security.Mldsa.deployedIndexCheck`).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit.Data

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0x76, 0x38, 0x5b, 0x53, 0x02, 0xbd, 0xf9, 0x61, 0x51, 0x61, 0xdb, 0x6a, 0xed, 0x47, 0x7b, 0xc8, 0x59, 0x2e, 0xaf, 0x40, 0xd3, 0x39, 0xb9, 0x50, 0x3a, 0x97, 0xe9, 0x1e, 0x8a, 0xbb, 0x90, 0x34, 0x37, 0x5e, 0xbd, 0x75, 0x74, 0xb2, 0x60, 0x4f]

/-- **The deployed index commitment** (`circuit::setup`'s, of `build(&key, _)` for OpenSSL's key). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot⟩

end Spec.Mldsa.Circuit.Data

end
