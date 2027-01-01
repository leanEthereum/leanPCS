module

public import LeanPCS.Spec.Membership.Index

/-!
# ML-DSA-87's circuit: the deployed index commitment (generated)

Written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs` (`LEAN_WRITE=1`; checked by
`mldsa_circuit_data_is_current`): the commitment of the wiring table of the circuit for OpenSSL's key
(`circuit::setup`, `2^22` rows, `2^24` words), its 40-byte root, a constant of the PIOP contract's code.
`lake exe mldsa-soundness-check` checks it is leanPCS's commitment with Keccak-f[1600] of the Lean's index words
(`Security.Mldsa.deployedIndexCheck`).
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit.Data

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0xc3, 0x1e, 0x58, 0x5f, 0xce, 0x54, 0xad, 0x9a, 0x84, 0x63, 0xfb, 0x9e, 0x58, 0x20, 0x09, 0xd7, 0x29, 0xd2, 0x57, 0x42, 0x92, 0x26, 0xe3, 0x81, 0xb3, 0xc7, 0x22, 0xc3, 0x40, 0x6e, 0xf8, 0x8a, 0xee, 0xfc, 0xf3, 0x80, 0x57, 0x89, 0x5a, 0xd6]

/-- **The deployed index commitment** (`circuit::setup`'s, of `build(&key, _)` for OpenSSL's key). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot⟩

end LeanPCS.Spec.Mldsa.Circuit.Data

end
