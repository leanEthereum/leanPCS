module

public import LeanPCS.Spec.Membership.Index

/-!
# Membership: the deployed index commitment (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the commitment of the membership circuit's wiring table (`2^22` rows), its
40-byte root, a constant of the deployed contract's code.
-/

@[expose] public section

namespace LeanPCS.Spec.Membership.Data

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0xb7, 0x41, 0x93, 0x57, 0xc9, 0x3d, 0xb1, 0xec, 0x3f, 0x4e, 0xbc, 0xd4, 0x1b, 0x11, 0x6d, 0xc8, 0xf2, 0x1a, 0xcf, 0x7d, 0xd0, 0x18, 0x4f, 0x1d, 0x1f, 0xb8, 0xae, 0x56, 0xa7, 0xcf, 0x0d, 0x04, 0x00, 0xff, 0x90, 0x72, 0x27, 0xdc, 0x96, 0x9b]

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot⟩

end LeanPCS.Spec.Membership.Data

end
