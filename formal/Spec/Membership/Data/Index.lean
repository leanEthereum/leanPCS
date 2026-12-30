module

public import Spec.Membership.Index

/-!
# Membership: the deployed index commitment (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the commitment of the membership circuit's wiring table (`2^22` rows), its
40-byte root, a constant of the deployed contract's code.
-/

@[expose] public section

namespace Spec.Membership.Data

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0x77, 0xf9, 0xf4, 0xca, 0xd7, 0x6c, 0x90, 0x24, 0xdb, 0x02, 0xcf, 0x9e, 0xc7, 0x42, 0xdb, 0x91, 0xd0, 0x9c, 0xe6, 0xb5, 0x22, 0xc5, 0xd0, 0xce, 0xe3, 0xc8, 0xe2, 0x03, 0xd0, 0x7c, 0x2e, 0x4a, 0x24, 0xc0, 0xd4, 0x60, 0x0e, 0xde, 0x6d, 0x6c]

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot⟩

end Spec.Membership.Data

end
