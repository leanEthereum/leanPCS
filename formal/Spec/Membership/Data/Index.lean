module

public import Spec.Membership.Index

/-!
# Membership: the deployed index commitment (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the commitment of the membership circuit's wiring table (`2^22` rows), its
40-byte root and its out-of-domain answer, a constant of the deployed contract's code.
-/

@[expose] public section

namespace Spec.Membership.Data

open Spec.Field

/-- The index commitment's root. -/
def indexRoot : Bytes :=
  [0x1c, 0x08, 0x01, 0x78, 0x3c, 0x34, 0x23, 0x4c, 0x0a, 0x55, 0xe2, 0x5f, 0x2f, 0x4b, 0x2c, 0x03, 0xef, 0xf2, 0xdc, 0xe5, 0xb4, 0x3a, 0x6c, 0x82, 0xd9, 0x82, 0xf5, 0xdb, 0x9b, 0x04, 0x07, 0xc4, 0x0d, 0x4c, 0xbf, 0xe1, 0x6d, 0xe7, 0xa0, 0xbf]

/-- The index commitment's out-of-domain answer. -/
def indexOod : E :=
  E.ofLimbs (K.ofLane 0x72c33c82831f997a) (K.ofLane 0x86eba8ee791b6e3a) (K.ofLane 0xa76ead185bad5562)

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot, indexOod⟩

end Spec.Membership.Data

end
