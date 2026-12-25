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
  [0xbe, 0xd6, 0xd5, 0xa7, 0x5f, 0x26, 0x8b, 0x14, 0xb7, 0x91, 0xd0, 0xf0, 0xda, 0x09, 0x03, 0x7a, 0x58, 0xac, 0x6b, 0x16, 0x8b, 0x68, 0xa5, 0x75, 0x5e, 0xf7, 0xa6, 0x7e, 0x87, 0xfb, 0x94, 0x85, 0x0f, 0xf6, 0x68, 0x82, 0xe2, 0xdf, 0xcf, 0x33]

/-- The index commitment's out-of-domain answer. -/
def indexOod : E :=
  E.ofLimbs (K.ofLane 0x137738e9ad791198) (K.ofLane 0x2a6e36e3d6a36a04) (K.ofLane 0xd4a3b6ebcb8db47f)

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot, indexOod⟩

end Spec.Membership.Data

end
