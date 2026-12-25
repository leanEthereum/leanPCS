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
  [0x91, 0xe1, 0xf1, 0x09, 0x7f, 0x27, 0xc3, 0x81, 0xab, 0xa4, 0x56, 0x38, 0x3d, 0x09, 0x4c, 0x53, 0x30, 0x63, 0x4f, 0x75, 0x82, 0xf2, 0xf5, 0x77, 0xd6, 0x16, 0x3c, 0x8a, 0x53, 0xe4, 0x7c, 0xe1, 0xe6, 0x90, 0xab, 0xf4, 0x0c, 0x96, 0xe8, 0xe1]

/-- The index commitment's out-of-domain answer. -/
def indexOod : E :=
  E.ofLimbs (K.ofLane 0xa13e08e08905ecaa) (K.ofLane 0x03e670f569835b34) (K.ofLane 0x868eacf7946a73c7)

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes indexRoot, indexOod⟩

end Spec.Membership.Data

end
