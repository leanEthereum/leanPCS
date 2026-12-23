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

open LeanVM.Parameters

/-- The index commitment's root. -/
def indexRoot : Bytes := List.replicate 40 0

/-- The index commitment's out-of-domain answer. -/
def indexOod : E := E.ofLimbs (K.ofLane 0) (K.ofLane 0) (K.ofLane 0)

/-- **The deployed index commitment** (`Index::new(&HalfCircuit::of(&membership())).commitment()`). -/
def indexCommitment : LeanPcs.Commitment := ⟨LeanPcs.digestOfBytes indexRoot, indexOod⟩

end Spec.Membership.Data

end
