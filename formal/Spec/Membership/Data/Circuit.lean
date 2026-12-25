module

public import Spec.Membership.Half

/-!
# Membership: the circuit's data (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the rows the deployed circuit (`circuit::membership`, `2^22` rows) uses, and
the digest of its padded wiring (`half::padded_sigma`), which `lake exe membership-data-check` checks the Lean's
`paddedSigma (membership logRows)` against.
-/

@[expose] public section

namespace Spec.Membership.Data

/-- The rows the deployed circuit uses. -/
def circuitUsedRows : Nat := 4012481

/-- `sigmaDigest` of the deployed circuit's padded wiring. -/
def circuitDigest : Bytes :=
  [0xe6, 0x9b, 0x90, 0x09, 0x3d, 0x14, 0x50, 0x2b, 0xb6, 0x1d, 0x8c, 0xee, 0x6d, 0x9e, 0x09, 0xa0, 0xbc, 0x27, 0xb3, 0x17, 0xb5, 0x37, 0x67, 0xf0, 0x06, 0xdb, 0x85, 0x74, 0x79, 0xa3, 0x31, 0xb3]

/-- The deployed circuit's padded wiring, as the Lean builds it; a function of `()`: a compiled constant would be
evaluated when every program importing this module starts. -/
def circuitSigma (_ : Unit) : Array Nat := paddedSigma (membership logRows)

end Spec.Membership.Data

end
