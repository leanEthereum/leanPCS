module

public import LeanPCS.Spec.Membership.Half

/-!
# Membership: the circuit's data (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the rows the deployed circuit (`circuit::membership`, `2^22` rows) uses, and
the digest of its padded wiring (`half::padded_sigma`), which `lake exe membership-data-check` checks the Lean's
`paddedSigma (membership logRows)` against.
-/

@[expose] public section

namespace LeanPCS.Spec.Membership.Data

/-- The rows the deployed circuit uses. -/
def circuitUsedRows : Nat := 3899810

/-- `sigmaDigest` of the deployed circuit's padded wiring. -/
def circuitDigest : Bytes :=
  [0xcb, 0x5c, 0x94, 0xd2, 0xa9, 0xa3, 0x44, 0x0a, 0xdd, 0xdc, 0x87, 0xe5, 0x39, 0x78, 0xfc, 0xb2, 0x76, 0x8a, 0x63, 0x1d, 0xe9, 0x03, 0x58, 0x81, 0xbe, 0x4f, 0x82, 0x20, 0x89, 0x9d, 0x1f, 0x83]

/-- The deployed circuit's padded wiring, as the Lean builds it; a function of `()`: a compiled constant would be
evaluated when every program importing this module starts. -/
def circuitSigma (_ : Unit) : Array Nat := paddedSigma (membership logRows)

end LeanPCS.Spec.Membership.Data

end
