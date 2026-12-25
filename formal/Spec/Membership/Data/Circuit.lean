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
def circuitUsedRows : Nat := 3878615

/-- `sigmaDigest` of the deployed circuit's padded wiring. -/
def circuitDigest : Bytes :=
  [0x29, 0xfd, 0x50, 0xdc, 0x8d, 0xf8, 0xf5, 0x41, 0x4c, 0xbb, 0x24, 0x51, 0x1f, 0x11, 0x03, 0x0d, 0xb1, 0xba, 0x91, 0xda, 0xb9, 0x7d, 0xd5, 0xd9, 0x3c, 0x72, 0x2e, 0x3e, 0x4e, 0x77, 0x51, 0x74]

/-- The deployed circuit's padded wiring, as the Lean builds it; a function of `()`: a compiled constant would be
evaluated when every program importing this module starts. -/
def circuitSigma (_ : Unit) : Array Nat := paddedSigma (membership logRows)

end Spec.Membership.Data

end
