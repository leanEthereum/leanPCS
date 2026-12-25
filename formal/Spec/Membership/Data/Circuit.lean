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
def circuitUsedRows : Nat := 3899177

/-- `sigmaDigest` of the deployed circuit's padded wiring. -/
def circuitDigest : Bytes :=
  [0xbc, 0xc9, 0x4a, 0x6d, 0x0b, 0x4a, 0xc0, 0x68, 0x71, 0x1e, 0xf6, 0x17, 0x2a, 0xba, 0x2b, 0x24, 0xee, 0xc1, 0xd6, 0xe5, 0x83, 0x6e, 0x59, 0x05, 0x90, 0x04, 0xb6, 0x3d, 0x60, 0x47, 0x7a, 0x32]

/-- The deployed circuit's padded wiring, as the Lean builds it; a function of `()`: a compiled constant would be
evaluated when every program importing this module starts. -/
def circuitSigma (_ : Unit) : Array Nat := paddedSigma (membership logRows)

end Spec.Membership.Data

end
