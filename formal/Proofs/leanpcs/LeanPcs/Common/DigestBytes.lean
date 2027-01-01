module

public import LeanPCS.Spec.Keccak

@[expose] public section

/-!
# A digest as 32 bytes

The proofs' random oracle answers Keccak-256 as `32` bytes (`LeanPcs.Common.DigestBytes`); the statement's
digest is four 64-bit words (`Spec.Keccak.Digest256`), whose bytes `Digest256.toBytes` lists, the
statement's `digestBytes` as a vector.
-/

namespace LeanPcs.Common

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

end LeanPcs.Common

end
