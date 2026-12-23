module

public import Spec.Bytes

/-!
# `h40` and `pcs_statement`

`crates/evm_link/src/wire.rs` and `crates/pcs_claim/src/lean_pcs.rs` (`k320`), the EIP draft's `h40`:
`h40(tag, x) = keccak256(tag32 ‖ x ‖ 0x00) ‖ keccak256(tag32 ‖ x ‖ 0x01)[:8]`, `tag32` the tag then zeros to 32 bytes;
a claim's hash `h40("leanPCS-claim", c)` and a statement `h40("leanPCS-statement", h_1 ‖ … ‖ h_k)`.
-/

@[expose] public section

namespace Spec.Frame

/-- The bytes of `h40`: a claim's hash, a statement (`H40_BYTES`). -/
def h40Bytes : Nat := 40

/-- The bytes of `h40`'s tag as hashed (`TAG_BYTES`). -/
def tagBytes : Nat := 32

/-- The EIP draft's `MAX_PCS_CLAIMS_PER_STATEMENT`. -/
def maxPcsClaimsPerStatement : Nat := 16

/-- The tag of a claim's hash (`CLAIM_TAG`). -/
def claimTag : Bytes := ascii "leanPCS-claim"

/-- The tag of a statement (`STATEMENT_TAG`). -/
def statementTag : Bytes := ascii "leanPCS-statement"

/-- A tag of at most 32 bytes, then zeros to 32 bytes (`tag32`). -/
def tag32 (tag : Bytes) : Bytes := tag.take tagBytes ++ List.replicate (tagBytes - tag.length) 0

/-- `K320(m) = keccak256(m ‖ 0x00) ‖ keccak256(m ‖ 0x01)[0..8]` (`lean_pcs::k320`). -/
def k320 (m : Bytes) : Bytes := keccak256 (m ++ [0]) ++ (keccak256 (m ++ [1])).take 8

/-- `h40(tag, x) = K320(tag32 ‖ x)` (`wire::h40`). -/
def h40 (tag x : Bytes) : Bytes := k320 (tag32 tag ++ x)

/-- A claim's hash, of its complete encoding (`wire::claim_hash`). -/
def claimHash (claim : Bytes) : Bytes := h40 claimTag claim

/-- The statement of claims' hashes, in order (`wire::statement_of_hashes`; the Rust panics outside
`1 ≤ k ≤ 16`, which `Frame.blockProves` checks). -/
def statementOfHashes (hashes : List Bytes) : Bytes := h40 statementTag hashes.flatten

/-- The EIP draft's `pcs_statement(claims)`: the statement of each claim's hash, in order, duplicates kept
(`wire::pcs_statement`). -/
def pcsStatement (claims : List Bytes) : Bytes := statementOfHashes (claims.map claimHash)

end Spec.Frame

end
