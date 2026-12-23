module

public import Spec.Bytes

/-!
# `h40` and `pcs_statement`

`crates/evm_link/src/wire.rs` and `crates/pcs_claim/src/lean_pcs.rs` (`k320`), the EIP draft's `h40`:
`h40(tag, x) = keccak256(tag32 ‖ x ‖ 0x00) ‖ keccak256(tag32 ‖ x ‖ 0x01)[:8]`, `tag32` the tag then zeros to 32 bytes;
a claim's hash `h40("leanPCS-claim", c)` and a statement `h40("leanPCS-statement", h_1 ‖ … ‖ h_k)`. Each is
defined over a permutation `π` of the Keccak state (`…With`, the random-permutation model's form) and, by the frozen
name, at Keccak-f[1600].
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

section With

variable {m : Type → Type} [Monad m] (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- `K320(x) = keccak256(x ‖ 0x00) ‖ keccak256(x ‖ 0x01)[0..8]` over `π` (`lean_pcs::k320`). -/
def k320With (x : Bytes) : m Bytes := do
  let h0 ← keccak256With π (x ++ [0])
  let h1 ← keccak256With π (x ++ [1])
  pure (h0 ++ h1.take 8)

/-- `h40(tag, x) = K320(tag32 ‖ x)` over `π` (`wire::h40`). -/
def h40With (tag x : Bytes) : m Bytes := k320With π (tag32 tag ++ x)

/-- A claim's hash `h40("leanPCS-claim", claim)` over `π`, of its complete encoding (`wire::claim_hash`). -/
def claimHashWith (claim : Bytes) : m Bytes := h40With π claimTag claim

/-- The statement of claims' hashes `h40("leanPCS-statement", h_1 ‖ … ‖ h_k)` over `π`
(`wire::statement_of_hashes`; the Rust panics outside `1 ≤ k ≤ 16`, which `Frame.blockProves` checks). -/
def statementOfHashesWith (hashes : List Bytes) : m Bytes := h40With π statementTag hashes.flatten

/-- The EIP draft's `pcs_statement(claims)` over `π`: the statement of each claim's hash, in order, duplicates kept
(`wire::pcs_statement`). -/
def pcsStatementWith (claims : List Bytes) : m Bytes := do
  statementOfHashesWith π (← claims.mapM (claimHashWith π))

end With

/-- `K320` at Keccak-f[1600]. -/
def k320 (x : Bytes) : Bytes := Id.run (k320With keccakPerm x)

/-- `h40` at Keccak-f[1600]. -/
def h40 (tag x : Bytes) : Bytes := Id.run (h40With keccakPerm tag x)

/-- A claim's hash at Keccak-f[1600]. -/
def claimHash (claim : Bytes) : Bytes := Id.run (claimHashWith keccakPerm claim)

/-- The statement of claims' hashes at Keccak-f[1600]. -/
def statementOfHashes (hashes : List Bytes) : Bytes := Id.run (statementOfHashesWith keccakPerm hashes)

/-- `pcs_statement` at Keccak-f[1600]. -/
def pcsStatement (claims : List Bytes) : Bytes := Id.run (pcsStatementWith keccakPerm claims)

/-- `h40` is the EIP draft's formula. -/
theorem h40_eq (tag x : Bytes) :
    h40 tag x = keccak256 (tag32 tag ++ x ++ [0]) ++ (keccak256 (tag32 tag ++ x ++ [1])).take 8 := rfl

/-- `pcs_statement` is the statement of the claims' hashes. -/
theorem pcsStatement_eq (claims : List Bytes) :
    pcsStatement claims = h40 statementTag (claims.map claimHash).flatten := by
  have hmap : (claims.mapM (claimHashWith keccakPerm) : Id (List Bytes)) = pure (claims.map claimHash) := by
    induction claims with
    | nil => rfl
    | cons c cs ih => rw [List.mapM_cons, ih]; rfl
  unfold pcsStatement pcsStatementWith
  rw [hmap]
  rfl

/-- info: 'Spec.Frame.h40_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms h40_eq

/-- info: 'Spec.Frame.pcsStatement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pcsStatement_eq

end Spec.Frame

end
