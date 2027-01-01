module

public import LeanPCS.Spec.Bytes

/-!
# `h40` and `pcs_statement`

`crates/evm_link/src/wire.rs` (`h40`) and `crates/upstream/lean_pcs/verifier/src/statement.rs` (`h40`), the EIP
draft's `h40`: `h40(tag, x) = SHAKE256(tag32 ‖ x)`, its first 40 bytes (`Spec.LeanPcs.shake256_320With`, leanPCS's
tree hash), `tag32` the tag then zeros to 32 bytes; a claim's hash `h40("leanPCS-claim", c)` and a statement
`h40("leanPCS-statement", h_1 ‖ … ‖ h_k ‖ k)`, the count `k` one byte (`statementInput`). Each is defined over a
permutation `π` of the Keccak state (`…With`, the random-permutation model's form) and, by the frozen name, at
Keccak-f[1600].
-/

@[expose] public section

namespace LeanPCS.Spec.Frame

/-- The bytes of `h40`: a claim's hash, a statement (`H40_BYTES`). -/
def h40Bytes : Nat := 40

/-- The bytes of `h40`'s tag as hashed (`TAG_BYTES`). -/
def tagBytes : Nat := 32

/-- The EIP draft's `MAX_PCS_CLAIMS_PER_STATEMENT`. -/
def maxPcsClaimsPerStatement : Nat := 64

/-- The tag of a claim's hash (`CLAIM_TAG`). -/
def claimTag : Bytes := ascii "leanPCS-claim"

/-- The tag of a statement (`STATEMENT_TAG`). -/
def statementTag : Bytes := ascii "leanPCS-statement"

/-- A tag of at most 32 bytes, then zeros to 32 bytes (`tag32`; the Rust asserts the length, this truncates a longer
tag: both tags used are shorter). -/
def tag32 (tag : Bytes) : Bytes := tag.take tagBytes ++ List.replicate (tagBytes - tag.length) 0

/-- `tag32 tag` has `32` bytes. -/
theorem tag32_length (tag : Bytes) : (tag32 tag).length = 32 := by
  simp only [tag32, tagBytes, List.length_append, List.length_take, List.length_replicate]
  omega

/-- **A statement's hashed input** after its tag: the claims' hashes, then their count `k`, one byte
(`h_1 ‖ … ‖ h_k ‖ k`, `wire::statement_of_hashes`; `k ≤ 64` where it is used): `40 k + 1` bytes, odd. -/
def statementInput (hashes : List Bytes) : Bytes := hashes.flatten ++ [hashes.length.toUInt8]

section With

variable {m : Type → Type} [Monad m] (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState)

/-- `h40(tag, x)`, SHAKE256-320 of `tag32 ‖ x` as its 40 bytes, over `π` (`wire::h40`). -/
def h40With (tag x : Bytes) : m Bytes :=
  Spec.LeanPcs.digestBytes <$> Spec.LeanPcs.shake256_320With π (tag32 tag ++ x)

/-- A claim's hash `h40("leanPCS-claim", claim)` over `π`, of its complete encoding (`wire::claim_hash`). -/
def claimHashWith (claim : Bytes) : m Bytes := h40With π claimTag claim

/-- The statement of claims' hashes `h40("leanPCS-statement", statementInput hashes)` over `π`
(`wire::statement_of_hashes`; the Rust panics outside `1 ≤ k ≤ 64`, which `Frame.blockProves` checks). -/
def statementOfHashesWith (hashes : List Bytes) : m Bytes := h40With π statementTag (statementInput hashes)

/-- The EIP draft's `pcs_statement(claims)` over `π`: the statement of each claim's hash, in order, duplicates kept
(`wire::pcs_statement`). -/
def pcsStatementWith (claims : List Bytes) : m Bytes := do
  statementOfHashesWith π (← claims.mapM (claimHashWith π))

end With

/-- `h40` at Keccak-f[1600]. -/
def h40 (tag x : Bytes) : Bytes := Id.run (h40With keccakPerm tag x)

/-- A claim's hash at Keccak-f[1600]. -/
def claimHash (claim : Bytes) : Bytes := Id.run (claimHashWith keccakPerm claim)

/-- The statement of claims' hashes at Keccak-f[1600]. -/
def statementOfHashes (hashes : List Bytes) : Bytes := Id.run (statementOfHashesWith keccakPerm hashes)

/-- `pcs_statement` at Keccak-f[1600]. -/
def pcsStatement (claims : List Bytes) : Bytes := Id.run (pcsStatementWith keccakPerm claims)

/-- `h40` is the EIP draft's formula: SHAKE256-320 of `tag32 ‖ x` at Keccak-f[1600]. -/
theorem h40_eq (tag x : Bytes) :
    h40 tag x = Spec.LeanPcs.digestBytes (Id.run (Spec.LeanPcs.shake256_320With keccakPerm (tag32 tag ++ x))) := rfl

/-- `pcs_statement` is the statement of the claims' hashes. -/
theorem pcsStatement_eq (claims : List Bytes) :
    pcsStatement claims = h40 statementTag (statementInput (claims.map claimHash)) := by
  have hmap : (claims.mapM (claimHashWith keccakPerm) : Id (List Bytes)) = pure (claims.map claimHash) := by
    induction claims with
    | nil => rfl
    | cons c cs ih => rw [List.mapM_cons, ih]; rfl
  unfold pcsStatement pcsStatementWith
  rw [hmap]
  rfl

end LeanPCS.Spec.Frame

end
