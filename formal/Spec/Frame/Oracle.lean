module

public import Spec.Frame.Frame
public import Spec.Schemes.LeanPcsVerifier

/-!
# The frame over a permutation

`H40.lean`'s and `Frame.lean`'s hashes and checks over a permutation `π` in any monad, as leanPCS's verifier is
(`LeanPcs.verifyWith`): `h40` (`wire::h40`), a claim's hash, `pcs_statement` (`wire::pcs_statement`) and what the block
proves of a statement (`frame::block_proves`), each claim's opening checked by leanPCS's verifier
(`lean_pcs::verify`, `LeanPcs.verifyBytesWith`) at leanPCS's rate (`lean_pcs::LOG_INV_RATE`). With `π` Keccak-f[1600]
in `Id` they are the deployed functions (`pcsStatement_eq`). The games of `Security` run them over the random
permutation.
-/

@[expose] public section

namespace Spec.Frame

open LeanVM.Semantics

/-- leanPCS's rate exponent: WHIR at rate `1/2` (`lean_pcs::LOG_INV_RATE`). -/
def logInvRate : Nat := 1

/-- Keccak-f[1600] as a permutation in any monad. -/
def keccakPermutation {m : Type → Type} [Monad m] (x : KeccakState) : m KeccakState := pure (keccakF1600 x)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Keccak-256 over `π`, its 32 bytes. -/
def keccak256With (data : Bytes) : m Bytes :=
  LeanVM.Protocol.KeccakHash.digestBytes <$> LeanVM.Protocol.KeccakHash.keccak256With π data

/-- `K320(m)` over `π`. -/
def k320With (msg : Bytes) : m Bytes := do
  let first ← keccak256With π (msg ++ [0])
  let second ← keccak256With π (msg ++ [1])
  return first ++ second.take 8

/-- `h40(tag, x)` over `π`. -/
def h40With (tag x : Bytes) : m Bytes := k320With π (tag32 tag ++ x)

/-- A claim's hash over `π`. -/
def claimHashWith (claim : Bytes) : m Bytes := h40With π claimTag claim

/-- `pcs_statement(claims)` over `π`. -/
def pcsStatementWith (claims : List Bytes) : m Bytes := do
  let hashes ← claims.mapM (claimHashWith π)
  h40With π statementTag hashes.flatten

/-- **What the block proves of `statement`** with `openings` (each a claim's bytes and its opening), the openings
checked by leanPCS's verifier over `π` and `pcs_statement` computed by `pcsStatementOf`: `1 ≤ k ≤ 16` claims, each
well-formed and its opening accepted, and `pcs_statement(claims) = statement` (`frame::block_proves`). -/
def blockProvesWith (pcsStatementOf : List Bytes → m Bytes) (statement : Bytes) (openings : List (Bytes × Bytes)) :
    m Bool := do
  let claims := openings.map Prod.fst
  let verdicts ← openings.mapM fun (claim, proof) ↦ LeanPcs.verifyBytesWith π logInvRate claim proof
  let computed ← pcsStatementOf claims
  return decide (1 ≤ claims.length) && decide (claims.length ≤ maxPcsClaimsPerStatement) &&
    claims.all wellFormed && verdicts.all id && computed == statement

end With

/-- With Keccak-f[1600] in `Id`, `pcsStatementWith` is `pcs_statement`. -/
theorem pcsStatement_eq (claims : List Bytes) :
    Id.run (pcsStatementWith keccakPermutation claims) = pcsStatement claims := by
  have hashes : Id.run (claims.mapM (claimHashWith keccakPermutation)) = claims.map claimHash := by
    induction claims with
    | nil => rfl
    | cons claim rest ih => rw [List.mapM_cons, List.map_cons, ← ih]; rfl
  have unfolded : Id.run (pcsStatementWith keccakPermutation claims) =
      Id.run (h40With keccakPermutation statementTag
        (Id.run (claims.mapM (claimHashWith keccakPermutation))).flatten) := rfl
  rw [unfolded, hashes]
  rfl

/-- info: 'Spec.Frame.pcsStatement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pcsStatement_eq

end Spec.Frame

end
