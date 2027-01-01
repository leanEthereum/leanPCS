module

public import Spec.Frame.Frame
public import Spec.LeanPcs.Verifier

/-!
# What the block proves, over a permutation

The frame's hashes over a permutation `π` are `H40.lean`'s `…With` forms; this module adds what the block proves of a
statement (`frame::block_proves`) over `π`, each claim's opening checked by leanPCS's verifier
(`lean_pcs::verify`, `Spec.LeanPcs.verifyBytesWith`) at leanPCS's rate (`lean_pcs::LOG_INV_RATE`). The games of
`Security`
run them over the random permutation; with `keccakPermutation` in `Id` they are the deployed functions.
-/

@[expose] public section

namespace Spec.Frame

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState keccakF1600)

/-- leanPCS's rate exponent: WHIR at rate `1/2` (`lean_pcs::LOG_INV_RATE`). -/
def logInvRate : Nat := 1

/-- Keccak-f[1600] as a permutation in any monad (in `Id` it is `Spec.keccakPerm`). -/
def keccakPermutation {m : Type → Type} [Monad m] (x : KeccakState) : m KeccakState := pure (keccakF1600 x)

/-- `keccakPermutation` in `Id` is `Spec.keccakPerm`, the permutation of every pure name. -/
theorem keccakPermutation_id : (keccakPermutation : KeccakState → Id KeccakState) = keccakPerm := rfl

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **What the block proves of `statement`** with `openings` (each a claim's bytes and its opening), the openings
checked by leanPCS's verifier over `π` and `pcs_statement` computed by `pcsStatementOf`: `1 ≤ k ≤ 64` claims, each
well-formed and its opening accepted, and `pcs_statement(claims) = statement` (`frame::block_proves`). -/
def blockProvesWith (pcsStatementOf : List Bytes → m Bytes) (statement : Bytes) (openings : List (Bytes × Bytes)) :
    m Bool := do
  let claims := openings.map Prod.fst
  let verdicts ← openings.mapM fun (claim, proof) ↦ Spec.LeanPcs.verifyBytesWith π logInvRate claim proof
  let computed ← pcsStatementOf claims
  return decide (1 ≤ claims.length) && decide (claims.length ≤ maxPcsClaimsPerStatement) &&
    claims.all wellFormed && verdicts.all id && computed == statement

end With

end Spec.Frame

end
