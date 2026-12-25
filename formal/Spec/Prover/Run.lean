module

public import Spec.Prover.Script

/-!
# The pieces of a prover's run

What the honest prover's run against the verifier's program (`LeanPcs.Prover.runFrom`,
`Spec/Schemes/LeanPcsProver.lean`) needs besides its Merkle tree: a node's sibling (`sibling`), the
proof-of-work search (`findNonceM`: the smallest nonce below `grindTries` that passes, each absorbed
into the sponge with tag `4` and permuted: `ProverState::grind`,
`crates/upstream/prover/fiat_shamir_prover/src/lib.rs`), and the script's moves the run follows
(`Script.msgOf`, `Script.afterSend`, …).
-/

@[expose] public section

namespace LeanPcs.WhirProver

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile

/-- The sibling of node `i` of a level. -/
def sibling (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

/-! ## Proofs of work -/

section Monadic

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- The nonce `n` as a scalar: limb `0` holds the 64-bit word `n`. -/
def nonceOf (n : Nat) : E := E.ofLimbs (K.ofBits n) 0 0

/-- The nonce search from `n`, trying `count` nonces: the first that passes, each absorbed with tag
`4` into the sponge `sp` and permuted, the permutation's fourth lane checked (`powOk`). -/
def searchM (bits : Nat) (sp : Sponge) : Nat → Nat → m (Option E)
  | _, 0 => pure none
  | n, count + 1 => do
    let r ← absorbNonce F sp (nonceOf n)
    if powOk bits r.1 then pure (some (nonceOf n))
    else searchM bits sp (n + 1) count

/-- The nonces a proof-of-work search tries. All of them miss a grind of `Whir.queryGrindingBits`
bits, the only one, with probability at most `2^-320`. -/
def grindTries : Nat := 2 ^ 25

/-- The proof-of-work search: the smallest nonce below `grindTries` that passes, if one does. -/
def findNonceM (bits : Nat) (sp : Sponge) : m (Option E) :=
  searchM F bits sp 0 grindTries

end Monadic

/-! ## The script's moves -/

namespace Script

variable {β : Type}

/-- The scalar a script sends, `0` if it does not send one. -/
def msgOf : Option (Script β) → E
  | some (.send x _) => x
  | _ => 0

/-- The script after sending. -/
def afterSend : Option (Script β) → Option (Script β)
  | some (.send _ k) => some k
  | _ => none

/-- The script after receiving the challenge `c`. -/
def afterSample (c : E) : Option (Script β) → Option (Script β)
  | some (.sample k) => some (k c)
  | _ => none

/-- The script after a proof of work. -/
def afterGrind : Option (Script β) → Option (Script β)
  | some (.grind k) => some k
  | _ => none

/-- The matrix a script commits, the empty rows if it does not commit one. -/
def wordOf : Option (Script β) → Word
  | some (.commit w _) => w
  | _ => fun _ ↦ []

/-- The script after committing. -/
def afterCommit : Option (Script β) → Option (Script β)
  | some (.commit _ k) => some k
  | _ => none

/-- The script after receiving the rows `rows`. -/
def afterQuery (rows : List (List K)) : Option (Script β) → Option (Script β)
  | some (.query k) => some (k rows)
  | _ => none

end Script

end LeanPcs.WhirProver

end
