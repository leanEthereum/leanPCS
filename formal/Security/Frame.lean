module

public import Security.LeanPcs
public import Spec.Frame.Oracle

/-!
# The proof frame in the random-permutation model

What a proof frame proves (`eip-draft_leanPCS.md`, `crates/evm_link/src/frame.rs`): the frame's `data` is
`claim ‖ statement ‖ transcript`; the PIOP contract, run on `claim ‖ transcript`, returns `S`; `S` is the frame's
statement; and the block proves `S`: each claim it is given is well-formed and its opening accepted by leanPCS's
verifier, and `pcs_statement` of the claims is `S` (`frameAccepts`). Everything runs in the model of
`Security/Rpm.lean`: leanPCS's verifier over the random permutation, and `pcs_statement` as the protocol's model
says (over the permutation for membership, Keccak-f[1600] itself in the recursion, where π2's circuit hashes the inner
claims).

The games of `Security.Membership`, `Security.Pi1` and `Security.Recursion` are built on these, with the adversaries'
calls recorded (`recorded`) and honest commitments made in the model (`honestCommitment`).
-/

@[expose] public section

namespace Security.Frame

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

instance Rpm.Comp.instInhabited {α : Type} [Inhabited α] : Inhabited (Rpm.Comp α) := ⟨.pure default⟩

/-- **A computation run with its calls recorded**: its value and every query it asked with its answer, oldest first
(`Rpm.recordQuery`). -/
def recorded {α : Type} (c : Rpm.Comp α) : Rpm.Comp (α × Rpm.Log) := (c.interp Rpm.recordQuery).run []

/-- **An honest commitment in the model**: leanPCS's commitment of `words` at `shape` over the random permutation
(`Spec.LeanPcs.Prover.commit`), with the calls it made; `none` if the shape has no commitment. -/
def honestCommitment (shape : Spec.LeanPcs.Shape) (words : Vector LeanVM.Parameters.K (2 ^ shape.n)) :
    Rpm.Comp (Option Spec.LeanPcs.Commitment × Rpm.Log) :=
  recorded ((·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape words)

/-- **A frame as submitted**: its `data` (`claim ‖ statement ‖ transcript`) and the openings given to the block, each a
claim's bytes and its leanPCS opening. -/
structure Attempt where
  data : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- **A frame's outcome**: the data, the claims the block opened with their openings, and the verdict. -/
structure FrameOutcome where
  data : Bytes
  openings : List (Bytes × Bytes)
  accepted : Bool
  deriving Inhabited

/-- **A frame accepted**, in the model: the frame parses (`Spec.Frame.proofStart`); the PIOP contract (`piop`) returns
`S` on `claim ‖ transcript`; `S` is the frame's statement; and the block proves `S` with `openings`
(`Spec.Frame.blockProvesWith`: one to 64 well-formed claims, each opening accepted by leanPCS's verifier over the
random permutation, and `pcs_statement` of the claims, computed by `pcsStatementOf`, equal to `S`). -/
def frameAccepts (piop : Bytes → Rpm.Comp (Option Bytes)) (pcsStatementOf : List Bytes → Rpm.Comp Bytes)
    (data : Bytes) (openings : List (Bytes × Bytes)) : Rpm.Comp Bool :=
  match Spec.Frame.piopInput data, Spec.Frame.statement data with
  | some input, some statement => do
    match ← piop input with
    | some returned =>
      if returned = statement then
        Spec.Frame.blockProvesWith Rpm.queryPermutation pcsStatementOf statement openings
      else pure false
    | none => pure false
  | _, _ => pure false

/-- **A frame run**: `frameAccepts` on an attempt, with its outcome. -/
def frameRun (piop : Bytes → Rpm.Comp (Option Bytes)) (pcsStatementOf : List Bytes → Rpm.Comp Bytes)
    (attempt : Attempt) : Rpm.Comp FrameOutcome := do
  let accepted ← frameAccepts piop pcsStatementOf attempt.data attempt.openings
  return ⟨attempt.data, attempt.openings, accepted⟩

/-- `pcs_statement` over the random permutation (`h40`'s SHAKE256-320 idealized). -/
def idealPcsStatement (claims : List Bytes) : Rpm.Comp Bytes :=
  Spec.Frame.pcsStatementWith Rpm.queryPermutation claims

/-- `pcs_statement` computed with Keccak-f[1600] itself, as π2's circuit and the deployed chain compute it. -/
def concretePcsStatement (claims : List Bytes) : Rpm.Comp Bytes := pure (Spec.Frame.pcsStatement claims)

/-- **Two claim lists of one `pcs_statement`** at Keccak-f[1600]: different lists whose statements are equal, which
gives a collision of `h40` (of a claim's hash, or of the statement of the hashes). -/
def StatementCollision (claims claims' : List Bytes) : Prop :=
  claims ≠ claims' ∧ Spec.Frame.pcsStatement claims = Spec.Frame.pcsStatement claims'

/-- **A key that names a PIOP contract with no `piop_key`**: a nonzero 20-byte address, then 12 zero bytes
(`frame::empty_key`). -/
def EmptyKey (key : Bytes) : Prop :=
  ∃ address : Bytes, address.length = Spec.Frame.piopBytes ∧ address.any (· != 0) ∧ key = Spec.Frame.emptyKey address

end Security.Frame

end
