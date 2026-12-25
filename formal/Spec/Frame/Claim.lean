module

public import Spec.Frame.H40

/-!
# A leanPCS claim on the wire

`crates/evm_link/src/wire.rs` (`well_formed`, `lean_claim_len`) and `crates/pcs_claim/src/lean_pcs.rs`:
`version ‖ n ‖ root (40) ‖ ood ‖ point ‖ value`, `90 + 24 n` bytes, its bytes leanPCS's own (`Spec.LeanPcs.claimBytes`).
-/

@[expose] public section

namespace Spec.Frame

open Spec.Field

instance : Inhabited Spec.LeanPcs.Commitment := ⟨⟨Vector.replicate 5 0, 0⟩⟩

/-- The PCS version a claim's first byte names (`wire::VERSION`). -/
def version : UInt8 := 1

/-- The EIP's bound on a claim's variables (`MAX_PCS_VARIABLES`). -/
def maxPcsVariables : Nat := 32

/-- The bytes of an element of `E` (`ELEMENT_BYTES`). -/
def elementLen : Nat := 24

/-- The bytes of a root (`LEAN_ROOT_BYTES`). -/
def rootLen : Nat := 40

/-- The bytes of a claim on `n` variables, `90 + 24 n` (`lean_claim_len`). -/
def claimLen (n : Nat) : Nat := 2 + rootLen + elementLen * (n + 2)

/-- A well-formed claim of the EIP draft (`wire::well_formed`). -/
def wellFormed (claim : Bytes) : Bool :=
  match claim with
  | v :: n :: _ =>
    v == version && decide (1 ≤ n.toNat) && decide (n.toNat ≤ maxPcsVariables) &&
      claim.length == claimLen n.toNat
  | _ => false

/-- A claim's bytes: leanPCS's (`Spec.LeanPcs.claimBytes`, `lean_pcs::PcsClaim::encode`). -/
def claimBytes (shape : Spec.LeanPcs.Shape) (commitment : Spec.LeanPcs.Commitment)
    (claim : Spec.LeanPcs.PcsClaim shape.n) : Bytes :=
  Spec.LeanPcs.claimBytes shape commitment claim

end Spec.Frame

end
