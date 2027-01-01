module

public import LeanPcs.Zk.Masked.Layout
public import LeanPcs.Zk.WithHash

/-!
# The honest prover in the layout with a tree hash of its own

In any masked layout (`ZkLayout`). The plain prover and verifier with a tree hash `H` of their own
(`LeanPcs.Prover.commitH`, `proveH`, `LeanPcs.verifyFoldsH`, …) do not read the layout and are
`LeanPcs.Zk.WithHash`'s.

* `maskedCommitH`, `maskedProveH`: the commitment and the opening in the layout
  with the tree's digests `H`: the prover gives no opening when the point does not hide the data or a
  fold challenge of level `0` is in `K`.
* `maskedCommitH_natural`: the commitment commutes with a monad morphism.
-/

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk.Masked

open Spec.LeanPcs.Prover LeanPcs.Prover
open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

variable {L : ZkLayout}

/-! ## The definitions -/

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

variable (L) in
/-- The honest commitment in the layout, with the tree's digests `H`. -/
def maskedCommitH {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) : M (Option (Committed ⟨n + 2, logInvRate⟩)) := do
  if n + 2 < Spec.LeanPcs.Zk.minVariables then return none
  LeanPcs.Prover.commitH H ⟨n + 2, logInvRate⟩ (L.table data masks)

variable (L) in
/-- The honest opening in the layout with the Merkle digests `H`, of the prover's trees and of the verifier's
run. -/
def maskedProveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) : M (Option Proof) := do
  if !L.hides p then return none
  let point := L.point p
  let some proof ← LeanPcs.Prover.proveH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take LeanVM.Parameters.Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Defs

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- **A monad morphism commutes with the commitment in the layout.** -/
theorem maskedCommitH_natural {n : Nat} (logInvRate : Nat) (data : Vector K (L.dataLen n))
    (masks : Vector K (2 ^ (n + 2))) :
    φ (maskedCommitH L H logInvRate data masks) =
      maskedCommitH L (fun x ↦ φ (H x)) logInvRate data masks := by
  simp only [maskedCommitH]
  split
  · exact hpure _
  · exact LeanPcs.Prover.commitH_natural φ hpure hbind H _ _

end Natural

end LeanPcs.Zk.Masked

end
