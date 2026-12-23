module

public import PcsUse.Zk.Layout
public import LeanVM.Pcs.Zk.WithHash

/-!
# The honest prover in the layout with a tree hash of its own

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/WithHash.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The plain
prover and verifier with a tree hash `H` of their own (`LeanPcs.Prover.commitH`, `proveH`,
`LeanPcs.verifyFoldsH`, …) do not read the layout and are the vendored file's.

* `maskedCommitH`, `maskedProveH`: the commitment and the opening in the layout
  with the tree's digests `H`.
* With `H = shake256_320With π` they are `maskedCommit`, `maskedProve`
  (`maskedCommit_eq_commitH`, `maskedProve_eq_proveH`), and each commutes with a monad morphism
  (`maskedCommitH_natural`, `maskedProveH_natural`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

open LeanPcs.Prover
open LeanPcs.Natural (oodPointWith_natural)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (grindTries)

variable [ZkLayout]

/-! ## The definitions -/

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- `maskedCommit` with the tree's digests `H`. -/
def maskedCommitH {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) :
    List (Vector K (2 ^ (n + 2))) → M (Option (Committed ⟨n + 2, logInvRate⟩))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some committed ← LeanPcs.Prover.commitH H π ⟨n + 2, logInvRate⟩
      (ZkLayout.table data masks) | pure none
    let oodPoint ← oodPointWith π ⟨n + 2, logInvRate⟩ committed.commitment.root
    if oodPoint.all fun x ↦ !inK x then return some committed
    maskedCommitH logInvRate data rest

/-- `maskedProve` with the Merkle digests `H`, of the prover's trees and of the verifier's
run. -/
def maskedProveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) : M (Option Proof) := do
  if !ZkLayout.hides p then return none
  let point := ZkLayout.point p
  let some proof ← LeanPcs.Prover.proveH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Defs

/-! ## The layout's forms are these at SHAKE256-320 -/

section Bridge

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The commitment in the layout** is `maskedCommitH` at SHAKE256-320 over `π`. -/
theorem maskedCommit_eq_commitH {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    maskedCommit π logInvRate data masks =
      maskedCommitH (shake256_320With π) π logInvRate data masks := by
  induction masks with
  | nil => rfl
  | cons masks rest ih =>
    simp only [maskedCommit, maskedCommitH, LeanPcs.Prover.commit_eq_commitH, ih]
    rfl

/-- **The opening in the layout** is `maskedProveH` at SHAKE256-320 over `π`. -/
theorem maskedProve_eq_proveH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) :
    maskedProve π committed p =
      maskedProveH (shake256_320With π) π committed p grindTries := by
  simp only [maskedProve, maskedProveH, LeanPcs.Prover.prove_eq_proveH,
    verifyFoldsWith_eq_verifyFoldsH]
  rfl

end Bridge

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- **A monad morphism commutes with the commitment in the layout.** -/
theorem maskedCommitH_natural {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
    φ (maskedCommitH H π logInvRate data masks) =
      maskedCommitH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) logInvRate data masks
  | [] => hpure _
  | masks :: rest => by
    simp only [maskedCommitH]
    split
    · exact hpure _
    · simp only [hbind, LeanPcs.Prover.commitH_natural φ hpure hbind]
      refine bind_congr fun c ↦ ?_
      rcases c with _ | committed
      · exact hpure _
      · simp only [hbind, oodPointWith_natural φ hpure hbind]
        refine bind_congr fun z ↦ ?_
        split
        · exact hpure _
        · exact maskedCommitH_natural logInvRate data rest

/-- **A monad morphism commutes with the opening in the layout.** -/
theorem maskedProveH_natural {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    φ (maskedProveH H π committed p fuel) =
      maskedProveH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed p fuel := by
  unfold maskedProveH
  split
  · exact hpure _
  · simp only [hbind, LeanPcs.Prover.proveH_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | proof
    · exact hpure _
    · simp only [hbind, LeanPcs.verifyFoldsH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | folds <;> exact hpure _

end Natural

end LeanPcs.Zk.Masked

end
