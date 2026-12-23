-- New here: the provers' pieces with their oracles functions, as values.
module

public import Membership.Zk.Compose.Real.Coins

/-!
# The pieces at functions for the oracles

With the tree hash and the permutation functions (`pure ∘ h`, `pure ∘ p`), each deterministic piece of the provers is
the value of its run in `Id` (`commitH_pure`, `maskedCommitH_pure`, `zkProveStopH_pure`, `proveH_pure`,
`alphaWith_pure`, `claimsWith_pure`, `indexOpenWith_pure`), by naturality from `Id`. Pieces of `ProverCoupling`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanVM.Prover (grindTries)

variable {m : Type → Type} [Monad m] [LawfulMonad m] (h : List UInt8 → Digest320) (p : KeccakState → KeccakState)

theorem deployedIndex_vars_rfl : deployedIndex.vars = 24 := rfl

theorem commitH_pure (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    commitH (M := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) shape words =
      pure (commitH (M := Id) h p shape words).run :=
  (LeanPcs.Prover.commitH_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p shape words).symm

theorem proveH_pure {shape : LeanPcs.Shape} (c : Committed shape) (point : Vector E shape.n) (fuel : Nat) :
    proveH (M := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) c point fuel =
      pure (proveH (M := Id) h p c point fuel).run :=
  (LeanPcs.Prover.proveH_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p c point fuel).symm

theorem maskedCommitH_pure [ZkLayout] {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    maskedCommitH (M := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) logInvRate data masks =
      pure (maskedCommitH (M := Id) h p logInvRate data masks).run :=
  (maskedCommitH_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p logInvRate data masks).symm

theorem zkProveStopH_pure [ZkLayout] {n logInvRate : Nat} (c : Committed ⟨n + 2, logInvRate⟩) (q : Vector E n)
    (fuel : Nat) :
    zkProveStopH (M := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) c q fuel =
      pure (zkProveStopH (M := Id) h p c q fuel).run :=
  (zkProveStopH_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p c q fuel).symm

theorem alphaWith_pure (statement : Statement) (indexCom wCom : Commitment) :
    alphaWith (m := m) (fun x ↦ pure (p x)) statement indexCom wCom =
      pure (alphaWith (m := Id) p statement indexCom wCom).run :=
  (alphaWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p statement indexCom wCom).symm

theorem claimsWith_pure (statement : Statement) (indexCom wCom tCom : Commitment) (chain : Chain)
    (cols : Columns) :
    claimsWith (m := m) (fun x ↦ pure (p x)) statement indexCom wCom tCom chain cols =
      pure (claimsWith (m := Id) p statement indexCom wCom tCom chain cols).run :=
  (claimsWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p statement indexCom wCom tCom chain cols).symm

theorem indexOpenWith_pure (index : Option (Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    indexOpenWith (m := m) (fun x ↦ pure (h x)) (fun x ↦ pure (p x)) index r =
      pure (indexOpenWith (m := Id) h p index r).run :=
  (indexOpenWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) h p index r).symm

theorem initWith_pure (label : Spec.Bytes) :
    Chain.initWith (m := m) (fun x ↦ pure (p x)) label = pure (Chain.initWith (m := Id) p label).run :=
  (Membership.Completeness.initWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p label).symm

theorem sampleWith_pure (chain : Chain) :
    chain.sampleWith (m := m) (fun x ↦ pure (p x)) = pure (chain.sampleWith (m := Id) p).run :=
  (Membership.Completeness.sampleWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p chain).symm

theorem verifyWith_pure (index : Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    verifyWith (m := m) (fun x ↦ pure (p x)) index statement stream logRows =
      pure (verifyWith (m := Id) p index statement stream logRows).run :=
  (Membership.Completeness.verifyWith_natural (m := Id) (n := m) (fun x ↦ pure x.run) (fun _ ↦ rfl)
    (fun x f ↦ idPure_bind x f) p index statement stream logRows).symm

section Masks

variable {m' n' : Type → Type} [Monad m'] [Monad n'] [LawfulMonad m'] [LawfulMonad n']
  (φ : ∀ {α : Type}, m' α → n' α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m' α) (f : α → m' β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind

theorem wMasksWith_natural (draw : UInt64 → Nat → m' (List K)) (n : Nat) :
    φ (wMasksWith draw n) = wMasksWith (fun s c ↦ φ (draw s c)) n := by
  unfold wMasksWith
  simp only [hbind, hpure, Membership.Completeness.forIn_natural φ hpure hbind]

theorem tMasksWith_natural (draw : UInt64 → Nat → m' (List K)) (mv : Nat) :
    φ (tMasksWith draw mv) = tMasksWith (fun s c ↦ φ (draw s c)) mv := by
  unfold tMasksWith
  simp only [hbind, hpure, Membership.Completeness.forIn_natural φ hpure hbind]

end Masks

/-- `W`'s mask draws at a fixed permutation are the model's coins of `wTable_sameLaw`. -/
theorem wMasksWith_atPerm (σ : Equiv.Perm KeccakState) (n : Nat) :
    wMasksWith (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) n =
      atPerm σ (Rpm.liftCoins (wMasksWith (fun _ count ↦ draws count uniformWord) n)) := by
  rw [← wMasksWith_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a) (fun x f ↦ atPerm_bind σ x f)]
  exact congrArg (atPerm σ) (wMasksWith_liftCoins n)

/-- `T`'s mask draws at a fixed permutation are the model's coins of `tTable_sameLaw`. -/
theorem tMasksWith_atPerm (σ : Equiv.Perm KeccakState) (mv : Nat) :
    tMasksWith (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) mv =
      atPerm σ (Rpm.liftCoins (tMasksWith (fun _ count ↦ draws count uniformWord) mv)) := by
  rw [← tMasksWith_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a) (fun x f ↦ atPerm_bind σ x f)]
  exact congrArg (atPerm σ) (tMasksWith_liftCoins mv)

end Membership.Zk.Compose

end
