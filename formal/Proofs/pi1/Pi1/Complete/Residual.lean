-- New here: π1-rec4's residual from its deterministic core, after membership's `End.lean` (`zero`).
module

public import Pi1.Complete.NaturalProver
public import Pi1.Complete.Core
public import Membership.Completeness.End

/-!
# The residual from the deterministic core

The staged experiment (`expI`) is the setup and the adversary's choice (`stage0`), then the honest tail
(`tailG`: the staged prover and π1's acceptance, over the permutation in any monad). Run against the lazily sampled
permutation, the honest tail is a computation of forward calls (`Membership.Completeness.FComp`, by
`tailG_natural` at `embed`), so on every outcome it is its own run in `Id` at the function `g` of the run's final
edges (`Membership.Completeness.bridge`); the setup's commitment is the commitment at `g` too.

**`CoreAccepts Bad`**, the deterministic core in the form the residual needs: at every function `g` and choice in
scope whose challenges at `g` are not degenerate, the honest tail at `g` accepts or refuses an opening.
**`residual_of_core`**: from it and the degenerate challenges' bound (`BadBound Bad ε`), the residual (`Residual ε`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open OracleComp OracleSpec
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open Membership.Completeness (FComp embed fwdF evalAt bridge mergeE embed_pure embed_bind embed_fwdF evalAt_bind
  evalAt_fwdF liftId liftId_pure liftId_bind)

/-! ## The honest tail -/

/-- **The honest tail** over a permutation `fs` in any monad: the staged prover, then π1's acceptance of its proof at
the setup commitment `commitment`; its stop's outcome or the verdict's. -/
def tailG {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState) (deployment : Deployment)
    (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) : m IOut :=
  mergeE <$> (proveAll fs fs (failOut choice) deployment.shape deployment.programIv deployment.program
    choice.publicInput choice.witness >>= fun proof ↦
      ((monadLift (acceptsG fs deployment commitment ⟨choice.publicInput, proof.stream, proof.openings⟩) :
        ExceptT IOut m Bool) >>= fun v ↦ pure (⟨choice, none, v⟩ : IOut))).run

/-- **The honest tail through a monad morphism.** -/
theorem tailG_natural {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (fs : KeccakState → m KeccakState) (deployment : Deployment) (commitment : LeanPcs.Commitment)
    (choice : CompletenessChoice) :
    φ (tailG fs deployment commitment choice) = tailG (fun x ↦ φ (fs x)) deployment commitment choice := by
  unfold tailG
  rw [map_natural φ hpure hbind]
  congr 1
  show NatE @φ _ _
  refine natE_bind @φ hpure hbind (proveAll_natural φ hpure hbind fs fs (failOut choice) _ _ _ _ _) fun proof ↦ ?_
  exact natE_bind @φ hpure hbind (natE_lift @φ hpure hbind (acceptsG_natural φ hpure hbind fs _ _ _))
    fun v ↦ natE_pure @φ hpure hbind (⟨choice, none, v⟩ : IOut)

/-- The staged experiment's tail over the random permutation is the honest tail. -/
theorem expS_tail (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) :
    mergeE <$> (proveOf deployment choice >>= frameS deployment commitment choice).run =
      tailG Rpm.queryPermutation deployment commitment choice := rfl

/-- The honest tail as forward calls: its embedding is the tail over the random permutation. -/
theorem embed_tailG (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) :
    embed (tailG fwdF deployment commitment choice) = tailG Rpm.queryPermutation deployment commitment choice := by
  rw [tailG_natural (fun {_} x ↦ embed x) (fun a ↦ embed_pure a) (fun x f ↦ embed_bind x f)]
  have h : (fun x ↦ embed (fwdF x)) = Rpm.queryPermutation := funext embed_fwdF
  rw [h]

/-- The honest tail at a function, its coins none: its run in `Id` at the function. -/
theorem evalAt_tailG (g : KeccakState → KeccakState) (deployment : Deployment) (commitment : LeanPcs.Commitment)
    (choice : CompletenessChoice) :
    evalAt g (tailG fwdF deployment commitment choice) =
      pure (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment commitment choice)) := by
  rw [tailG_natural (fun {_} x ↦ evalAt g x) (fun a ↦ Membership.Completeness.evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (tailG_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (fun x ↦ pure (g x)) _ _ _).symm

end Pi1.Complete

end
