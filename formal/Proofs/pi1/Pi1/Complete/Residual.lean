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

/-! ## The honest tail's stops, at a function -/

/-- Every stop of a staged computation in `Id` satisfies `P`. -/
def ErrIs {ε α : Type} (x : ExceptT ε Id α) (P : ε → Prop) : Prop := ∀ e, x.run = .error e → P e

theorem errIs_bind {ε α β : Type} {x : ExceptT ε Id α} {f : α → ExceptT ε Id β} {P : ε → Prop} (hx : ErrIs x P)
    (hf : ∀ a, ErrIs (f a) P) : ErrIs (x >>= f) P := fun e he ↦ by
  rw [ExceptT.run_bind] at he
  rcases h : x.run with e' | a
  · rw [h] at he
    have he' : (Except.error e' : Except ε β) = Except.error e := he
    cases he'
    exact hx _ h
  · rw [h] at he
    exact hf a e he

theorem errIs_pure {ε α : Type} (a : α) (P : ε → Prop) : ErrIs (pure a : ExceptT ε Id α) P := fun e he ↦ by
  cases he

theorem errIs_throw {ε α : Type} {e : ε} {P : ε → Prop} (h : P e) : ErrIs (throw e : ExceptT ε Id α) P :=
  fun e' he ↦ by cases he; exact h

theorem errIs_lift {ε α : Type} (x : Id α) (P : ε → Prop) : ErrIs (monadLift x : ExceptT ε Id α) P := fun e he ↦ by
  cases he

theorem errIs_liftM {ε α : Type} (x : Id α) (P : ε → Prop) : ErrIs (liftM x : ExceptT ε Id α) P := fun e he ↦ by
  cases he

/-- Three options not all some: one is none. -/
theorem isNone_or {α : Type} (a b c : Option α) (h : ∀ x y z, a = some x → b = some y → c = some z → False) :
    (a.isNone || b.isNone || c.isNone) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

set_option linter.unusedTactic false in
/-- **The staged prover in `Id` stops only at a named stage**, and an opening's stop names a refused opening. -/
theorem errIs_proveAll {ε : Type} (fs pcs : KeccakState → Id KeccakState) (err : Fail → ε) (shape : Shape)
    (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    ErrIs (proveAll fs pcs err shape programIv program publicInput witness)
      fun e ↦ ∃ f, e = err f ∧ ∀ b1 b2 b3, f = .opening b1 b2 b3 → (b1 || b2 || b3) = true := by
  unfold proveAll commitS someOrS
  repeat' (first
    | with_reducible refine errIs_bind ?_ fun _ ↦ ?_
    | with_reducible exact errIs_pure _ _
    | with_reducible refine errIs_throw ⟨_, rfl, fun _ _ _ h ↦ ?_⟩
    | split
    | (intro _ he; cases he; done))
  all_goals (cases h <;> exact isNone_or _ _ _ ‹_›)

/-! ## The deterministic core -/

/-- **The deterministic core, as the residual needs it**: at every function `g` and choice in scope whose challenges
at `g` are not degenerate, with the setup committed at `g`, the honest tail at `g` accepts the honest proof or
refuses an opening. -/
def CoreAccepts (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (g : KeccakState → KeccakState)
    (choice : CompletenessChoice), choice.Valid deployment → ¬ Bad g deployment choice →
    ∀ setup : LeanPcs.Prover.Committed (setupShape deployment.shape),
      Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
        (setupWords deployment.program deployment.shape)) = some setup →
      (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment setup.commitment choice)).verdict = true ∨
        ∃ k, Refused k (Id.run (tailG (m := Id) (fun x ↦ pure (g x)) deployment setup.commitment choice))

/-! ## The experiment, split -/

/-- **A recorded computation's value** is the computation's. -/
theorem fst_recorded {α : Type} : ∀ c : Rpm.Comp α, Prod.fst <$> Security.Frame.recorded c = c
  | .pure a => rfl
  | .query q k => by
    rw [show (Rpm.Free.query q k : Rpm.Comp α) = ((Rpm.Free.ask q : Rpm.Comp q.Answer) >>= k : Rpm.Comp α) from rfl, PcsUse.recorded_bind, map_bind]
    have e : Security.Frame.recorded (Rpm.Free.ask q) = (fun a ↦ (a, [⟨q, a⟩])) <$> Rpm.Free.ask q := rfl
    rw [e, bind_map_left]
    refine bind_congr fun a ↦ ?_
    rw [Functor.map_map]
    exact fst_recorded (k a)

/-- The setup's commitment over the random permutation. -/
def setupC (deployment : Deployment) : Rpm.Comp (Option LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> LeanPcs.Prover.commit Rpm.queryPermutation (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape)

/-- What the experiment does after the setup's commitment. -/
def afterSetup (deployment : Deployment) (adversary : CompletenessAdversary) : Option LeanPcs.Commitment →
    Rpm.Comp IOut
  | none => adversary default >>= fun choice ↦ pure (failOut choice .setup)
  | some c => adversary c >>= fun choice ↦ tailG Rpm.queryPermutation deployment c choice

/-- **The staged experiment, split**: the setup's commitment, then the adversary's choice and the honest tail. -/
theorem expI_eq (deployment : Deployment) (adversary : CompletenessAdversary) :
    expI deployment adversary = setupC deployment >>= afterSetup deployment adversary := by
  have h : setupC deployment = Prod.fst <$> setup deployment := by
    unfold setupC setup Security.Frame.honestCommitment
    rw [fst_recorded]
  rw [h, bind_map_left]
  unfold expI expS stage0
  simp only [bind_assoc, Membership.Completeness.run_lift_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨co, l⟩ := p
  rcases co with _ | c
  · simp only [afterSetup, bind_assoc, Membership.Completeness.run_lift_bind, map_bind,
      Membership.Completeness.throw_bind', ExceptT.run_throw, map_pure]
    rfl
  · simp only [afterSetup, bind_assoc, Membership.Completeness.run_lift_bind, map_bind, pure_bind]
    refine bind_congr fun choice ↦ ?_
    rw [← expS_tail]

end Pi1.Complete

end
