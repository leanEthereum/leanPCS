-- New here: π1-rec4's completeness experiment with each stop of the honest run named.
module

public import Pi1.Complete.Staged
public import Security.Pi1
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.Honest

/-!
# The completeness experiment, staged

`Security.Pi1.completenessExperiment` returns the choice and the verdict. **`expI`** is the same experiment with the
honest prover staged (`proveAll`) and its stop named (`IOut.fail`): the setup and the adversary's choice (`stage0`), the
staged prover (`proveOf`), the verdict (`frameS`, π1's acceptance `acceptsG` over the random permutation, which is
`Security.Pi1.acceptsWith`). **`completenessExperiment_eq`**: the experiment is `expI`, read.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open Membership.Completeness PcsUse.Honest (AlwaysE PcsUse.Honest.AlwaysE.mono alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw mergeE
  bind_congr_always)

/-- **π1 accepted, over one permutation** in any monad: `Security.Pi1.acceptsWith` with its openings' verifier over the
same permutation. -/
def acceptsG {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (deployment : Deployment)
    (setup : LeanPcs.Commitment) (attempt : Attempt) : m Bool := do
  match ← Spec.Pi1.verifyWith π deployment.shape setup deployment.programIv attempt.publicInput attempt.stream with
  | none => pure false
  | some claims =>
    let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
      LeanPcs.verifyBytesWith π Spec.Frame.logInvRate claim proof
    return attempt.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && verdicts.all id

theorem acceptsWith_eq (deployment : Deployment) (setup : LeanPcs.Commitment) (attempt : Attempt) :
    acceptsWith Rpm.queryPermutation deployment setup attempt = acceptsG Rpm.queryPermutation deployment setup attempt :=
  rfl

/-! ## The staged prover's stops -/

section AlwaysProve

variable {ε : Type} (err : Fail → ε)

/-- **The staged prover stops only at a named stage.** -/
theorem alwaysE_proveAll (shape : Shape) (programIv : Bytes) (program : KeccakVm.Program) (publicInput : Bytes)
    (witness : KeccakVm.Witness) :
    AlwaysE (proveAll Rpm.queryPermutation Rpm.queryPermutation err shape programIv program publicInput witness)
      fun e ↦ ∃ f, e = err f := by
  unfold proveAll commitS someOrS
  split
  swap
  · exact alwaysE_throw ⟨_, rfl⟩
  refine alwaysE_bind (alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_) fun c1 ↦ ?_
  · split
    · exact alwaysE_pure _ _
    · exact alwaysE_throw ⟨_, rfl⟩
  refine alwaysE_bind (alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_) fun f ↦ ?_
  · split
    · exact alwaysE_pure _ _
    · exact alwaysE_throw ⟨_, rfl⟩
  refine alwaysE_bind (alwaysE_lift _ _) fun seed ↦ alwaysE_bind (alwaysE_lift _ _) fun r ↦ ?_
  split
  · refine alwaysE_bind (alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_) fun c2c ↦ ?_
    · split
      · exact alwaysE_pure _ _
      · exact alwaysE_throw ⟨_, rfl⟩
    refine alwaysE_bind (alwaysE_lift _ _) fun r' ↦ ?_
    split
    · split
      · refine alwaysE_bind (alwaysE_lift _ _) fun o1 ↦ alwaysE_bind (alwaysE_lift _ _) fun o2 ↦
          alwaysE_bind (alwaysE_lift _ _) fun o3 ↦ ?_
        split
        · exact alwaysE_pure _ _
        · exact alwaysE_throw ⟨_, rfl⟩
      · refine alwaysE_bind (alwaysE_lift _ _) fun openings ↦ ?_
        split
        · exact alwaysE_pure _ _
        · exact alwaysE_throw ⟨_, rfl⟩
    · exact alwaysE_throw ⟨_, rfl⟩
  · exact alwaysE_throw ⟨_, rfl⟩

end AlwaysProve

/-! ## The experiment with its stop named -/

/-- **The outcome with the stop named** (`none`: the proof was made and checked). -/
structure IOut where
  choice : CompletenessChoice
  fail : Option Fail
  verdict : Bool

/-- A stop at `f`. -/
def failOut (choice : CompletenessChoice) (f : Fail) : IOut := ⟨choice, some f, false⟩

/-- **The setup and the adversary's choice**; a stop if the setup has no commitment. -/
def stage0 (deployment : Deployment) (adversary : CompletenessAdversary) :
    ExceptT IOut Rpm.Comp (LeanPcs.Commitment × CompletenessChoice) := do
  let (commitment, _) ← (setup deployment : Rpm.Comp _)
  match commitment with
  | none =>
    let choice ← (adversary default : Rpm.Comp _)
    throw (failOut choice .setup)
  | some commitment =>
    let choice ← (adversary commitment : Rpm.Comp _)
    pure (commitment, choice)

/-- The honest prover of a choice, staged, its stops the choice's. -/
abbrev proveOf (deployment : Deployment) (choice : CompletenessChoice) : ExceptT IOut Rpm.Comp Proof :=
  proveAll Rpm.queryPermutation Rpm.queryPermutation (failOut choice) deployment.shape deployment.programIv
    deployment.program choice.publicInput choice.witness

/-- **The honest proof checked.** -/
def frameS (deployment : Deployment) (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) (proof : Proof) :
    ExceptT IOut Rpm.Comp IOut := do
  let v ← (acceptsG Rpm.queryPermutation deployment commitment ⟨choice.publicInput, proof.stream, proof.openings⟩ :
    Rpm.Comp _)
  pure ⟨choice, none, v⟩

/-- **The staged experiment.** -/
def expS (deployment : Deployment) (adversary : CompletenessAdversary) : ExceptT IOut Rpm.Comp IOut := do
  let b ← stage0 deployment adversary
  let proof ← proveOf deployment b.2
  frameS deployment b.1 b.2 proof

/-- **The experiment with its stop named.** -/
def expI (deployment : Deployment) (adversary : CompletenessAdversary) : Rpm.Comp IOut :=
  mergeE <$> (expS deployment adversary).run

/-- **The completeness experiment is the staged one, read.** -/
theorem completenessExperiment_eq (deployment : Deployment) (adversary : CompletenessAdversary) :
    completenessExperiment deployment adversary = (fun o ↦ (o.choice, o.verdict)) <$> expI deployment adversary := by
  unfold completenessExperiment expI expS stage0
  simp only [bind_assoc, PcsUse.Honest.run_lift_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨commitment, log⟩ := p
  rcases commitment with _ | commitment
  · simp only [bind_assoc, PcsUse.Honest.run_lift_bind, map_bind,
      PcsUse.Honest.throw_bind', ExceptT.run_throw, map_pure]
    rfl
  · simp only [bind_assoc, PcsUse.Honest.run_lift_bind, map_bind, pure_bind]
    refine bind_congr fun choice ↦ ?_
    rw [proveWith_eq Rpm.queryPermutation Rpm.queryPermutation (failOut choice), bind_map_left, ExceptT.run_bind]
    simp only [map_bind]
    refine bind_congr_always (alwaysE_proveAll (failOut choice) _ _ _ _ _) fun r hr ↦ ?_
    rcases r with e | proof
    · obtain ⟨f, rfl⟩ := hr _ rfl
      rfl
    · simp only [Except.toOption, frameS, bind_assoc, PcsUse.Honest.run_lift_bind, map_bind,
        ExceptT.run_pure, map_pure, acceptsWith_eq]
      rfl

end Pi1.Complete

/-- info: 'Pi1.Complete.completenessExperiment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.completenessExperiment_eq

end
