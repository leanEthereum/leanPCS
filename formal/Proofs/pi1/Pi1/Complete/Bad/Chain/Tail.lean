-- New here: the honest tail's forward calls reach the point draw's sponge.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Glue.Defs

/-!
# The point draw's calls are the honest tail's

The honest tail as forward calls (`tailG fwdF`), at a function `g`: its staged prover commits `C1` and the setup,
makes the seed, runs the writer before `C2`'s commitment (`front`), commits `C2`, then the writer after it (`back`),
whose first steps write `C2`'s root and out-of-domain answer and draw the point (`sampleWideW … 5`): Keccak-256 of the
channel's absorbed bytes. Each step, as forward calls, has at `g` the value of the step in `Id` at `g`, its tape kept
(`evalAt_commit`, `evalAt_seedOf`, `evalAt_front`), so **the point draw's forward calls are the honest tail's**
(`pointSponge_mem_tail`), given the honest run's values at `g` up to `C2`'s commitment.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse.Honest (FComp evalAt fwdF evalAt_bind evalAt_fwdF evalAt_morphism_pure liftId liftId_pure
  liftId_bind)

/-! ## Steps at a function -/

/-- A computation whose value at `g` is `v` keeps the tape. -/
theorem evalAt_run_of_eq {α : Type} {g : KeccakState → KeccakState} {X : FComp α} {v : α} (h : evalAt g X = pure v)
    (t : List ℕ) : (evalAt g X).run t = (v, t) := by
  rw [h]; rfl

theorem evalAt_commit (g : KeccakState → KeccakState) (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    evalAt g (LeanPcs.Prover.commit fwdF shape w) = pure (Id.run (LeanPcs.Prover.commit (M := Id) g shape w)) := by
  rw [LeanPcs.Natural.commit_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a)
    (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact PcsUse.Honest.commit_pure g shape w

/-- `seedOf` over forward calls evaluates at `g` to its pure value. -/
theorem evalAt_seedOf (g : KeccakState → KeccakState) (shape : Shape) (programIv publicInput : Bytes)
    (f : LeanPcs.Commitment) :
    evalAt g (seedOf fwdF shape programIv publicInput f) =
      pure (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) shape programIv publicInput f)) := by
  rw [seedOf_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a) (fun x f ↦ evalAt_bind g x f)]
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h]
  exact (seedOf_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (fun x ↦ (pure (g x) : Id _)) _ _ _ _).symm

theorem evalAt_front (g : KeccakState → KeccakState) (shape : Shape) (program : Spec.KeccakVm.Program)
    (trace : Trace) (z : Array K) (c1 : LeanPcs.Commitment) (c : KeccakChannel) :
    evalAt g ((front fwdF shape program trace z c1).run c) =
      pure (Id.run ((front (m := Id) (fun x ↦ pure (g x)) shape program trace z c1).run c)) := by
  have h1 : evalAt g ((front fwdF shape program trace z c1).run c) =
      (front (fun x ↦ evalAt g (fwdF x)) shape program trace z c1).run c :=
    front_natural (fun {_} x ↦ evalAt g x) (fun a ↦ evalAt_morphism_pure g a) (fun x f ↦ evalAt_bind g x f) fwdF
      shape program trace z c1 c
  have h : (fun x ↦ evalAt g (fwdF x)) = fun x ↦ pure (g x) := funext (evalAt_fwdF g)
  rw [h1, h]
  exact (front_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind (fun x ↦ (pure (g x) : Id _)) _ _ _ _ _ c).symm

/-! ## Staged steps -/

section Staged

variable {ε α β : Type} (g : KeccakState → KeccakState)

/-- A forward call of `f a`, `a` the value of `x`, is one of `lift x >>= f`. -/
theorem mem_lift_bind {x : FComp α} {f : α → ExceptT ε FComp β} {t t' : List ℕ} {a : α}
    (hx : (evalAt g x).run t = (a, t')) {y : KeccakState} (h : y ∈ fwdLog g (f a).run t') :
    y ∈ fwdLog g ((monadLift x : ExceptT ε FComp α) >>= f).run t := by
  rw [run_lift_bind]
  exact mem_fwdLog_bind_right g hx h

/-- A forward call of `x` is a forward call of `lift x >>= f`. -/
theorem mem_lift_bind_left {x : FComp α} {f : α → ExceptT ε FComp β} {t : List ℕ} {y : KeccakState}
    (h : y ∈ fwdLog g x t) : y ∈ fwdLog g ((monadLift x : ExceptT ε FComp α) >>= f).run t := by
  rw [run_lift_bind]
  exact mem_fwdLog_bind_left g h

/-- A forward call of the continuation on `c` is one of `commitS` followed by it. -/
theorem mem_commitS_bind {err : Fail → ε} {shape : LeanPcs.Shape} {w : Vector K (2 ^ shape.n)}
    {c : LeanPcs.Prover.Committed shape} (hc : Id.run (LeanPcs.Prover.commit (M := Id) g shape w) = some c)
    {f : LeanPcs.Prover.Committed shape → ExceptT ε FComp β} {t : List ℕ} {y : KeccakState}
    (h : y ∈ fwdLog g (f c).run t) : y ∈ fwdLog g ((commitS fwdF err shape w >>= f).run) t := by
  unfold commitS someOrS
  rw [bind_assoc]
  refine mem_lift_bind g (evalAt_run_of_eq (by rw [evalAt_commit, hc]) t) ?_
  show y ∈ fwdLog g ((pure c >>= f : ExceptT ε FComp β).run) t
  rw [pure_bind]
  exact h

end Staged

/-! ## The writer's steps -/

section Writer

variable {α β : Type} (g : KeccakState → KeccakState)

/-- A forward call of `p` is a forward call of `p >>= f`. -/
theorem mem_writer_bind_left {p : WriterM FComp α} {f : α → WriterM FComp β} {c : KeccakChannel} {t : List ℕ}
    {y : KeccakState} (h : y ∈ fwdLog g (p.run c) t) : y ∈ fwdLog g ((p >>= f).run c) t := by
  rw [StateT.run_bind]
  exact mem_fwdLog_bind_left g h

theorem mem_writer_bind_right {p : WriterM FComp α} {f : α → WriterM FComp β} {c c' : KeccakChannel} {t t' : List ℕ}
    {a : α} (hp : (evalAt g (p.run c)).run t = ((a, c'), t')) {y : KeccakState} (h : y ∈ fwdLog g ((f a).run c') t') :
    y ∈ fwdLog g ((p >>= f).run c) t := by
  rw [StateT.run_bind]
  exact mem_fwdLog_bind_right g hp h

/-- **The point draw's sponge in the writer after `C2`'s commitment**: its Keccak-256 of the channel's absorbed
bytes, after `C2`'s root and out-of-domain answer. -/
theorem mem_back (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (c : KeccakChannel) (t : List ℕ) {y : KeccakState}
    (h : y ∈ fwdLog g (keccakStateWith fwdF (((c.write (LeanPcs.digestBytes c2com.root)).write
      (scalarBytes c2com.oodValue)).absorbing)) t) :
    y ∈ fwdLog g ((back fwdF shape seed publicInput trace c1w fw c2 alphas beta c2com).run c) t := by
  rw [Glue.back_eq]
  refine mem_writer_bind_left g ?_
  unfold Glue.backPre
  refine mem_writer_bind_right g (a := ()) (c' := c.write (LeanPcs.digestBytes c2com.root)) (t' := t) rfl ?_
  refine mem_writer_bind_right g (a := ()) (t' := t) rfl ?_
  refine mem_writer_bind_left g ?_
  rw [sampleWideW_run, sampleWideWith_eq, fwdLog_map, keccak256RateWith, fwdLog_map]
  exact h

end Writer

/-! ## The honest tail -/

/-- **The point draw's forward calls are the honest tail's**: given the honest run's values at `g` up to `C2`'s
commitment (the trace, `C1`'s and the setup's commitments, the seed, the writer before `C2`'s commitment and its
channel `cF`, `C2`'s commitment), every forward input of the point draw's Keccak-256 (of the channel `cF` after `C2`'s
root and out-of-domain answer) is one of the honest tail's at `g`. -/
theorem pointSponge_mem_tail (g : KeccakState → KeccakState) (deployment : Deployment)
    (commitment : LeanPcs.Commitment) (choice : CompletenessChoice) {trace : Trace}
    (htr : traceOf deployment.shape deployment.program choice.publicInput choice.witness = some trace)
    {c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)}
    (hc1 : Id.run (LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))) = some c1)
    {f : LeanPcs.Prover.Committed (setupShape deployment.shape)}
    (hf : Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
      (setupWords deployment.program deployment.shape)) = some f)
    {c2 : C2Data} {alphas : List E} {beta : E} {cF : KeccakChannel}
    (hr : Id.run ((front (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.program trace (qflockOf trace)
      c1.commitment).run (KeccakChannel.writer (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape
        deployment.programIv choice.publicInput f.commitment)))) = (some (c2, alphas, beta), cF))
    {c2c : LeanPcs.Prover.Committed (c2Shape deployment.shape c2)}
    (hc2c : Id.run (LeanPcs.Prover.commit (M := Id) g (c2Shape deployment.shape c2) (c2Vector deployment.shape c2)) =
      some c2c)
    (t : List ℕ) {y : KeccakState}
    (h : y ∈ fwdLog g (keccakStateWith fwdF (((cF.write (LeanPcs.digestBytes c2c.commitment.root)).write
      (scalarBytes c2c.commitment.oodValue)).absorbing)) t) :
    y ∈ fwdLog g (tailG fwdF deployment commitment choice) t := by
  unfold tailG
  rw [fwdLog_map, ExceptT.run_bind]
  refine mem_fwdLog_bind_left g ?_
  unfold proveAll
  simp only [htr]
  refine mem_commitS_bind g hc1 ?_
  refine mem_commitS_bind g hf ?_
  refine mem_lift_bind g (evalAt_run_of_eq (evalAt_seedOf g _ _ _ _) t) ?_
  refine mem_lift_bind g (evalAt_run_of_eq (by rw [evalAt_front, hr]) t) ?_
  refine mem_commitS_bind g hc2c ?_
  refine mem_lift_bind_left g ?_
  exact mem_back g _ _ _ _ _ _ _ _ _ _ cF t h

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.pointSponge_mem_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.pointSponge_mem_tail
