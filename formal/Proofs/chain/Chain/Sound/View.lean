module

public import Chain.Sound.Algebra
public import Pi2.Sound.View

/-!
# The target's traced experiment, finer

This file generalizes `Pi2.Sound.View` to a target. At shaped instances the frame check is the finer check read
coarsely (`acceptsT_eq`), so an event of the traced experiment is an event of the finer one (`Pr_traced`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Target

open Spec Spec.Pi2 Pi2.Sound
open LeanPCS.Security.Recursion (Setup statementOf)
open LeanPCS.Security.Middle (FrameAdversary reduceFrame)

variable (T : Target)

variable {T} in
/-- The algebra's instances have the fold's shape. -/
theorem Algebra.shaped {bad : BadSets} (alg : T.Algebra bad) (st : Setup) : Shaped T.fold (T.instanceAt st) :=
  ⟨alg.hReads st, alg.hFold st, alg.hLogRow st⟩

/-- At a shaped instance, the frame's reduction is the result of the finer `reduceF`. -/
theorem reduceFrame_eq {fold : Fold} {inst : Instance} (h : Shaped fold inst) (input : Bytes) :
    reduceFrame inst input = Prod.snd <$> reduceF fold inst input := by
  unfold reduceFrame reduceF
  rw [verifyWith_eq _ _ fold h.hReads h.hFold h.hLogRow]
  cases publicInputOf (input.take claimBytesLen) with
  | none => simp only [map_pure]
  | some publicInput =>
    simp only [map_bind, map_pure]
    rfl

/-- The frame check, finer. -/
def acceptsF (st : Setup) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option ReadsF) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some statement => do
    let (chain, r) ← reduceF T.fold (T.instanceAt st) input
    match r with
    | none => pure (some ⟨chain, none, none⟩)
    | some reduced =>
      if statementOf (T.instanceAt st) reduced = statement then do
        let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
          Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
        pure (some ⟨chain, some reduced, some verdicts⟩)
      else pure (some ⟨chain, some reduced, none⟩)
  | _, _ => pure none

theorem acceptsT_eq {st : Setup} (h : Shaped T.fold (T.instanceAt st)) (attempt : Security.Frame.Attempt) :
    acceptsT (T.instanceAt st) attempt = (Option.map ReadsF.coarse) <$> T.acceptsF st attempt := by
  unfold acceptsT acceptsF
  cases Spec.Frame.piopInput attempt.data with
  | none => simp only [map_pure, Option.map_none]
  | some input =>
    cases Spec.Frame.statement attempt.data with
    | none => simp only [map_pure, Option.map_none]
    | some statement =>
      simp only
      rw [reduceFrame_eq h, bind_map_left, map_bind]
      refine bind_congr fun p ↦ ?_
      obtain ⟨chain, r⟩ := p
      rcases r with _ | reduced
      · simp only [map_pure, Option.map_some]
        rfl
      · simp only
        split
        · simp only [map_bind, map_pure, Option.map_some]
          rfl
        · simp only [map_pure, Option.map_some]
          rfl

/-- The traced experiment, finer. -/
def experimentF (a : FrameAdversary) : Rpm.Comp OutcomeF := do
  let some s ← T.setup | return ⟨none, default, [], none⟩
  let (attempt, calls) ← Frame.recorded (a s)
  let reads ← T.acceptsF s attempt
  return ⟨some s, attempt, s.log ++ calls, reads⟩

theorem experimentT_eq (h : ∀ st, Shaped T.fold (T.instanceAt st)) (a : FrameAdversary) :
    T.experimentT a = OutcomeF.coarse <$> T.experimentF a := by
  unfold experimentT experimentF
  simp only [map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | setup
  · simp only [map_pure]
    rfl
  · simp only [map_bind, map_pure]
    refine bind_congr fun q ↦ ?_
    rw [T.acceptsT_eq (h setup), bind_map_left]
    rfl

/-- An event of the traced experiment is an event of the finer one. -/
theorem Pr_traced (h : ∀ st, Shaped T.fold (T.instanceAt st)) (a : FrameAdversary) (p : TraceOutcome → Prop) :
    Rpm.Pr (Rpm.run (T.experimentT a)) p = Rpm.Pr (Rpm.run (T.experimentF a)) fun o ↦ p o.coarse := by
  rw [T.experimentT_eq h, PcsUse.run_map, PcsUse.Pr_map]

end Chain.Target

end
