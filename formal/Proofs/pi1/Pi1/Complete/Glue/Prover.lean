-- New here: the honest staged prover at `g` on the honest stages.
module

public import Pi1.Complete.Glue.Back

/-!
# The honest prover at `g`

On the honest stages, off the degenerate challenges, given the pieces, the staged prover at `g` (`proveAt`) runs to
its openings: `front` returns `C2`'s data (`front_run`), `back` the claims' commitments `C1`, `C2`, the setup and the
batch's point (`back_run`); then it opens the three commitments at that point (`proveAt_eq`): it stops only if an
opening is refused, and otherwise its proof is the written stream with the three openings.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-- **`front` on the honest stages.** -/
theorem front_run (s : Stages g deployment choice) :
    (front (permOf g) deployment.shape deployment.program s.trace (qflockOf s.trace) s.c1.commitment).run
        (KeccakChannel.writer s.seed) =
      pure (some (s.c2, busSquares (s.bus.getD 0 0) 4, s.bus.getD 1 0), s.cF) := by
  rw [front_eq]
  simp only [StateT.run_bind, s.hA, pure_bind, s.hF, s.hc2]
  rfl

/-- **`back` on the honest stages**: the claims' commitments and the batch's point. -/
theorem back_run (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) {point values : List E} {c' : KeccakChannel}
    (hbatch : (batchProve (permOf g) s.out.combined s.out.layouts s.out.ringMap s.out.lambda s.stacks).run s.cP =
      pure (some (point, values), c')) :
    (back (permOf g) deployment.shape s.seed choice.publicInput s.trace s.c1.words.toArray s.f.words.toArray s.c2
        (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0) s.c2c.commitment).run s.cF =
      pure (some ([.c1, .c2, .setup], point), c') := by
  rw [back_eq, StateT.run_bind, s.hP, pure_bind]
  unfold backPost
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift, combinedOn_eq P hD hV s]
  have e : stacksOf s.c1.words.toArray s.f.words.toArray s.c2 = s.stacks := rfl
  rw [e, hbatch, pure_bind, P.order g deployment hD choice hV s]
  rfl

/-- **The staged prover at `g` on the honest stages**: it opens `C1`, `C2` and the setup at the batch's point; it
stops only when an opening is refused. -/
theorem proveAt_eq (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) {point values : List E} {c' : KeccakChannel}
    (hbatch : (batchProve (permOf g) s.out.combined s.out.layouts s.out.ringMap s.out.lambda s.stacks).run s.cP =
      pure (some (point, values), c')) :
    proveAt g deployment choice =
      match Id.run (openingWith (permOf g) s.c1 point), Id.run (openingWith (permOf g) s.c2c point),
        Id.run (openingWith (permOf g) s.f point) with
      | some a1, some a2, some a3 => .ok ⟨c'.stream.toList, [a1, a2, a3]⟩
      | o1, o2, o3 => .error (failOut choice (.opening o1.isNone o2.isNone o3.isNone)) := by
  unfold proveAt proveAll
  rw [s.htrace]
  simp only [commitS, someOrS, s.hc1, s.hf]
  simp only [liftM, ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left, pure_bind,
    ExceptT.run_pure, s.hseed]
  rw [show (fun x ↦ (pure (g x) : Id KeccakState)) = permOf g from rfl, front_run s, pure_bind]
  simp only [s.hc2c, liftM, ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left, pure_bind,
    ExceptT.run_pure]
  rw [back_run P hD hV s hbatch]
  simp only [pure_bind, liftM, ExceptT.run_bind, ExceptT.run_monadLift, monadLift_self, bind_map_left,
    ExceptT.run_pure]
  generalize openingWith (permOf g) s.c1 point = o1
  generalize openingWith (permOf g) s.c2c point = o2
  generalize openingWith (permOf g) s.f point = o3
  rcases o1 with _ | a1 <;> rcases o2 with _ | a2 <;> rcases o3 with _ | a3 <;> rfl

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.proveAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.proveAt_eq

/-- info: 'Pi1.Complete.Glue.back_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.back_run

/-- info: 'Pi1.Complete.Glue.front_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.front_run
