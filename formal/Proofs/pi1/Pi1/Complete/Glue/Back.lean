-- New here: the honest writer after `C2`'s commitment, and the verifier's end, on the honest stages.
module

public import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Glue.Main
import Pi1.Complete.Glue.Writer
import Pi1.Complete.Core.Batch.Good.Sizes
import Pi1.Complete.Core.Batch.Weights.OnCube
import Pi1.Complete.Core.Batch.Inner.End
public import Pi1.Complete.Core.Batch.Inner.Finish
import Pi1.Complete.TraceShape
import Pi1.Complete.Shapes
import Pi1.Ids.RingIn
import Pi1.Sound.Link.Shapes

/-!
# After `C2`'s commitment

On the honest stages, given the pieces:
* the prover's combined claims are the honest output (`combinedOn_eq`, from `PrefixRun`);
* the batch reads every honest relation (`relReads_of`), so `finish_of_reads` applies (`batch_of`): the batching
  sumcheck makes a point, and the verifier's `finish` read on its bytes returns the honest openings, its terminal
  zero;
* the writer after `C2`'s commitment returns the claims' commitments `C1`, `C2`, the setup and the batch's point
  (`back_run`).
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## The writer's states -/

/-- The writer's state after Flock is written. -/
theorem written_cF (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) : Written s.cF := by
  obtain ⟨hkv, hfit, hpi⟩ := hV
  have hTF := P.traceFacts _ _ _ _ _ hkv hfit (validate_of hD) s.htrace
  obtain ⟨-, -, hh⟩ := traceOf_shape s.htrace
  have hW : Written s.cA := by
    have := (ext_frontA g s.trace s.c1.commitment (KeccakChannel.writer s.seed) (Written.writer _)).1
    rwa [s.hA] at this
  obtain ⟨point, slices, cF, B, zs, hrun, hw, -⟩ := P.flock g s.trace hTF.valid s.cA hW (s.bus.getD 3 0)
  have h2 := s.hF
  rw [← hh, hrun] at h2
  have : cF = s.cF := congrArg (fun p : Option (List E × List E) × KeccakChannel ↦ p.2) h2
  rwa [← this]

/-- The writer's state after the late draw. -/
theorem written_cP (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) : Written s.cP := by
  have := (ext_backPre g s.trace s.c1.words.toArray s.f.words.toArray s.c2 (busSquares (s.bus.getD 0 0) 4)
    (s.bus.getD 1 0) s.c2c.commitment s.cF (written_cF P hD hV s)).1
  rwa [s.hP] at this

/-! ## The prover's combined claims -/

/-- `KeccakChannel.start` is the writer of the seed with `S` in its stream. -/
theorem start_eq (seed S : Bytes) :
    KeccakChannel.start seed S = R (KeccakChannel.writer seed) (S ++ []) #[] := by
  simp [R, KeccakChannel.start, KeccakChannel.writer, KeccakChannel.on]

/-- **The prover's combined claims are the honest output.** -/
theorem combinedOn_eq (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) :
    combinedOn (permOf g) deployment.shape s.seed choice.publicInput s.cP.stream.toList = pure (some s.out) := by
  obtain ⟨zs, -, hrun⟩ := P.prefixRun g deployment hD choice hV s
  have hP := written_cP P hD hV s
  unfold combinedOn
  have e := hrun [] #[]
  rw [List.append_nil] at e
  show (do
      let r ← runC (do
          let out ← reduceCombined deployment.shape (publicWords choice.publicInput)
          if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
          pure out : ChannelM Id (CombinedOut E)) (permOf g) (KeccakChannel.start s.seed s.cP.stream.toList)
      pure (match r.1 with
        | .ok out => some out
        | .error _ => none) : Id _) = _
  rw [start_eq, List.append_nil, runC_bind, e]
  have hc : (R s.cP [] (#[] ++ zs.toArray)).cursor = (R s.cP [] (#[] ++ zs.toArray)).stream.size := by
    have h' : s.cP.cursor = s.cP.stream.size := hP
    simp [R, KeccakChannel.on, h']
  simp only [pure_bind, runC_bind, runC_get, hc, ne_eq, not_true_eq_false, ↓reduceIte, runC_pure]

/-! ## The batch -/

theorem mem_rels {s : Stages g deployment choice} {r : Relation E} (h : r ∈ s.rels) :
    r ∈ honestRelations s.trace deployment.program s.c2 (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0)
      (s.bus.getD 2 0) (s.pointDraw.getD 0 0) ∨
      r = ringRelation s.point s.slices (ringMapOf s.pointDraw s.late) := by
  unfold Stages.rels honestRels at h
  simpa using h

/-- **The batch reads every honest relation**, off a degenerate point draw. -/
theorem relReads_of (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice)
    (hb : ¬ BadBeta s.trace deployment.program (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0))
    (hy : ¬ s.BadY) :
    ∀ c, ∀ r ∈ mine s.rels c,
      RelReads (honestStacks s.trace.shape (c1Of s.trace) (setupOf s.trace deployment.program) s.c2)
        (Pi1.Complete.layoutOf s.out.layouts c) s.out.ringMap (batchVarsOf s.out.layouts) (s.stacks c)
        (mergedPoint (mine s.rels c)) r := by
  intro c r hr
  have hr' := hr
  unfold mine at hr'
  rw [List.mem_filter] at hr'
  obtain ⟨hin, hc⟩ := hr'
  rcases mem_rels hin with h | h
  · obtain ⟨hkv, hfit, hpi⟩ := hV
    have hTF := P.traceFacts _ _ _ _ _ hkv hfit (validate_of hD) s.htrace
    obtain ⟨hlm, hlb, hh⟩ := traceOf_shape s.htrace
    obtain ⟨c2', hc2', hall⟩ := P.relations s.trace deployment.program choice.publicInput hTF
      ⟨deployment.shape, hD, hh, hlm, hlb⟩ (s.bus.getD 0 0)
      (s.bus.getD 1 0) (s.bus.getD 2 0) (s.pointDraw.getD 0 0) hb
    rw [s.hc2] at hc2'
    cases hc2'
    exact Or.inr ⟨hall r h, P.terms g deployment hD choice ⟨hkv, hfit, hpi⟩ s hy c r hr h⟩
  · subst h
    have hc1 : Commitment.c1 = c := by
      simpa [ringRelation, Relation.commitment, Column.commitment] using hc
    subst hc1
    exact Or.inl ⟨s.point, rfl, P.ring g deployment hD choice hV s⟩

/-! ## The layouts -/

/-- The layout of `C2` is `StackLayout.new` of `c2ColumnsOf`. -/
theorem layoutOf_c2 (S : Shape) :
    Pi1.Complete.layoutOf (layoutsOf S) .c2 = StackLayout.new (c2ColumnsOf S) := by
  show StackLayout.new (c2Columns S.heap.h (chunks (constraintCount S)) (Pi1.Ids.leafChunksOf S)) = _
  rw [Pi1.Ids.leafChunksOf_code]
  rfl

/-- **Every stack has variables**, at the reference shapes. -/
theorem vars_pos (hD : deployment.shape ∈ shapes) (c : Commitment) :
    0 < (Pi1.Complete.layoutOf (layoutsOf deployment.shape) c).vars := by
  have h1 : (StackLayout.new (c1Columns deployment.shape)).vars = (c1Shape deployment.shape).n := rfl
  have h3 : (StackLayout.new (setupColumns deployment.shape)).vars = (setupShape deployment.shape).n := rfl
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  cases c
  · rw [Pi1.Complete.Good.layoutOf_layoutsOf_c1, h1]
    rcases hD with h | h <;> rw [h]
    · rw [c1Shape_reference]; decide
    · rw [c1Shape_bench8]; decide
  · rw [layoutOf_c2]
    show 0 < c2Vars deployment.shape
    rcases hD with h | h <;> rw [h]
    · rw [Pi1.Sound.Link.c2Vars_reference]; decide
    · rw [Pi1.Sound.Link.c2Vars_bench8]; decide
  · rw [Pi1.Complete.Good.layoutOf_layoutsOf_setup, h3]
    rcases hD with h | h <;> rw [h]
    · rw [setupShape_reference]; decide
    · rw [setupShape_bench8]; decide

/-- **The batch on the honest stages**: the batching sumcheck makes a point, and the verifier's `finish` read on
its bytes returns the honest openings, its terminal zero. -/
theorem batch_of (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice)
    (hb : ¬ BadBeta s.trace deployment.program (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0))
    (hy : ¬ s.BadY) :
    ∃ (point values : List E) (c' : KeccakChannel) (B : Bytes),
      (batchProve (permOf g) s.out.combined s.out.layouts s.out.ringMap s.out.lambda s.stacks).run s.cP =
        pure (some (point, values), c') ∧
      Written c' ∧ c'.stream.toList = s.cP.stream.toList ++ B ∧ point.length = batchVarsOf s.out.layouts ∧
      ∀ (rest : Bytes) (Z : Array E),
        runC (finish s.out : ChannelM Id (Reduced E)) (permOf g) (R s.cP (B ++ rest) Z) =
          pure (.ok ⟨s.out.roots, s.out.oods, honestOpenings s.out s.stacks point, s.out.relations,
              s.out.layouts.map fun (c, l) ↦ (c, l.vars)⟩,
            R c' rest (Z.push 0)) := by
  have hS : batchV deployment.shape ≤ 64 := batchVars_shapes _ hD
  refine finish_of_reads g s.cP (written_cP P hD hV s) s.out s.rels (s.late.getD 0 0) rfl
    (honestStacks s.trace.shape (c1Of s.trace) (setupOf s.trace deployment.program) s.c2) s.stacks
    (fun x _ ↦ P.sizes g deployment hD choice hV s x.1) (fun x _ ↦ vars_pos hD x.1) hS
    (fun c ↦ limbsSmall_of deployment.shape hS c) (fun x hx tm htm j hj ↦ ?_)
    (weightsOnCube_layoutsOf deployment.shape hD _ _ _ _ (P.good g deployment hD choice hV s hy))
    (relReads_of P hD hV s hb hy)
  obtain ⟨_, -, hlen, -⟩ := (P.good g deployment hD choice hV s hy x hx tm htm).slot j hj
  exact hlen

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.combinedOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.combinedOn_eq

/-- info: 'Pi1.Complete.Glue.relReads_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.relReads_of

/-- info: 'Pi1.Complete.Glue.batch_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.batch_of

/-- info: 'Pi1.Complete.Glue.vars_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.vars_pos
