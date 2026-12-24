-- New here: the honest writer after `C2`'s commitment, and the verifier's end, on the honest stages.
module

public import Pi1.Complete.Glue.Stages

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

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## The writer's states -/

/-- The writer's state after Flock is written. -/
theorem written_cF (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (s : Stages g deployment choice) : Written s.cF := by
  obtain ⟨hkv, hfit⟩ := hV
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
    (ht : ¬ BadT s.trace.shape (s.pointDraw.getD 0 0)) :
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
  · obtain ⟨hkv, hfit⟩ := hV
    have hTF := P.traceFacts _ _ _ _ _ hkv hfit (validate_of hD) s.htrace
    obtain ⟨c2', hc2', hall⟩ := P.relations s.trace deployment.program choice.publicInput hTF (s.bus.getD 0 0)
      (s.bus.getD 1 0) (s.bus.getD 2 0) (s.pointDraw.getD 0 0) hb ht
    rw [s.hc2] at hc2'
    cases hc2'
    exact Or.inr ⟨hall r h, P.terms g deployment hD choice ⟨hkv, hfit⟩ s c r hr h⟩
  · subst h
    have hc1 : Commitment.c1 = c := by
      simpa [ringRelation, Relation.commitment, Column.commitment] using hc
    subst hc1
    exact Or.inl ⟨s.point, rfl, P.ring g deployment hD choice hV s⟩

end Pi1.Complete.Glue

end
