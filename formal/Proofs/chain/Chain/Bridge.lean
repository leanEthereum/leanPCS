module

public import Chain.Target
import PcsUse.Basic

/-!
# π1's deployment as π2's target

When π1's deployment compiles its recorded graph (`Graphed`), the chain's traced experiment is the target's
(`experimentT_eq_target`), and π2's soundness on the target gives π2's soundness on π1 (`outerSound_of_target`).
-/

@[expose] public section

namespace Chain

open Security Security.Pi1 Spec

variable {d : Deployment} {fold : Spec.Pi2.Fold} {graph : Root → Spec.Record.Graph}

theorem instanceAt_target (h : Graphed d fold graph) (s : Recursion.Setup) :
    d.instanceAt fold s = (targetOf d fold graph).instanceAt s := by
  simp only [Deployment.instanceAt, h.compiled]
  rfl

theorem chainSetup_target (h : Graphed d fold graph) : chainSetup d fold = (targetOf d fold graph).setup := by
  unfold chainSetup Target.setup Protocol.setup
  refine bind_congr fun p ↦ ?_
  obtain ⟨f, log⟩ := p
  rcases f with _ | f
  · rfl
  · dsimp only
    rw [h.compiled f]
    rfl

theorem experimentT_eq_target (h : Graphed d fold graph) (a : FrameAdversary) :
    experimentT d fold a = (targetOf d fold graph).experimentT a := by
  unfold experimentT Target.experimentT
  simp only [chainSetup_target h, instanceAt_target h]
  rfl

theorem extractStream_target (h : Graphed d fold graph) (pcs : Security.LeanPcs.CommitmentExtractor) (s :
                                                                                                       Recursion.Setup)
    (data : Bytes) (log : Rpm.Log) :
    extractStream d fold s pcs data log = (targetOf d fold graph).streamOf pcs s data log := by
  unfold extractStream Target.streamOf
  rw [instanceAt_target h, h.compiled]

/-- The frame's input is its message. -/
theorem publicInputOf_of_inputOf {data : Bytes} {i : Input} (h : inputOf d data = some i) :
    Recursion.publicInputOf data = i.toList := by
  unfold inputOf at h
  rcases hc : Spec.Frame.resolvedClaim data with _ | claim
  · simp [hc] at h
  · simp only [hc, Option.bind_eq_bind, Option.bind_some] at h
    by_cases hk : claim.key = d.key
    · by_cases hl : claim.msg.length = 32
      · simp only [hk, guard_true, Option.pure_def, Option.bind_some, hl, ↓reduceDIte, Option.some.injEq] at h
        subst h
        simp [Recursion.publicInputOf, hc]
      · simp [hk, hl] at h
    · simp [hk] at h

/-- π2's soundness on π1 follows from π2's soundness on π1's deployment as a target. -/
theorem outerSound_of_target (h : Graphed d fold graph) {pcs : Security.LeanPcs.CommitmentExtractor}
    (hs : (targetOf d fold graph).Pi2Sound pcs) : OuterSound d fold pcs := by
  intro a q budget
  rw [experimentT_eq_target h]
  refine (PcsUse.Pr_run_mono _ fun o ho ↦ ?_).trans (hs a q budget)
  obtain ⟨hacc, ⟨s, reduced, hs', hR, hown⟩, hgood⟩ := ho
  rcases hst : o.setup with _ | s0
  · simp [accepted, hst] at hacc
  simp only [accepted, hst, Bool.and_eq_true, Option.isSome_iff_exists] at hacc
  obtain ⟨⟨i, hi⟩, hv⟩ := hacc
  refine ⟨by simp only [Target.accepted, hst, ← instanceAt_target h]; exact hv, ⟨s, reduced, hs', hR, ?_⟩, ?_⟩
  · rw [← instanceAt_target h]; exact hown
  · rintro ⟨s', reduced', stream, claims, hs'', hR', hstream, hrun, -, hhash⟩
    have hrec := h.recorded s'.fixed i stream
    simp only [targetOf, publicInputOf_of_inputOf hi] at hrun
    rw [← hrec, Option.map_eq_some_iff] at hrun
    obtain ⟨C, hC, rfl⟩ := hrun
    exact hgood ⟨s', reduced', i, stream, C, hs'', hR', hi, by rw [extractStream_target h]; exact hstream, hC, hhash⟩

end Chain

end
