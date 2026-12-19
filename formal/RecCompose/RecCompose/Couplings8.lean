-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.Couplings
import RecCompose.Part28
import RecCompose.CallsPure8

/-!
# The soundness couplings for π2v8 (`Couplings.lean` against `recSoundnessExperiment8`)

What changes against `Couplings.lean`: the experiments are π2v8's (`recSoundnessExperiment8`, end to end
`recSoundnessExperiment8End`), the contract `contract8With` has six claims and a proof's openings are
`RecProof.openings7`; `loop_le8` and `contract8_le_openSeq` are `loop_le`, `contract_le_openSeq` for six openings.
`openAt`, `openSeq`, `Pi1OpeningsAgree`, the derived adversaries' continuations (`hazardAdversary_eq`, ...) are
`Couplings.lean`'s; the π1 openings' agreement (`pi1OpeningsAgree`) does not read the contract.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **The end-to-end experiment is π2's, the calls dropped.** -/
theorem experimentsAgree8 (D : RecDeployment) : ExperimentsAgree8 D := by
  intro A
  unfold recSoundnessExperiment8End recSoundnessExperiment8
  rw [Rpm.runWithRandomPermutation_map]
  congr 1
  simp only [map_bind, RecDeployment.verifier8With, bind_assoc]
  refine bind_congr fun trees ↦ bind_congr fun p ↦ ?_
  obtain ⟨z, T⟩ := p
  refine bind_congr fun r ↦ ?_
  simp

/-- **The hazard coupling.** -/
theorem hazardCoupling8 (D : RecDeployment) : HazardCoupling8 D := by
  intro A Q hQ
  refine ⟨fun roots evals ↦ ?_, ?_⟩
  · rw [hazardAdversary_eq]
    exact Rpm.queryCost_post _ _ _ (fun _ ↦ rfl) Q (hQ roots)
  unfold recSoundnessExperiment8 pi1HazardExperiment8
  refine Rpm.prEvent_le_of_perm _ _ _ _ fun π ↦ ?_
  simp only [simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun trees ↦ ?_
  rw [hazardAdversary_eq, Rpm.logged_post _ _ _ (fun _ ↦ rfl), simulateQ_map, bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p ↦ ?_
  obtain ⟨z, T⟩ := p
  simp only [simulateQ_pure]
  refine prEvent_bind_le_of_forall_le _ _ _ fun r ↦ ?_
  obtain ⟨acc, calls⟩ := r
  simp only
  refine Rpm.prEvent_pure_le _ _ _ _ fun h1 ↦ ?_
  obtain ⟨s, hs, hz⟩ := h1
  simp only at hs ⊢
  rw [hs]
  exact hz

/-- **The collision coupling.** -/
theorem collisionCoupling8 (D : RecDeployment) : CollisionCoupling8 D := by
  intro A Q hQ
  refine ⟨fun roots evals ↦ ?_, ?_⟩
  · rw [collisionAdversary_eq]
    exact Rpm.queryCost_post _ _ _ (fun _ ↦ rfl) Q (hQ roots)
  unfold recSoundnessExperiment8 collisionExperiment8
  refine Rpm.prEvent_le_of_perm _ _ _ _ fun π ↦ ?_
  simp only [simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun trees ↦ ?_
  rw [collisionAdversary_eq, Rpm.logged_post _ _ _ (fun _ ↦ rfl), simulateQ_map, bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p ↦ ?_
  obtain ⟨z, T⟩ := p
  simp only [simulateQ_pure]
  refine prEvent_bind_le_of_forall_le _ _ _ fun r ↦ ?_
  obtain ⟨acc, calls⟩ := r
  simp only
  refine Rpm.prEvent_pure_le _ _ _ _ fun h1 ↦ ?_
  obtain ⟨s, hs, hz⟩ := h1
  try simp only at hs ⊢
  rw [hs]
  exact hz

/-- **The contract's six openings accept at most as often as its three π1 openings**, over any oracle answers. -/
theorem loop_le8 (I : QueryImpl RandomPermutationOracles ProbComp)
    (calls : List (List (List UInt8))) (hlen : calls.length = 6) (proof : RecProof) (ops : List Pi1Opening)
    (hops : contractPi1Openings calls = some ops) :
    Pr{let x ← simulateQ I (do
        let s ← forIn (calls.zip proof.openings7) true fun x s ↦ do
          let b ← pcsOpenWords queryPermutation x.1 x.2
          pure (ForInStep.yield (s && b))
        pure (s, calls))}[x.1 = true ∧ contractPi1Openings x.2 = some ops] ≤
      Pr{let b ← simulateQ I (openSeq queryPermutation ops proof)}[b = true] := by
  match calls, hlen with
  | [w0, w1, w2, w3, w4, w5], _ =>
    simp only [contractPi1Openings, List.take, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hops
    obtain ⟨x0, h0, _, ⟨x1, h1, _, ⟨x2, h2, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hops

    simp only [RecProof.openings7, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, pcsOpenWords_eq _ _ _ _ h0, pcsOpenWords_eq _ _ _ _ h1,
      pcsOpenWords_eq _ _ _ _ h2, openSeq, List.getD_cons_zero, List.getD_cons_succ]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b0 ↦ ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b1 ↦ ?_
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun b2 ↦ ?_
    refine prEvent_bind_le_of_forall_le _ _ _ fun b3 ↦ ?_
    refine prEvent_bind_le_of_forall_le _ _ _ fun b4 ↦ ?_
    refine prEvent_bind_le_of_forall_le _ _ _ fun b5 ↦ ?_
    refine Rpm.prEvent_pure_le _ _ _ _ fun h ↦ ?_
    simp only [Bool.and_eq_true] at h ⊢
    tauto

/-- **The contract accepts with π1 openings `ops` at most as often as those openings accept**, over any oracle
answers. -/
theorem contract8_le_openSeq (I : QueryImpl RandomPermutationOracles ProbComp) (D : RecDeployment)
    (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) (ops : List Pi1Opening) :
    Pr{let x ← simulateQ I (D.contract8With queryPermutation roots input proof)}[
      x.1 = true ∧ contractPi1Openings x.2 = some ops] ≤
    Pr{let b ← simulateQ I (openSeq queryPermutation ops proof)}[b = true] := by
  unfold RecDeployment.contract8With
  simp only [simulateQ_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun iv ↦ ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun o ↦ ?_
  split
  · rw [simulateQ_pure]
    exact prEvent_pure_le_of_not _ _ (fun h ↦ Bool.false_ne_true h.1) _
  · rename_i r hr
    split_ifs with h1 h3 h2
    · rw [simulateQ_pure]
      exact prEvent_pure_le_of_not _ _ (fun h ↦ Bool.false_ne_true h.1) _
    · rw [simulateQ_pure]
      exact prEvent_pure_le_of_not _ _ (fun h ↦ Bool.false_ne_true h.1) _
    · rw [simulateQ_pure]
      exact prEvent_pure_le_of_not _ _ (fun h ↦ Bool.false_ne_true h.1) _
    · rcases Classical.em (contractPi1Openings (proof.pi1Claims ++ (pcsCalls7 (D.circuitAt roots.pi1).circuit
          (pi1CallsWith D.pi1Calls roots.pi1) (digestBytes roots.pi2) roots.pi2Ood proof.stream r).drop
            D.pi1Calls.length) = some ops) with hops | hops
      · exact loop_le8 I _ (not_not.mp h2) proof ops hops
      · rw [simulateQ_bind]
        refine prEvent_bind_le_of_forall_le _ _ _ fun b ↦ ?_
        rw [simulateQ_pure]
        exact prEvent_pure_le_of_not _ _ (fun h ↦ hops h.2) _

/-- **π1-rec4's coupling.** -/
theorem pi1Coupling8 (D : RecDeployment) (hdecl : DeclaredGood8 D) (hagree : Pi1OpeningsAgree D) : Pi1Coupling8 D := by
  intro hgv A Q hQ
  refine ⟨fun roots evals ↦ ?_, ?_⟩
  · rw [pi1Adversary_eq]
    exact Rpm.queryCost_post _ _ _ (fun _ ↦ rfl) Q (hQ roots)
  refine (prEvent_mono_of_support _ _ (fun z ↦ Pi1Event D z ∧ CallsGood z)
    fun z hz h ↦ ⟨h, hdecl A z hz⟩).trans ?_
  unfold recSoundnessExperiment8 pi1KeccakSoundnessExperiment8
  refine Rpm.prEvent_le_of_perm _ _ _ _ fun π ↦ ?_
  simp only [simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun trees ↦ ?_
  rw [pi1Adversary_eq, Rpm.logged_post _ _ _ (fun _ ↦ rfl), simulateQ_map, bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p ↦ ?_
  obtain ⟨z, T⟩ := p
  simp only
  rcases Classical.em (∃ s ops, recExtractor2 D trees.roots z.1 trees.evaluations T z.2 = some s ∧
      z.2.pi1Claims.mapM claimOfWords = some ops ∧
      Pi1GraphAccepts (pi1GraphAt trees.roots.pi1) (D.pi1IvAt trees.roots.pi1) z.1 s z.2.pi1Claims ∧
      claimCollision (pi1GraphAt trees.roots.pi1) (D.pi1IvAt trees.roots.pi1) z.1 s z.2.pi1Claims = ([], []) ∧
      ¬ RecGraphKeccak.MergeHazardK4 LeanVM.Semantics.keccakF1600 (D.pi1IvAt trees.roots.pi1) z.1.toList s ∧
      ¬ ∃ q, UniKeccak.uniExtractorK D.flock D.pi1 z.1 trees.evaluations T (z.2.pi1Proof s) = some q ∧
        D.pi1.Relation D.flock (z.2.pi1Proof s).rows z.1 q) with hC | hC
  · obtain ⟨s, ops, hs, hops, hga, hcol, hz, hno⟩ := hC
    have hV := hagree hgv trees.roots z.1 z.2 s ops hops hga hcol hz
    rw [hs, Option.getD_some]
    simp only [simulateQ_pure, bind_pure_comp, prEvent_map]
    refine (prEvent_mono _ _ _ ?_).trans ((contract8_le_openSeq _ D trees.roots z.1 z.2 ops).trans ?_)
    · rintro x ⟨⟨ha, -⟩, hg⟩
      obtain ⟨ops', hops', hcon'⟩ := hg ha
      refine ⟨ha, ?_⟩
      have e : ops' = ops := by
        change z.2.pi1Claims.mapM claimOfWords = some ops' at hops'
        rw [hops] at hops'
        exact (Option.some.inj hops').symm
      subst e
      exact hcon'
    · rw [← hV]
      exact prEvent_mono _ _ _ fun b hb ↦ ⟨hb, hno⟩
  · refine prEvent_bind_le_of_forall_le _ _ _ fun r ↦ ?_
    obtain ⟨acc, calls⟩ := r
    refine prEvent_pure_le_of_not _ _ ?_ _
    rintro ⟨⟨ha, s, hs, hga, hcol, hz, hno⟩, hg⟩
    obtain ⟨ops, hops, -⟩ := hg ha
    exact hC ⟨s, ops, hs, hops, hga, hcol, hz, hno⟩


end RecCompose

/-- info: 'RecCompose.experimentsAgree8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.experimentsAgree8

/-- info: 'RecCompose.hazardCoupling8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.hazardCoupling8

/-- info: 'RecCompose.collisionCoupling8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.collisionCoupling8

/-- info: 'RecCompose.pi1Coupling8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.pi1Coupling8
