module

public import Chain.Complete.Check
public import Chain.Complete.Iface
public import Pi2.Complete.Witness.Facts
import PcsUse.Frame

/-!
# π2's honest witness at a target

This file generalizes `Pi2.Complete.Witness.Facts` to a target. The witness check at one root and its uniformity
(`WitnessUniform`, assumed) give the witness's facts at every first-setup root.
-/

@[expose] public section

namespace Chain.Complete

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Piop Pi2.Circuit Pi2.Sound Pi2.Complete
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
  Common

/-- The witness's facts at a first-setup root where the check holds (`Pi2.Complete.witnessFacts_at`). -/
theorem witnessFacts_at {T : Target} {s : Spec.LeanPcs.Commitment} (hc : witnessCheck T s = true)
    {P S : Bytes} {claims : List Bytes} (hP : P.length = 32) (hrun : (T.graph s).run (T.iv s) P S = some claims) :
    let plan := T.planAt s
    let w := plan.witness (plan.words P S)
    plan.layout.calls = [] ∧ plan.reads w = (claims.map Spec.Frame.claimHash).flatten ∧
      Holds (adapt plan.layout) w (scalarsOf (VerifierSpec.of (adapt plan.layout)) P (plan.reads w)) ∧
      SatAll (adapt plan.layout) (fun i ↦ (adapt plan.layout).sigma.getD i 0)
        (scalarsOf (VerifierSpec.of (adapt plan.layout)) P (plan.reads w)) (wPoly (adapt plan.layout).logN w) ∧
      ∀ i < 2 ^ (adapt plan.layout).logN, (adapt plan.layout).sigma.getD i 0 < 2 ^ extBasis := by
  unfold witnessCheck at hc
  obtain ⟨hsc, hpc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨hal, -⟩ := (Bool.and_eq_true _ _).mp hsc
  obtain ⟨hacc, hlay⟩ := (Bool.and_eq_true _ _).mp hal
  have hl : LayoutFacts (compileLayout T.fold.rows (T.graph s) (T.iv s)) (T.graph s) := layoutFacts_of hlay
  have hf : PlanFacts (planOf T.fold.rows (T.graph s) (T.iv s)) _ _ _ := planFacts_of hpc
  dsimp only [Target.planAt]
  have h3 : claims.length = 3 := by rw [run_length hrun, hl.graphCalls]
  have hreads := reads_honest hacc hf hl hP hrun
  have hsat : SatAll (adapt (compileLayout T.fold.rows (T.graph s) (T.iv s)))
      (fun i ↦ (compileLayout T.fold.rows (T.graph s) (T.iv s)).sigma.getD i 0)
      (scalarsOf (VerifierSpec.of (adapt (compileLayout T.fold.rows (T.graph s) (T.iv s)))) P
        (claims.map Spec.Frame.claimHash).flatten)
      (wPoly (compileLayout T.fold.rows (T.graph s) (T.iv s)).logN
        ((planOf T.fold.rows (T.graph s) (T.iv s)).witness
          ((planOf T.fold.rows (T.graph s) (T.iv s)).words P S))) := by
    match claims, h3, hrun with
    | [c0, c1, c2], _, hrun =>
      have e : ([c0, c1, c2].map Spec.Frame.claimHash).flatten =
          Spec.Frame.claimHash c0 ++ Spec.Frame.claimHash c1 ++ Spec.Frame.claimHash c2 := by simp
      rw [e,
          scalarsOf_hashes hl.reads P (PcsUse.length_claimHash _)
            (PcsUse.length_claimHash _) (PcsUse.length_claimHash _)]
      have hs := satAll_honest hacc hf hl hP hrun
      simp only [List.map_cons, List.map_nil] at hs
      exact hs
  refine ⟨by rw [planOf_layout]; exact hl.calls, hreads, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [adapt_logN, witness_size]
  · rw [hreads, adapt_logN, planOf_layout]
    simp only [adapt_sigma]
    exact satisfies_of_satAll hsat
  · rw [hreads, adapt_logN, planOf_layout]
    simp only [adapt_sigma]
    exact hsat
  · rw [adapt_logN, planOf_layout, adapt_sigma]
    intro i hi
    have hs := (sigmaOk_spec hl.sigma).1 i hi
    have h24 := (shapeOk_spec hl.shape).logN_le
    have hJ := (shapeOk_spec hl.shape).pubJ_le
    simp only [pubJ, adapt_publicTerms, List.length_map, List.length_zipIdx, adapt_logN] at hJ h24
    have : 2 ^ (compileLayout T.fold.rows (T.graph s) (T.iv s)).logN ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right (by decide) h24
    unfold extBasis; omega

/-- The witness's facts at a target (`WitnessFacts`), from the check at every first-setup root
(`Pi2.Complete.witnessFacts_of`). -/
theorem witnessFacts_of {T : Target} (h : ∀ s, witnessCheck T s = true) : WitnessFacts T :=
  fun s _ _ _ hP hrun ↦ witnessFacts_at (h s) hP hrun

/-- The check is uniform in the first setup's root (`Pi2.Complete.WitnessUniform`, assumed, not proved). Its value
at every root is its value at `root`. -/
def WitnessUniform (T : Target) (root : Spec.LeanPcs.Commitment) : Prop :=
  ∀ s, witnessCheck T s = witnessCheck T root

/-- `witnessCheck` at every first-setup root, from its uniformity and its value at `root`
(`Pi2.Complete.witnessCheck_all`). -/
theorem witnessCheck_all {T : Target} {root : Spec.LeanPcs.Commitment} (hu : WitnessUniform T root)
    (he : witnessCheck T root = true) : ∀ s, witnessCheck T s = true :=
  fun s ↦ (hu s).trans he

/-- Soundness's check at every first-setup root, from the same (`Pi2.Complete.setupCheck_all`). -/
theorem setupCheck_all {T : Target} {root : Spec.LeanPcs.Commitment} (hu : WitnessUniform T root)
    (he : witnessCheck T root = true) : ∀ s, T.setupCheck s = true :=
  fun s ↦ ((Bool.and_eq_true _ _).mp (witnessCheck_all hu he s)).1

/-- The witness's facts at a target, from the uniformity and the check at `root` (`Pi2.Complete.witnessFacts`). -/
theorem witnessFacts {T : Target} {root : Spec.LeanPcs.Commitment} (hu : WitnessUniform T root)
    (he : witnessCheck T root = true) : WitnessFacts T :=
  witnessFacts_of (witnessCheck_all hu he)

/-- The plan's witness is not zero at a first-setup root where the check holds (`Pi2.Complete.wPoly_ne_zero_at`). -/
theorem wPoly_ne_zero_at {T : Target} {s : Spec.LeanPcs.Commitment} (hc : witnessCheck T s = true) (P S : Bytes) :
    let plan := T.planAt s
    wPoly (adapt plan.layout).logN (plan.witness (plan.words P S)) ≠ 0 := by
  unfold witnessCheck at hc
  obtain ⟨hsc, hpc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨hal, -⟩ := (Bool.and_eq_true _ _).mp hsc
  obtain ⟨-, hlay⟩ := (Bool.and_eq_true _ _).mp hal
  have hl : LayoutFacts (compileLayout T.fold.rows (T.graph s) (T.iv s)) (T.graph s) := layoutFacts_of hlay
  have hf : PlanFacts (planOf T.fold.rows (T.graph s) (T.iv s)) _ _ _ := planFacts_of hpc
  have h24 := (shapeOk_spec hl.shape).logN_le
  simp only [adapt_logN] at h24
  dsimp only [Target.planAt]
  rw [adapt_logN]
  refine wPoly_ne_zero_of_facts hf ?_ P S
  rw [planOf_layout]
  unfold extBasis
  omega

/-- The plan's witness is not zero at a target, from the uniformity and the check at `root`
(`Pi2.Complete.witnessFacts_wPoly`). -/
theorem witnessFacts_wPoly {T : Target} {root : Spec.LeanPcs.Commitment} (hu : WitnessUniform T root)
    (he : witnessCheck T root = true) :
    ∀ (s : Spec.LeanPcs.Commitment) (P S : Bytes),
      let plan := T.planAt s
      wPoly (adapt plan.layout).logN (plan.witness (plan.words P S)) ≠ 0 :=
  fun s P S ↦ wPoly_ne_zero_at (witnessCheck_all hu he s) P S

end Chain.Complete

end
