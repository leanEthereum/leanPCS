-- New here: the deployed prover's reported runs are rare: `DeployedBad`, hence the first step of membership's zero
-- knowledge.
module

public import Membership.Zk.Compose.Real.BadRun
public import Membership.Zk.Compose.Real.BadCost
public import Membership.Zk.Compose.Real.Unif

/-!
# The deployed prover's reported runs are rare

On every recorded run of the reporting game (`deployedGameF`) a report is a degenerate event of the transcript
(`always_recorded_deployedGameF`, from `good_proveCellsHFG` at the deployed index), so a capacity collision
(`PcsUse.capBad_le`), a fresh Keccak-256 answer whose challenge lies in `fixedSet` (at most `2^68` values, `2^196`
digests: `PcsUse.fresh_le`) or a fresh duplex answer whose challenge is in `K` (`2^192` digests:
`PcsUse.rawFresh_le`): `17 / 2^128` a call. The game makes at most `N + 2^33` calls (`deployedGameF_cost`), so:

* **`deployedBad_holds`**: `DeployedBad`, given `wiringCheck`;
* **`realClosePre_holds`**: the first step of membership's zero knowledge.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs Spec.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec Spec.Membership
open PcsUse (Always)
open Security.Frame (recorded)
open Spec.LeanPcs (inK)

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## The deployed prover's reports -/

/-- **The deployed prover's reports are degenerate events**, given `wiringCheck`. -/
theorem good_deployedF (hW : Completeness.wiringCheck = true) (st : Statement) (w : Witness) :
    Good [] (deployedF st w) := by
  unfold deployedF proveCellsHF proveCellsHFAt
  refine good_proveCellsHFG _ _ _ _ _ _ _ ?_ ?_ ?_ Completeness.logRows_circuit ?_ ?_ []
  · rw [Completeness.deployedIndex_vars]; decide
  · rw [Completeness.deployedIndex_vars]; decide
  · rw [Completeness.deployedIndex_vars]; decide
  · intro u v α h
    simp only [Completeness.vars_sub_one] at h
    exact tData_none_mem hW (st := st) (u := u) (v := v) h
  · intro words α s t r x c sum nU nV cl hcl hs ht
    exact hides_of_claimsAt (by rw [Completeness.logRows_circuit]; exact hcl) hs ht

/-- **The reporting game's reports are degenerate events of its transcript**, given `wiringCheck`. -/
theorem always_recorded_deployedGameF (hW : Completeness.wiringCheck = true) {γ : Type} (pre : Rpm.Comp γ)
    (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool) :
    Always (recorded (deployedGameF pre sel dec)) fun p ↦ p.1.2 = true → Ev (LeanPcs.commitQueries p.2) := by
  unfold deployedGameF
  refine PcsUse.always_recorded_bind (PcsUse.Chain.always_true _) fun p _ ↦ ?_
  rcases hs : sel p.1 with _ | ⟨st, w⟩
  · simp only [PcsUse.recorded_pure]
    intro h
    cases h
  · refine PcsUse.always_recorded_bind (good_deployedF hW st w) fun q hq ↦ ?_
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ((PcsUse.Chain.always_true _).mono fun r _ h ↦ ?_)
    exact (hq h).mono fun e he ↦ by
      simp only [List.nil_append] at he
      exact PcsUse.mem_commitQueries_append_right (PcsUse.mem_commitQueries_append_left he)

/-! ## The bound -/

theorem card_fixedSet_le : fixedSet.card ≤ 2 ^ 68 := by
  have hA : Completeness.alphaBad.card ≤ 2 ^ 24 + 6 :=
    (Finset.card_le_card Finset.subset_union_left).trans Completeness.card_alphaBadC_le
  have _ : LeanPcs.Zk.Masked.ZkLayout := Membership.Zk.W.wZkLayout
  have hK : (Finset.univ.filter fun e : E ↦ inK e = true).card ≤ 2 ^ 64 := LeanPcs.Zk.card_filter_inK_le
  have hS := card_sNear_le
  have h1 := Finset.card_union_le (Completeness.alphaBad ∪ sNear ∪ {1}) (Finset.univ.filter fun e : E ↦ inK e = true)
  have h2 := Finset.card_union_le (Completeness.alphaBad ∪ sNear) {1}
  have h3 := Finset.card_union_le Completeness.alphaBad sNear
  have h4 : ({1} : Finset E).card = 1 := Finset.card_singleton _
  unfold fixedSet
  omega

/-- **The first step of membership's zero knowledge**, from the deployed prover's reported runs' bound (`DeployedBad`,
assembled from `BadAt.lean`, the flags and `GapArith.lean`). -/
theorem realClosePre_holds (hb : DeployedBad) : RealClosePre :=
  realClosePre_of_bad hb

end Membership.Zk.Compose

end
