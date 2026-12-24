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
`PcsUse.rawFresh_le`). The game makes at most `N + 2^33` calls (`deployedGameF_cost`), so:

* **`deployedBad_holds`**: `DeployedBad`, given `wiringCheck`;
* **`deployedClose_holds`**, **`realClosePre_holds`**: the deployed prover's step and the first step of membership's
  zero knowledge (with `unifCoupling_holds`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Spec Spec.Membership
open PcsUse (Always)
open Security.Frame (recorded)
open LeanPcs (inK)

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
  refine PcsUse.always_recorded_bind (Membership.Soundness.always_true _) fun p _ ↦ ?_
  rcases hs : sel p.1 with _ | ⟨st, w⟩
  · simp only [PcsUse.recorded_pure]
    intro h
    cases h
  · refine PcsUse.always_recorded_bind (good_deployedF hW st w) fun q hq ↦ ?_
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ((Membership.Soundness.always_true _).mono fun r _ h ↦ ?_)
    exact (hq h).mono fun e he ↦ by
      simp only [List.nil_append] at he
      exact mem_right (mem_left he)

/-! ## The bound -/

theorem card_fixedSet_le : fixedSet.card ≤ 2 ^ 68 := by
  have hA : Completeness.alphaBad.card ≤ 2 ^ 24 + 6 :=
    (Finset.card_le_card Finset.subset_union_left).trans Completeness.card_alphaBadC_le
  have _ : LeanPcs.Zk.Masked.ZkLayout := Membership.Zk.W.wZkLayout
  have hK : (Finset.univ.filter fun e : E ↦ inK e = true).card ≤ 2 ^ 64 := LeanPcs.Zk.Masked.card_filter_inK_le
  have hS := card_sNear_le
  have h1 := Finset.card_union_le (Completeness.alphaBad ∪ sNear ∪ {1}) (Finset.univ.filter fun e : E ↦ inK e = true)
  have h2 := Finset.card_union_le (Completeness.alphaBad ∪ sNear) {1}
  have h3 := Finset.card_union_le Completeness.alphaBad sNear
  have h4 : ({1} : Finset E).card = 1 := Finset.card_singleton _
  unfold fixedSet
  omega

set_option exponentiation.threshold 1024 in
/-- The bound's arithmetic. -/
theorem bad_arith (q : ℚ) (hq : 0 ≤ q) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * 2 ^ 196 / 2 ^ 320 + q ^ 2 / 2 ^ 508 +
      (q * 2 ^ 192 / 2 ^ 320 + q ^ 2 / 2 ^ 508)) ≤ q / 2 ^ 122 + q ^ 2 / 2 ^ 198 + 1 / 2 ^ 126 := by
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * 2 ^ 196 / 2 ^ 320 + q ^ 2 / 2 ^ 508 +
      (q * 2 ^ 192 / 2 ^ 320 + q ^ 2 / 2 ^ 508)) =
      q * (2 ^ 196 / 2 ^ 320 + 2 ^ 192 / 2 ^ 320) + q ^ 2 * (2 / 2 ^ 512 + 3 / 2 ^ 508) := by ring
  rw [e]
  have h1 : q * (2 ^ 196 / 2 ^ 320 + 2 ^ 192 / 2 ^ 320) ≤ q / 2 ^ 122 := by
    rw [div_eq_mul_one_div q (2 ^ 122)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 3 / 2 ^ 508) ≤ q ^ 2 / 2 ^ 198 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 198)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  have h3 : (0 : ℚ) ≤ 1 / 2 ^ 126 := by positivity
  linarith

set_option exponentiation.threshold 1024 in
open Classical in
/-- **The deployed prover's reported runs are rare**, given `wiringCheck`. -/
theorem deployedBad_holds (hW : Completeness.wiringCheck = true) : DeployedBad := by
  intro γ pre sel dec N hN hwf
  have hc := deployedGameF_cost pre sel dec N hN hwf
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_recorded_deployedGameF hW pre sel dec)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      PcsUse.FreshBad (fixedBad fixedSet) (LeanPcs.commitQueries p.2) ∨
        PcsUse.RawFreshBad PcsUse.foldBad (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hit_of_ev (hp hm)).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add
      (PcsUse.fresh_le _ hc (fixedBad fixedSet) (b := 2 ^ 196) fun L m _ ↦
        (card_fixedBad_le fixedSet L m).trans (by
          have := card_fixedSet_le
          calc fixedSet.card * 2 ^ 128 ≤ 2 ^ 68 * 2 ^ 128 := Nat.mul_le_mul_right _ this
            _ = 2 ^ 196 := by norm_num))
      (PcsUse.rawFresh_le _ hc PcsUse.foldBad PcsUse.card_foldBad_le)))).trans ?_)
  refine le_of_eq_of_le ?_ ((bad_arith ((N : ℚ) + 2 ^ 33) (by positivity)).trans (le_of_eq ?_))
  · push_cast
    ring
  · unfold gapError Security.Membership.proofCalls
    norm_num

/-- **The deployed prover's step**, given `wiringCheck`. -/
theorem deployedClose_holds (hW : Completeness.wiringCheck = true) : DeployedClose :=
  deployedClose_of (deployedCoupled_of (deployedCoupling_of (proverCoupling_of_unif unifCoupling_holds)))
    (deployedBad_holds hW)

/-- **The first step of membership's zero knowledge**, given `wiringCheck`. -/
theorem realClosePre_holds (hW : Completeness.wiringCheck = true) : RealClosePre :=
  realClosePre_of_bad (deployedBad_holds hW)

end Membership.Zk.Compose

/-- info: 'Membership.Zk.Compose.deployedBad_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.deployedBad_holds

/-- info: 'Membership.Zk.Compose.deployedClose_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.deployedClose_holds

/-- info: 'Membership.Zk.Compose.realClosePre_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.realClosePre_holds

end
