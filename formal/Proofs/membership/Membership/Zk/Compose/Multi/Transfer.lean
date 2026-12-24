-- New here: the transfer for several proofs, from the deployed prover's hybrid and leanPCS's hash transfer.
module

public import Membership.Zk.Compose.Multi.ChainR
public import Membership.Zk.Compose.Multi.Step

/-!
# Several proofs: the transfer

`MultiTransfer maskedE` (`Chain.lean`): the real world of several proofs against `D` with every request answered by
`hybW1`'s prover in the two-oracle random-oracle model.

* `chainR` (`ChainR.lean`): in the random-permutation model, every deployed proof to `hybW1`'s prover's
  (`maskedAnswer`), within `k · gapError` and the refusals' probabilities at the cuts (`AbortBound`);
* `toOracleComp_maskedInterp`: that game is the transfer's game `D.interp maskedAnswerZ` (SHAKE256-320 a call of
  `H`) with SHAKE256-320 the sponge; `transferZ` (`Real/Transfer.lean`) moves it to the random-oracle model, where it
  is `D` with every request answered by `maskedE` (`embedZ_maskedInterp`).
* **`multiTransfer_of`**: `MultiTransfer maskedE` from `DeployedClose`, the provers' calls and `AbortBound`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs.Zk.Masked Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)
open Membership.Zk.W (wZkLayout)
open scoped ENNReal

attribute [local instance] wZkLayout

open Classical in
/-- `hybW1`'s prover's answers in the transfer's oracles. -/
noncomputable def maskedAnswerZ : (q : MultiQuery) → OracleComp ZSpec q.Answer
  | .model q => askZ q
  | .prove statement witness =>
    if InScope statement witness then (fun o ↦ o.getD none) <$> maskedZ statement witness else pure none

/-- **The model's game is the transfer's**, SHAKE256-320 the sponge over `π`. -/
theorem toOracleComp_maskedInterp (D : MultiDistinguisher) :
    Rpm.toOracleComp (D.interp maskedAnswer) = simulateQ toModel (D.interp maskedAnswerZ) := by
  classical
  rw [Rpm.Free.map_interp maskedAnswer (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    Rpm.Free.map_interp (m := OracleComp ZSpec) maskedAnswerZ (fun x ↦ simulateQ toModel x)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _)]
  congr 1
  funext q
  rcases q with q | ⟨st, w⟩
  · have h := toModel_liftZ (Rpm.Free.ask q)
    simp only [liftZ, Rpm.Free.ask, Rpm.Free.interp_query, Rpm.Free.interp_pure, bind_pure] at h
    exact h.symm
  · by_cases h : InScope st w
    · simp only [maskedAnswer, maskedAnswerZ, h, ↓reduceIte, maskedNone, map_eq_bind_pure_comp,
        Rpm.toOracleComp_bind, simulateQ_bind, toOracleComp_maskedRpm, Function.comp_def, simulateQ_pure]
      rfl
    · simp only [maskedAnswer, maskedAnswerZ, h, ↓reduceIte, simulateQ_pure]
      rfl

/-- `embedZ` of the transfer's query is the game's query. -/
theorem embedZ_askZ (q : Rpm.Query) : embedZ (askZ q) = askL q := by
  rcases q with n | x | y <;> simp [embedZ, askZ, askL]

/-- **The transfer's game in the random-oracle model is `D` with every request answered by `maskedE`.** -/
theorem embedZ_maskedInterp (D : MultiDistinguisher) :
    embedZ (D.interp maskedAnswerZ) = embedE (restE maskedE D) := by
  classical
  rw [restE, Rpm.Free.map_interp (m := OracleComp ZSpec) maskedAnswerZ (fun x ↦ embedZ x) embedZ_pure embedZ_bind,
    Rpm.Free.map_interp (m := OracleComp ESpec) (answerE maskedE) (fun x ↦ embedE x) embedE_pure embedE_bind]
  congr 1
  funext q
  rcases q with q | ⟨st, w⟩
  · simp only [maskedAnswerZ, answerE, embedZ_askZ, embedE_askEnv]
  · by_cases h : InScope st w
    · simp only [maskedAnswerZ, answerE, h, ↓reduceIte, maskedE, maskedA, embedE_map, embedE_maskedProverWith]
      rw [map_eq_bind_pure_comp, embedZ_bind, embedZ_maskedZ, map_eq_bind_pure_comp]
      simp only [Function.comp_apply, embedZ_pure]
      rfl
    · simp only [maskedAnswerZ, answerE, h, ↓reduceIte, embedZ_pure, embedE_pure]

/-- The transfer's game makes the distinguisher's calls and `Cz` a request (a call of SHAKE256-320 by its blocks). -/
theorem maskedInterpZ_cost {Cz : Nat}
    (hz : ∀ st w, InScope st w → Common.QueryCostAtMost (maskedZ st w) zCost Cz) :
    ∀ (D : MultiDistinguisher) (Q r : Nat), D.QueryCostAtMost MultiQuery.callCost Q →
      D.QueryCostAtMost MultiQuery.proofCost r →
      Common.QueryCostAtMost (D.interp maskedAnswerZ) zCost (Q + r * Cz)
  | .pure _, _, _, _, _ => trivial
  | .query (.model q) k, Q, r, hc, hp => by
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    rw [Rpm.Free.interp_query]
    have hk := fun u ↦ maskedInterpZ_cost hz (k u) _ _ (hc.2 u) (hp.2 u)
    rcases q with n | x | y <;>
    · simp only [maskedAnswerZ, askZ]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨by simp only [zCost, Rpm.permutationCallCost] at hq ⊢; omega, fun u ↦ (hk u).mono ?_⟩
      simp only [zCost, Rpm.permutationCallCost, MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero] at hq ⊢
      omega
  | .query (.prove st w) k, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    rw [Rpm.Free.interp_query]
    have hk : ∀ p, Common.QueryCostAtMost ((k p).interp maskedAnswerZ) zCost (Q + (r - 1) * Cz) := fun p ↦ by
      simpa [MultiQuery.callCost, MultiQuery.proofCost] using maskedInterpZ_cost hz (k p) _ _ (hc.2 p) (hp.2 p)
    by_cases h : InScope st w
    · simp only [maskedAnswerZ, h, ↓reduceIte]
      exact ((Common.isWeightBound_map _ (hz st w h)).bind hk).mono (le_of_eq (by rw [← split_mul h1]; omega))
    · simp only [maskedAnswerZ, h, ↓reduceIte, pure_bind]
      exact (hk none).mono (by have := Nat.mul_le_mul_right Cz (Nat.sub_le r 1); omega)

/-- **The refusals are rare at every cut**: `hybW1`'s prover refuses at the request a cut stops at with probability
at most `eA k Q`, for `D` of `Q` calls and `k` requests. -/
def AbortBound (eA : Nat → Nat → Rat) : Prop :=
  ∀ (D : MultiDistinguisher) (k Q j : Nat), D.QueryCostAtMost MultiQuery.callCost Q →
    D.QueryCostAtMost MultiQuery.proofCost k → j < k → abortR (cutR j D 0) ≤ eA k Q

set_option exponentiation.threshold 1100 in
/-- **The transfer for several proofs with `hybW1`'s prover**, from the deployed prover's step, the provers' calls
and the refusals' bound: within `k · (gapError (Q + k · C) + eA k Q) + (Q + k · Cz)² / 2^508`. -/
theorem multiTransfer_of {C Cz : Nat} {eA : Nat → Nat → Rat} (hd : DeployedClose) (hC : ProofCostR C)
    (hz : ∀ st w, InScope st w → Common.QueryCostAtMost (maskedZ st w) zCost Cz) (hA : AbortBound eA) :
    MultiTransfer maskedE fun k Q ↦
      k * (gapError (Q + k * C) + eA k Q) + ((Q + k * Cz : Nat) : Rat) ^ 2 / 2 ^ 508 := by
  intro D k Q hc hp
  obtain ⟨c1, c2⟩ := chainR hd hC D k Q hc hp
  have hsum : ∑ j ∈ Finset.range k, (gapError (Q + k * C) + abortR (cutR j D 0)) ≤
      k * (gapError (Q + k * C) + eA k Q) := by
    calc _ ≤ ∑ _j ∈ Finset.range k, (gapError (Q + k * C) + eA k Q) :=
          Finset.sum_le_sum fun j hj ↦ by
            have := hA D k Q j hc hp (Finset.mem_range.mp hj)
            linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨t1, t2⟩ := transferZ (D.interp maskedAnswerZ) (maskedInterpZ_cost hz D Q k hc hp)
  rw [embedZ_maskedInterp] at t1 t2
  have hm : ENNReal.ofReal (Rpm.Pr (Rpm.run (D.interp maskedAnswer)) (· = true) : ℝ) =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (D.interp maskedAnswerZ))}[b = true] := by
    rw [Rpm.Pr_run, toOracleComp_maskedInterp]
  rw [← hm] at t1 t2
  have hT : ((Q + k * Cz : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 =
      ENNReal.ofReal (((((Q + k * Cz : Nat) : Rat) ^ 2 / 2 ^ 508 : Rat)) : ℝ) := by
    rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity), Rpm.ofReal_ratCast_natCast,
      div_eq_mul_inv, ENNReal.inv_pow]
  rw [hT] at t1 t2
  have hS : 0 ≤ ∑ j ∈ Finset.range k, (gapError (Q + k * C) + abortR (cutR j D 0)) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (gapError_nonneg _) (Rpm.Pr_nonneg _ _)
  exact step_bounds (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _) (by positivity) hS
    ⟨by linarith, by linarith⟩ t1 t2 (by linarith)

/-- info: 'Membership.Zk.Compose.Multi.multiTransfer_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms multiTransfer_of

end Membership.Zk.Compose.Multi

end
