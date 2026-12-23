-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the record of the calls changes no run, and its calls are the program's.
import SE5.Defs
import Soundness5.Game

/-!
# The record is transparent; the calls of the experiment

* **`shadow_transparent`**: run under any implementation of the free spec, the record changes nothing: its output
  and the implementation's state are the program's.
* **`qca_shadow`**: the record makes exactly the program's queries (any weight).
* **`costPi_seProg`**, **`costProg_seProg`**: the adversary and the verifier make at most `Q + k · Csim + QV` calls
  of `π`, `π⁻¹` (`QV = verifierPermCalls5`) and program at most `k · Pmax` edges.
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open scoped ENNReal

set_option autoImplicit false

noncomputable section

theorem shadow_run (q : FSpec.Domain) (s : Sh) :
    (shadow q).run s = (fun u ↦ (u, shUpd s q u)) <$> (liftM (FSpec.query q) : OracleComp FSpec (FSpec.Range q)) :=
  rfl

/-- **The record changes no run**: under any implementation `I` of the free spec, the program's output and `I`'s
state are as without the record. -/
theorem shadow_transparent {σ α : Type} (I : QueryImpl FSpec (StateT σ ProbComp)) (P : OracleComp FSpec α)
    (sh : Sh) (st : σ) :
    (fun z ↦ (z.1.1, z.2)) <$> (simulateQ I ((simulateQ shadow P).run sh)).run st = (simulateQ I P).run st := by
  induction P using OracleComp.inductionOn generalizing sh st with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, shadow_run, bind_map_left, map_bind]
    refine bind_congr fun z ↦ ?_
    exact ih z.1 _ z.2

/-- **The record's queries are the program's.** -/
theorem qca_shadow (w : FSpec.Domain → ℕ) {α : Type} {P : OracleComp FSpec α} {n : ℕ}
    (h : QueryCostAtMost P w n) (sh : Sh) : QueryCostAtMost ((simulateQ shadow P).run sh) w n := by
  induction P using OracleComp.inductionOn generalizing n sh with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact qca_pure _ _ _
  | query_bind q k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, shadow_run, bind_map_left]
    exact (isWeightBound_query w q).bind (fun u ↦ ih u (h.2 u) _) |>.mono (by omega)

/-! ### The calls of the adversary and of the verifier -/

/-- **The flattened adversary's calls**: its own `Q` and `Csim` a request. -/
theorem costPi_seFlat {α : Type} {X : OracleComp SESpec α} {Q k : ℕ} (hQ : QueryCostAtMost X sePiCost Q)
    (hk : QueryCostAtMost X seReqCost k) : QueryCostAtMost (seFlat X) costPiF (Q + k * Csim) := by
  rw [Nat.mul_comm]
  refine isWeightBound_simulateQ seFlatImpl (fun t ↦ sePiCost t + Csim * seReqCost t) costPiF (fun t ↦ ?_)
    (qca_add hQ (qca_scale Csim hk))
  rcases t with q | r
  · rcases q with n | q
    · exact (isWeightBound_query costPiF (.inl (.inl n))).mono (by simp [costPiF, sePiCost])
    · exact (isWeightBound_query costPiF (.inl (.inr q))).mono (by simp [costPiF, sePiCost, seReqCost])
  · simp only [seFlatImpl]
    exact qca_bind_zero (isWeightBound_query costPiF (.inr (.inr ()))) fun _ ↦
      (costPi_simFree r).mono (by simp [sePiCost, seReqCost])

/-- **The flattened adversary's programmed edges**: `Pmax` a request. -/
theorem costProg_seFlat {α : Type} {X : OracleComp SESpec α} {k : ℕ} (hk : QueryCostAtMost X seReqCost k) :
    QueryCostAtMost (seFlat X) costProgF (k * Pmax) := by
  rw [Nat.mul_comm]
  refine isWeightBound_simulateQ seFlatImpl (fun t ↦ Pmax * seReqCost t) costProgF (fun t ↦ ?_)
    (qca_scale Pmax hk)
  rcases t with q | r
  · rcases q with n | q
    · exact (isWeightBound_query costProgF (.inl (.inl n))).mono (by simp [costProgF])
    · exact (isWeightBound_query costProgF (.inl (.inr q))).mono (by simp [costProgF])
  · simp only [seFlatImpl]
    exact qca_bind_zero (isWeightBound_query costProgF (.inr (.inr ()))) fun _ ↦
      (costProg_simFree r).mono (by simp [seReqCost])

theorem kcqp_eq_implR : LeanVM.keccakCallsOverQueryPermutation = V5zCore.PlainZkTable.implR := by
  funext t
  rcases t with x | s <;> rfl

/-- The verifier's calls of `π`. -/
abbrev QV : ℕ := PcsKS5.VH.verifierPermCalls5

/-- **The verifier makes at most `QV` calls of `π`.** -/
theorem queryCost_verifier5 (index : Commitment) (stmt : Statement) (proof : Proof5) :
    QueryCostAtMost (verifier5 queryPermutation index stmt proof) permutationCallCost QV := by
  have e : verifier5 queryPermutation index stmt proof =
      simulateQ V5zCore.PlainZkTable.implR
        (PcsKS5.VH.verifyWithH5 LeanVM.callKeccak256 LeanVM.callKeccakF1600 22 index stmt proof) := by
    rw [PcsKS5.VH.simulateQ_verifyWithH5, ← kcqp_eq_implR, PcsKS.implH_kcqp, PcsKS.implF_kcqp,
      PcsQuotient5.verifier5, PcsKS5.VH.verifyWith5_eqH]
  rw [e]
  exact V5z.StepWT.costR (PcsKS5.VH.cost_verifyWithH5 22 index stmt proof)

/-- A model computation lifted to the free spec makes its calls of `π`, `π⁻¹`. -/
theorem costPi_rpoLift {α : Type} {X : OracleComp RandomPermutationOracles α} {n : ℕ}
    (h : QueryCostAtMost X permutationCallCost n) : QueryCostAtMost (simulateQ rpoLift X) costPiF n := by
  refine isWeightBound_simulateQ rpoLift permutationCallCost costPiF (fun t ↦ ?_) h
  rcases t with m | q
  · exact (isWeightBound_query costPiF (.inl (.inl m))).mono (by simp [costPiF, permutationCallCost])
  · exact (isWeightBound_query costPiF (.inl (.inr q))).mono (by simp [costPiF, permutationCallCost])

/-- A model computation lifted to the free spec programs nothing. -/
theorem costProg_rpoLift {α : Type} (X : OracleComp RandomPermutationOracles α) :
    QueryCostAtMost (simulateQ rpoLift X) costProgF 0 := by
  refine isWeightBound_simulateQ rpoLift (fun _ ↦ 0) costProgF (fun t ↦ ?_) ?_
  · rcases t with m | q
    · exact (isWeightBound_query costProgF (.inl (.inl m))).mono (by simp [costProgF])
    · exact (isWeightBound_query costProgF (.inl (.inr q))).mono (by simp [costProgF])
  · induction X using OracleComp.inductionOn with
    | pure a => exact qca_pure _ _ _
    | query_bind t k ih =>
      rw [isWeightBound_query_bind_iff]
      exact ⟨le_rfl, fun u ↦ ih u⟩

/-- **The adversary and the verifier make at most `Q + k · Csim + QV` calls of `π`, `π⁻¹`.** -/
theorem costPi_seProg (B : SEAdv5) (index : Commitment) {Q k : ℕ} (hQ : QueryCostAtMost (B index) sePiCost Q)
    (hk : QueryCostAtMost (B index) seReqCost k) :
    QueryCostAtMost (seProg B index) costPiF (Q + k * Csim + QV) := by
  unfold seProg
  refine ((qca_shadow costPiF (costPi_seFlat hQ hk) Sh.empty).bind fun r₁ ↦ ?_).mono le_rfl
  refine ((qca_shadow costPiF (costPi_rpoLift (queryCost_verifier5 index r₁.1.1 r₁.1.2)) _).bind
    (b := 0) fun _ ↦ qca_pure _ _ _).mono (by omega)

/-- **The adversary and the verifier program at most `k · Pmax` edges.** -/
theorem costProg_seProg (B : SEAdv5) (index : Commitment) {k : ℕ} (hk : QueryCostAtMost (B index) seReqCost k) :
    QueryCostAtMost (seProg B index) costProgF (k * Pmax) := by
  unfold seProg
  refine ((qca_shadow costProgF (costProg_seFlat hk) Sh.empty).bind (b := 0) fun r₁ ↦ ?_).mono (by omega)
  exact ((qca_shadow costProgF (costProg_rpoLift _) _).bind (b := 0) fun _ ↦ qca_pure _ _ _).mono le_rfl

end

end V5z.SE
