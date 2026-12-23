-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the private emulation of the experiment is a knowledge-soundness adversary; where the experiment's
-- adversary wins, it breaks knowledge soundness.
import SE5.Emul

/-!
# The reduction to knowledge soundness

**`advKS B`**: the private emulation of `seProg B` (`layerF`: the programmed edges kept privately, every other call
passed to `π`), its statement and proof: a computation of the model, a knowledge-soundness adversary of at most
`Q + k · Csim + QV` calls (`cost_advKS`).

* **`outE_eq`**: the emulation's output (`outE`, `ZK5End.MultiCouple`) is the first part of `C2`'s;
* **`ks_rest_eq`**: knowledge soundness's experiment after the setup, its log read through its permutation calls,
  is `C2` then the verifier on the edges `C2` leaves;
* **`support_C2`**: on `C2`'s support the record is the logged calls, and if no call of the verifier was answered
  by a programmed edge, the verifier's verdict is its evaluation on the final edges (`fz_runInv`, `fz_verifier`);
* **`emul_le_ks`**: so, by the replay (`rerun`), where the emulated adversary wins, knowledge soundness is broken,
  with the same extractor input (`extractor5` reads a log through its permutation calls).
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open V5zCore.PlainZkTable (implR)
open scoped ENNReal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

noncomputable section

/-! ### The verifier calls `π` only -/

theorem fwdOnly_absorbWith (n : ℕ) : ∀ (s : KeccakState) (d : List UInt8),
    QueryCostAtMost (absorbWith queryPermutation n s d) notFwd 0 := by
  induction n with
  | zero =>
    intro s d
    simp only [absorbWith]
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query notFwd _
  | succ n ih =>
    intro s d
    simp only [absorbWith]
    refine (QueryCostAtMost.bind (b := 0)
      (?_ : QueryCostAtMost (absorbBlockWith queryPermutation s (List.take rate d)) notFwd 0)
      fun s' ↦ ih s' (List.drop rate d)).mono (by omega)
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query notFwd _

theorem fwdOnly_implR (t : LeanVM.KeccakCalls.Domain) : QueryCostAtMost (implR t) notFwd 0 := by
  rcases t with x | s
  · simp only [implR, KeccakHash.keccak256With]
    exact ((fwdOnly_absorbWith _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono (by omega)
  · exact isWeightBound_query notFwd _

theorem qca_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (Y : OracleComp spec α) :
    QueryCostAtMost Y (fun _ ↦ 0) 0 := by
  induction Y using OracleComp.inductionOn with
  | pure a => exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff]
    exact ⟨le_rfl, fun u ↦ ih u⟩

/-- **The verifier calls `π` only.** -/
theorem fwdOnly_verifier5 (index : Commitment) (stmt : Statement) (proof : Proof5) :
    FwdOnly (verifier5 queryPermutation index stmt proof) := by
  have e : verifier5 queryPermutation index stmt proof =
      simulateQ implR (PcsKS5.VH.verifyWithH5 LeanVM.callKeccak256 LeanVM.callKeccakF1600 22 index stmt proof) := by
    rw [PcsKS5.VH.simulateQ_verifyWithH5, ← kcqp_eq_implR, PcsKS.implH_kcqp, PcsKS.implF_kcqp,
      PcsQuotient5.verifier5, PcsKS5.VH.verifyWith5_eqH]
  unfold FwdOnly
  rw [e]
  exact isWeightBound_simulateQ implR (fun _ ↦ 0) notFwd fwdOnly_implR (qca_zero _)

/-! ### The knowledge-soundness adversary -/

/-- **The emulated experiment**: `seProg` with the programming kept privately, a computation of the model. -/
def emulZ (B : SEAdv5) (index : Commitment) : OracleComp RandomPermutationOracles SEOut :=
  (simulateQ layerF (seProg B index)).run' Layer.empty

/-- **The knowledge-soundness adversary**: the emulated experiment's statement and proof. -/
def advKS (B : SEAdv5) : Adversary5 := fun index ↦ (fun o ↦ (o.stmt, o.proof)) <$> emulZ B index

/-- **Its calls**: at most `Q + k · Csim + QV`. -/
theorem cost_advKS (B : SEAdv5) (index : Commitment) {Q K : ℕ} (hQ : QueryCostAtMost (B index) sePiCost Q)
    (hK : QueryCostAtMost (B index) seReqCost K) :
    QueryCostAtMost (advKS B index) permutationCallCost (Q + K * Csim + QV) := by
  unfold advKS emulZ
  rw [StateT.run'_eq]
  exact qca_map _ (qca_map _ (queryCost_layerF _ (costPi_seProg B index hQ hK) _))

/-! ### The emulation's output, and knowledge soundness's experiment, through `C2` -/

theorem logged_lazy {α : Type} (X : OracleComp RandomPermutationOracles α) :
    ∀ (E : PE) (PT : LeanVM.PermutationTranscript),
      (fun p ↦ (p.1, p.2.1)) <$> (simulateQ LeanVM.loggedRandomPermutationOracles X).run (E, PT) =
        (simulateQ lazyRandomPermutationOracles X).run E := by
  induction X using OracleComp.inductionOn with
  | pure a => intro E PT; simp
  | query_bind t k ih =>
    intro E PT
    rcases t with n | q
    · simp [LeanVM.loggedRandomPermutationOracles, lazyRandomPermutationOracles, ih]
    · simp [LeanVM.loggedRandomPermutationOracles, lazyRandomPermutationOracles, ih]

/-- **The emulation's output is `C2`'s.** -/
theorem outE_eq {α : Type} (Z : OracleComp FSpec α) (l : Layer) (E : PE) :
    outE [] Z (l, E) = (fun w ↦ w.1.1) <$> C2 Z l (E, []) := by
  have h1 := run_layerF [] Z l E
  have h2 := V5z.StepWT.run_simulateQ_progOracle ((simulateQ layerF Z).run l) E
  rw [h1] at h2
  have h3 := logged_lazy ((simulateQ layerF Z).run l) E []
  unfold outE C2
  have : Prod.fst <$> (simulateQ (emulF []) Z).run (l, E) =
      (fun w ↦ w.1.1) <$> ((fun z ↦ ((z.1, z.2.1), (z.2.2, ([] : PE)))) <$> (simulateQ (emulF []) Z).run (l, E)) := by
    rw [Functor.map_map]
  rw [this, h2, ← h3, Functor.map_map, Functor.map_map]

/-- **`extractor5` reads a log through its calls of `π`, `π⁻¹`.** -/
theorem extractor5_toLog (stmt : Statement) (ev : List (List UInt8 × Digest)) (T : OracleQueryLog)
    (proof : Proof5) :
    extractor5 stmt ev T proof = extractor5 stmt ev (toLog (LeanVM.permutationQueries T)) proof := by
  have : LeanVM.permutationQueries (toLog (LeanVM.permutationQueries T)) = LeanVM.permutationQueries T := by
    simp [toLog, LeanVM.permutationQueries, List.filterMap_map]
  simp only [extractor5, this]

/-- Knowledge soundness's event, on the statement, the proof, the verdict, the setup's evaluations and the log's
calls of `π`, `π⁻¹`. -/
def KSEv (z : (Statement × Proof5) × Bool × List (List UInt8 × Digest) × List PCall) : Prop :=
  z.2.1 = true ∧ ¬ ∃ w, extractor5 z.1.1 z.2.2.1 (toLog z.2.2.2) z.1.2 = some w ∧ Relation z.1.1 w

/-- Knowledge soundness's experiment after the setup (the setup's edges `E`, its evaluations `ev`). -/
def ksRest (A : Adversary5) (index : Commitment) (ev : List (List UInt8 × Digest)) (E : PE) : ProbComp Outcome5 :=
  (simulateQ lazyRandomPermutationOracles ((simulateQ loggedOracles (A index)).run [] >>= fun p ↦
    (fun accepted ↦ ((p.1, accepted), ev, p.2)) <$> verifier5 queryPermutation index p.1.1 p.1.2)).run' E

/-- **Knowledge soundness's experiment after the setup, through `C2`.** -/
theorem ks_rest_eq (B : SEAdv5) (index : Commitment) (ev : List (List UInt8 × Digest)) (E : PE) :
    Pr{let z ← ksRest (advKS B) index ev E}[BreaksKnowledgeSoundness5 z] =
      Pr{let z ← C2 (seProg B index) Layer.empty (E, []) >>= fun w ↦
          (fun acc ↦ ((w.1.1.stmt, w.1.1.proof), acc, ev, w.2.2)) <$>
            (simulateQ lazyRandomPermutationOracles
              (verifier5 queryPermutation index w.1.1.stmt w.1.1.proof)).run' w.2.1}[KSEv z] := by
  have hev : ∀ z : Outcome5, BreaksKnowledgeSoundness5 z ↔
      KSEv ((z.1.1.1, z.1.1.2), z.1.2, z.2.1, LeanVM.permutationQueries z.2.2) := by
    intro z
    simp only [BreaksKnowledgeSoundness5, KSEv, Outcome5.accepted, Outcome5.statement, Outcome5.proof,
      Outcome5.setupEvaluations, Outcome5.transcript]
    rw [extractor5_toLog]
  have hA : (simulateQ LeanVM.loggedRandomPermutationOracles (advKS B index)).run (E, LeanVM.permutationQueries []) =
      (fun w ↦ ((w.1.1.stmt, w.1.1.proof), w.2)) <$> C2 (seProg B index) Layer.empty (E, []) := by
    simp only [advKS, emulZ, StateT.run'_eq, Functor.map_map, C2, simulateQ_map, StateT.run_map]
    rfl
  have hL := LeanVM.logged_run (advKS B index) [] E
  rw [hA] at hL
  have hdist : (fun z : Outcome5 ↦ ((z.1.1.1, z.1.1.2), z.1.2, z.2.1, LeanVM.permutationQueries z.2.2)) <$>
      ksRest (advKS B) index ev E =
      C2 (seProg B index) Layer.empty (E, []) >>= fun w ↦
          (fun acc ↦ ((w.1.1.stmt, w.1.1.proof), acc, ev, w.2.2)) <$>
            (simulateQ lazyRandomPermutationOracles
              (verifier5 queryPermutation index w.1.1.stmt w.1.1.proof)).run' w.2.1 := by
    have e1 : (fun z : Outcome5 ↦ ((z.1.1.1, z.1.1.2), z.1.2, z.2.1, LeanVM.permutationQueries z.2.2)) <$>
        ksRest (advKS B) index ev E =
        ((fun p ↦ (p.1.1, p.2, LeanVM.permutationQueries p.1.2)) <$>
          (simulateQ lazyRandomPermutationOracles ((simulateQ loggedOracles (advKS B index)).run [])).run E) >>=
            fun q ↦ (fun a ↦ (q.1, a.1, ev, q.2.2)) <$>
              (simulateQ lazyRandomPermutationOracles (verifier5 queryPermutation index q.1.1 q.1.2)).run q.2.1 := by
      unfold ksRest
      simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map, map_bind,
        Functor.map_map, bind_map_left]
    rw [e1, hL]
    simp only [StateT.run'_eq, Functor.map_map, bind_map_left]
  rw [prEvent_congr_of_support _ _ _ fun z _ ↦ hev z,
    ← prEvent_map (f := fun z : Outcome5 ↦ ((z.1.1.1, z.1.1.2), z.1.2, z.2.1, LeanVM.permutationQueries z.2.2)),
    hdist]

/-! ### Where the emulated adversary wins, knowledge soundness is broken -/

/-- **On `C2`'s support**: the record is the logged calls; if no call of the verifier was answered by a programmed
edge, its verdict is its evaluation on the final edges. -/
theorem support_C2 (B : SEAdv5) (index : Commitment) (E : PE) {n₁ : ℕ}
    (h₁ : QueryCostAtMost (seFlat (B index)) costPiF n₁) (hE : E.length + n₁ < Fintype.card KeccakState) :
    ∀ w ∈ support (C2 (seProg B index) Layer.empty (E, [])), w.1.1.log = w.2.2 ∧
      (w.1.1.touched = false →
        evalOpt w.2.1 (verifier5 queryPermutation index w.1.1.stmt w.1.1.proof) = some w.1.1.accepted) := by
  intro w hw
  unfold seProg at hw
  rw [C2_bind, mem_support_bind_iff] at hw
  obtain ⟨w₁, hw₁, hw⟩ := hw
  rw [C2_bind, mem_support_bind_iff] at hw
  obtain ⟨w₂, hw₂, hw⟩ := hw
  rw [C2_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  have f1 := fuse (seFlat (B index)) (Sh.empty, Layer.empty, (E, []))
  simp only at f1
  rw [f1, support_map, Set.mem_image] at hw₁
  obtain ⟨z₁, hz₁, rfl⟩ := hw₁
  obtain ⟨hI₁, -, -, -⟩ := fz_runInv _ n₁ _ h₁ (fInv_init E) hE z₁ hz₁
  have f2 := fuse (simulateQ rpoLift (verifier5 queryPermutation index z₁.1.1 z₁.1.2))
    ({ z₁.2.1 with hit := false }, z₁.2.2.1, z₁.2.2.2)
  simp only at f2 hw₂
  rw [f2, support_map, Set.mem_image] at hw₂
  obtain ⟨z₂, hz₂, rfl⟩ := hw₂
  have hI₂ : FInv ({ z₁.2.1 with hit := false }, z₁.2.2.1, z₁.2.2.2) := ⟨hI₁.lay, hI₁.log, hI₁.lf⟩
  obtain ⟨hI, -, hh⟩ := fz_verifier _ (fwdOnly_verifier5 _ _ _) _ hI₂ z₂ hz₂
  exact ⟨hI.log, fun h0 ↦ (hh h0).2⟩

open Classical in
/-- **Where the emulated adversary wins, knowledge soundness is broken**: after the setup (its edges `E`, its
evaluations `ev`), the emulation's winning probability is at most knowledge soundness's breaking probability of
`advKS B`. -/
theorem emul_le_ks (B : SEAdv5) (index : Commitment) (ev : List (List UInt8 × Digest)) (E : PE) {n₁ : ℕ}
    (h₁ : QueryCostAtMost (seFlat (B index)) costPiF n₁) (hE : E.length + n₁ < Fintype.card KeccakState) :
    Pr{let o ← outE [] (seProg B index) (Layer.empty, E)}[BreaksSE5 (o, ev)] ≤
      Pr{let z ← ksRest (advKS B) index ev E}[BreaksKnowledgeSoundness5 z] := by
  rw [ks_rest_eq, outE_eq, prEvent_map]
  conv_lhs => rw [← bind_pure (C2 (seProg B index) Layer.empty (E, []))]
  refine prEvent_bind_mono_of_forall_le_of_support (C2 (seProg B index) Layer.empty (E, [])) pure _ _ _
    fun w hw ↦ ?_
  by_cases hb : BreaksSE5 (w.1.1, ev)
  · obtain ⟨hacc, htouch, hext⟩ := hb
    obtain ⟨hlog, hev⟩ := support_C2 B index E h₁ hE w hw
    have hK : KSEv ((w.1.1.stmt, w.1.1.proof), w.1.1.accepted, ev, w.2.2) :=
      ⟨hacc, by rw [← hlog]; exact hext⟩
    rw [StateT.run'_eq, rerun _ _ _ (hev htouch)]
    simp only [map_pure, hK]
    rw [prEvent_pure_prop, prEvent_pure_prop]
    split_ifs <;> simp
  · simp only [prEvent_pure, hb, ite_false]
    exact bot_le

end

end V5z.SE
