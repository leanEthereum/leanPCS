-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the simulation-extractability experiment's run in the simulator's world is close to its private
-- emulation, by `ZK5End.MultiCouple.close_core` and the flag's budget of `ZK5End.MultiBudget`.
import SE5.Shadow

/-!
# The simulator's world and the emulation

`seProg B index` is a free program (`FSpec`). From the setup's edges `E` (no programmed edge), its run in the
simulator's world (`trueF`, the experiment's) and its private emulation run in the model (`emulF []`, `outE`) are
close (**`ideal_le_emul`**): for every event,

  `Pr_ideal ≤ Pr_emul + Qπ · (k · Pmax · cInv) + (Q + (Csim + Pmax) · k) · β`,

`Qπ = Q + k · Csim + QV` the calls, `k · Pmax` the programmed edges, `β` one simulated proof's flag
(`FlagCall β N`). The flag's budget: the record changes no run (`shadow_transparent`), the verifier programs
nothing (`flag_noProg`), and the flattened adversary's flag is `prFlag_flat_le`'s, here `prFlag_seFlat_le`.
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open PcsQuotient.EndToEnd (CloseF)
open V5zCore.PlainZkTable.Emulate (cInv)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### The flag -/

/-- **A program that programs nothing keeps the flag.** -/
theorem flag_noProg {α : Type} (Y : OracleComp FSpec α) (hY : QueryCostAtMost Y costProgF 0)
    (st : SimState × Ghost) : ∀ z ∈ support ((simulateQ trueG Y).run st), z.2.2.flag = st.2.flag := by
  induction Y using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | query_bind q k ih =>
    rw [isWeightBound_query_bind_iff] at hY
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [ih p.1 ((hY.2 p.1).mono (by omega)) p.2 z hz]
    rcases q with q | (V | u)
    · exact (trueG_size_flag (.inl q) st p hp).2 rfl
    · have hV : V = [] := List.eq_nil_of_length_eq_zero (by simpa [costProgF] using hY.1)
      subst hV
      simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp [badProg]
    · simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hp
      subst hp; rfl

theorem seFlatImpl_inr (r : Statement) : seFlatImpl (Sum.inr r) = markQ >>= fun _ ↦ simFree r := rfl

theorem seRange (r : Statement) : SESpec.Range (Sum.inr r) = Option Proof5 := rfl

/-- **A simulation request's run adds at most `Csim + Pmax` edges**, in the ghost-marking world, at any type that
is the request's answer type (so that the kernel never compares the two forms of that type inside a proof). -/
theorem size_trueG_cast {γ : Type} (hγ : γ = Option Proof5) (r : Statement) (Z : OracleComp FSpec γ)
    (hZ : HEq Z (markQ >>= fun _ ↦ simFree r)) (s : SimState × Ghost) (z : γ × (SimState × Ghost))
    (hz : z ∈ support ((simulateQ trueG Z).run s)) :
    (z.2.1.1 ++ z.2.1.2).length ≤ (s.1.1 ++ s.1.2).length + (Csim + Pmax) := by
  subst hγ
  have hZ' := eq_of_heq hZ
  subst hZ'
  have hcost : QueryCostAtMost (markQ >>= fun _ ↦ simFree r) (fun t ↦ costPiF t + costProgF t)
      (Csim + Pmax) := by
    refine qca_add ?_ ?_
    · exact (isWeightBound_query costPiF _).bind (fun _ ↦ costPi_simFree r) |>.mono (by simp [costPiF])
    · exact (isWeightBound_query costProgF _).bind (fun _ ↦ costProg_simFree r) |>.mono (by simp [costProgF])
  exact size_trueG _ hcost s z hz

/-- The weight of the flag's budget: a call one, a request `Csim + Pmax`. -/
def wSE (t : SESpec.Domain) : ℕ := sePiCost t + (Csim + Pmax) * seReqCost t

/-- **The flattened implementation adds at most its weight in edges** (a lemma of its own, so that the kernel meets
it at a shallow depth). -/
theorem seFlat_size (t : SESpec.Domain) (s : SimState × Ghost) (z : SESpec.Range t × (SimState × Ghost))
    (hz : z ∈ support (((trueG ∘ₛ seFlatImpl) t).run s)) :
    (z.2.1.1 ++ z.2.1.2).length ≤ (s.1.1 ++ s.1.2).length + wSE t := by
  rcases t with q | r
  · have e : (trueG ∘ₛ seFlatImpl) (.inl q) = trueG (.inl q) := by
      simp [QueryImpl.apply_compose, seFlatImpl, rpoLift]
    rw [e] at hz
    have := (trueG_size_flag (.inl q) s z hz).1
    rcases q with n | q <;> simp only [wSE, sePiCost, seReqCost, costPiF, costProgF] at this ⊢ <;> omega
  · rw [QueryImpl.apply_compose] at hz
    have := size_trueG_cast (seRange r) r (seFlatImpl (Sum.inr r)) (heq_of_eq (seFlatImpl_inr r)) s z hz
    have hw : wSE (Sum.inr r) = Csim + Pmax := by simp [wSE, sePiCost, seReqCost]
    rw [hw]; exact this

/-- **The flattened adversary's flag** (`prFlag_flat_le` for simulation requests). -/
theorem prFlag_seFlat_le {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) {α : Type} (X : OracleComp SESpec α) {Q K : ℕ}
    (hQ : QueryCostAtMost X sePiCost Q) (hK : QueryCostAtMost X seReqCost K) (E P : PE)
    (hN : (E ++ P).length + (Q + (Csim + Pmax) * K) ≤ N) :
    prFlag (seFlat X) ((E, P), ⟨E ++ P, [], false⟩) ≤ (Q + (Csim + Pmax) * K : ℕ) * β := by
  unfold prFlag seFlat
  rw [← QueryImpl.simulateQ_compose]
  have hW : 1 ≤ Csim + Pmax := by rw [Csim_eq]; omega
  have h := Common.prEvent_run_bad_le (trueG ∘ₛ seFlatImpl) (fun s ↦ s.2.flag = true) (fun _ ↦ True) wSE
    (fun s ↦ (s.1.1 ++ s.1.2).length) N β (fun _ _ _ _ _ ↦ trivial) ?_ ?_ X (Q + (Csim + Pmax) * K)
    (qca_add hQ (qca_scale (Csim + Pmax) hK)) ((E, P), ⟨E ++ P, [], false⟩) trivial (by simpa using hN)
  · simpa using h
  · intro t s _ z hz
    exact seFlat_size t s z hz
  · intro t s _ hs hsz
    rcases t with q | r
    · have e : (trueG ∘ₛ seFlatImpl) (.inl q) = trueG (.inl q) := by
        simp [QueryImpl.apply_compose, seFlatImpl, rpoLift]
      rw [e]
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_]
      · exact bot_le
      · rw [(trueG_size_flag (.inl q) s z hz).2 rfl]
        exact hs
    · simp only [QueryImpl.apply_compose, seFlatImpl]
      refine (hβ r s.1 s.2 (by simpa using hs)
        (by simp only [wSE, seReqCost, sePiCost, List.length_append] at hsz ⊢; omega)).trans ?_
      simp only [wSE, sePiCost, seReqCost, mul_one, zero_add]
      calc β = 1 * β := (one_mul β).symm
        _ ≤ _ := by gcongr; exact_mod_cast hW

/-- **The experiment's flag**: the adversary's (the record changes nothing; the verifier programs nothing). -/
theorem prFlag_seProg_le {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) (B : SEAdv5) (index : Commitment) {Q K : ℕ}
    (hQ : QueryCostAtMost (B index) sePiCost Q) (hK : QueryCostAtMost (B index) seReqCost K) (E : PE)
    (hN : E.length + (Q + (Csim + Pmax) * K) ≤ N) :
    prFlag (seProg B index) ((E, []), ⟨E ++ [], [], false⟩) ≤ (Q + (Csim + Pmax) * K : ℕ) * β := by
  have h1 := prFlag_seFlat_le hβ (B index) hQ hK E [] (by simpa using hN)
  refine le_trans ?_ h1
  unfold prFlag seProg
  rw [simulateQ_bind, StateT.run_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun p ↦ p.2.2.flag = true) _ fun p hp ↦ ?_).trans ?_
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hfl ↦ hp ?_
    rw [← hfl]
    refine (flag_noProg _ ?_ p.2 z hz).symm
    refine ((qca_shadow costProgF (costProg_rpoLift _) _).bind (b := 0) fun _ ↦ qca_pure _ _ _).mono le_rfl
  · rw [← shadow_transparent trueG (seFlat (B index)) Sh.empty, prEvent_map]

/-! ### The coupling -/

/-- **The ideal run and its emulation**, from the setup's edges `E` (no programmed edge), for every event: the
simulator's world's probability is at most the emulation's plus the coupling's error. -/
theorem ideal_le_emul {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) (B : SEAdv5) (index : Commitment) {Q K : ℕ}
    (hQ : QueryCostAtMost (B index) sePiCost Q) (hK : QueryCostAtMost (B index) seReqCost K) (E : PE)
    {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) (hsz : E.length + (Q + K * Csim + QV) + K * Pmax ≤ Lmax)
    (hN : E.length + (Q + (Csim + Pmax) * K) ≤ N) (P : SEOut → Prop) :
    Pr{let o ← (simulateQ trueF (seProg B index)).run' (E, [])}[P o] ≤
      Pr{let o ← outE [] (seProg B index) (Layer.empty, E)}[P o] +
        (((Q + K * Csim + QV : ℕ) : ℝ≥0∞) * ((K * Pmax : ℕ) * cInv KeccakState Lmax) +
          (Q + (Csim + Pmax) * K : ℕ) * β) := by
  have hT : (simulateQ trueF (seProg B index)).run' (E, []) =
      outT (seProg B index) ((E, Layer.empty.V ++ []), ⟨E ++ [], [], false⟩) := by
    rw [StateT.run'_eq, ← proj_trueG (seProg B index) (E, []) ⟨E ++ [], [], false⟩, Functor.map_map]
    rfl
  have hc := (close_core [] hL (K * Pmax) (seProg B index) (Q + K * Csim + QV) (K * Pmax) E
    ⟨E ++ [], [], false⟩ Layer.empty (costPi_seProg B index hQ hK) (costProg_seProg B index hK) (inv_init [] E) rfl
    (by simp [Layer.empty]; omega) (by simp [Layer.empty])).1
  rw [hT]
  refine (hc.prEvent_le P).trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  exact prFlag_seProg_le hβ B index hQ hK E hN

end

end V5z.SE
