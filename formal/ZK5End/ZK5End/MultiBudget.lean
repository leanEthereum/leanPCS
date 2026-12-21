-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the states' sizes along the runs, the emulation's closeness for a distinguisher of
-- several proofs (`close_emulate`), and the flag's budget over its requests (`prFlag_flat_le`).
import ZK5End.MultiCouple
import ZK5End.MultiHyb
import ZK5End.MultiCost

/-!
# Sizes, the emulation's closeness, the flag's budget

* **Sizes**: a model computation of `n` calls run in the simulator's model adds at most `n` own edges and no
  programmed one (`size_liftSim`); `simulator5` adds at most `Csim` own edges and `Pmax` programmed ones
  (`size_simulator5`).
* **`close_emulate`**: for a distinguisher of several proofs `X` (at most `Q` calls, `K` requests), its continuation
  in the ideal world (`trueMulti`) from `(E, P₀)` and its emulation (`emulRun X`, a computation of the model) run in
  the simulator's model from `(E, P₀)` are within `(Q + K Csim) (K Pmax cInv) + Pr[flag]`, both ways.
* **`prFlag_flat_le`**: if one simulated proof sets the flag with probability at most `β` from any state of at most
  `N` edges (`FlagCall β N`), the flag of `X`'s run is set with probability at most `(Q + K (Csim + Pmax)) β`
  (`Common.prEvent_run_bad_le`, the bad-event budget).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (CloseF)
open V5zCore.PlainZkTable.Emulate (cInv)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### Sizes -/

theorem permWith_size (P : PE) (q : PermutationQuery KeccakState) (E : PE) :
    ∀ z ∈ support ((MerkleHide.permWith P q).run E), z.2.length ≤ E.length + 1 :=
  V5z.StepWT.GlueW.permWith_len P E q

/-- **A model computation in the simulator's model**: at most `n` new own edges, the programmed ones kept. -/
theorem size_liftSim {α : Type} (X : OracleComp RandomPermutationOracles α) {n : ℕ}
    (hX : QueryCostAtMost X permutationCallCost n) (E P : PE) :
    ∀ z ∈ support ((liftSim X).run (E, P)), z.2.2 = P ∧ z.2.1.length ≤ E.length + n := fun z hz ↦
  ⟨(V5z.StepWT.GlueW.liftSim_len X n hX (E, P) z hz).2, (V5z.StepWT.GlueW.liftSim_len X n hX (E, P) z hz).1⟩

theorem trueF_size (q : FSpec.Domain) (s : SimState) :
    ∀ z ∈ support ((trueF q).run s),
      z.2.1.length + z.2.2.length ≤ s.1.length + s.2.length + (costPiF q + costProgF q) := by
  intro z hz
  rcases q with (n | q) | (V | u)
  · have h := V5z.StepWT.GlueW.progOracle_len (Sum.inl n) s z (by simpa [trueF] using hz)
    have hc : permutationCallCost (Sum.inl n) = 0 := rfl
    rw [hc] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : costPiF (Sum.inl (Sum.inl n)) = 0 := rfl
    have e2 : costProgF (Sum.inl (Sum.inl n)) = 0 := rfl
    rw [e1, e2, h2]; omega
  · have h := V5z.StepWT.GlueW.progOracle_len (Sum.inr q) s z (by simpa [trueF] using hz)
    have hc : permutationCallCost (Sum.inr q) = 1 := by rcases q with x | y <;> rfl
    rw [hc] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : costPiF (Sum.inl (Sum.inr q)) = 1 := rfl
    have e2 : costProgF (Sum.inl (Sum.inr q)) = 0 := rfl
    rw [e1, e2, h2]; omega
  · simp only [trueF, StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [costPiF, costProgF]; omega
  · simp only [trueF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [costPiF, costProgF]

/-- **A run in the free spec** adds at most its cost, at any computation (so that the kernel never meets `simFree`). -/
theorem size_trueF_run {α : Type} (X : OracleComp FSpec α) {n : ℕ}
    (hX : QueryCostAtMost X (fun t ↦ costPiF t + costProgF t) n) (s : SimState) :
    ∀ z ∈ support ((simulateQ trueF X).run s),
      z.2.1.length + z.2.2.length ≤ s.1.length + s.2.length + n :=
  fun z hz ↦ Common.size_le_of_mem_support_run trueF (fun _ ↦ True) (fun t ↦ costPiF t + costProgF t)
    (fun s ↦ s.1.length + s.2.length) (fun _ _ _ _ _ ↦ trivial) (fun t s _ z hz ↦ trueF_size t s z hz)
    X n hX trivial z hz

/-- **A simulated proof**: at most `Csim + Pmax` new edges (own and programmed). -/
theorem size_simulator5 (stmt : Statement) (s : SimState) :
    ∀ z ∈ support ((simulator5 stmt).run s),
      z.2.1.length + z.2.2.length ≤ s.1.length + s.2.length + (Csim + Pmax) := by
  rw [← simulateQ_trueF_simFree]
  exact size_trueF_run (simFree stmt) (qca_add (costPi_simFree stmt) (costProg_simFree stmt)) s

/-! ### The emulation's closeness -/

/-- **The ideal world's continuation and its emulation are close.** -/
theorem close_emulate (X : OracleComp MultiSpec Bool) {Q K : ℕ} (hQ : QueryCostAtMost X piCost Q)
    (hK : QueryCostAtMost X reqCost K) (E P₀ : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hsz : E.length + P₀.length + (Q + K * Csim) + K * Pmax ≤ Lmax) :
    CloseF ((simulateQ trueMulti X).run' (E, P₀)) ((liftSim (emulRun X)).run' (E, P₀))
        ((Q + K * Csim : ℕ) * ((K * Pmax : ℕ) * cInv KeccakState Lmax) +
          prFlag (flat X) ((E, P₀), ⟨E ++ P₀, [], false⟩)) ∧
      CloseF ((liftSim (emulRun X)).run' (E, P₀)) ((simulateQ trueMulti X).run' (E, P₀))
        ((Q + K * Csim : ℕ) * ((K * Pmax : ℕ) * cInv KeccakState Lmax) +
          prFlag (flat X) ((E, P₀), ⟨E ++ P₀, [], false⟩)) := by
  have eT : (simulateQ trueMulti X).run' (E, P₀) = outT (flat X) ((E, Layer.empty.V ++ P₀), ⟨E ++ P₀, [], false⟩) := by
    rw [trueMulti_eq, StateT.run'_eq, ← proj_trueG (flat X) (E, P₀) ⟨E ++ P₀, [], false⟩, Functor.map_map]
    rfl
  have eE : (liftSim (emulRun X)).run' (E, P₀) = outE P₀ (flat X) (Layer.empty, E) := run'_emulRun X E P₀
  rw [eT, eE]
  exact close_core P₀ hL (K * Pmax) (flat X) (Q + K * Csim) (K * Pmax) E ⟨E ++ P₀, [], false⟩ Layer.empty
    (costPi_flat hQ hK) (costProg_flat hK) (inv_init P₀ E) rfl (by simp [Layer.empty]; omega)
    (by simp [Layer.empty])

/-! ### The flag's budget -/

/-- **One simulated proof sets the flag with probability at most `β`**, from any state of at most `N` edges with
the flag down. -/
def FlagCall (β : ℝ≥0∞) (N : ℕ) : Prop :=
  ∀ (stmt : Statement) (s : SimState) (g : Ghost), g.flag = false → (s.1 ++ s.2).length ≤ N →
    Pr{let z ← (simulateQ trueG (markQ >>= fun _ ↦ simFree stmt)).run (s, g)}[z.2.2.flag = true] ≤ β

theorem trueG_size_flag (q : FSpec.Domain) (st : SimState × Ghost) :
    ∀ z ∈ support ((trueG q).run st),
      (z.2.1.1 ++ z.2.1.2).length ≤ (st.1.1 ++ st.1.2).length + (costPiF q + costProgF q) ∧
      (q.isLeft → z.2.2.flag = st.2.flag) := by
  intro z hz
  rcases q with (n | (x | y)) | (V | u)
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz; simp
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have := permWith_size st.1.2 _ st.1.1 p hp
    simp only [List.length_append, costPiF, costProgF]; constructor
    · omega
    · intro; trivial
  · simp only [trueG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have := permWith_size st.1.2 _ st.1.1 p hp
    simp only [List.length_append, costPiF, costProgF]; constructor
    · omega
    · intro; trivial
  · simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [costPiF, costProgF]; omega
  · simp only [trueG, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [costPiF, costProgF]

theorem size_trueG {α : Type} (Z : OracleComp FSpec α) {n : ℕ}
    (hZ : QueryCostAtMost Z (fun t ↦ costPiF t + costProgF t) n) (st : SimState × Ghost) :
    ∀ z ∈ support ((simulateQ trueG Z).run st), (z.2.1.1 ++ z.2.1.2).length ≤ (st.1.1 ++ st.1.2).length + n :=
  Common.size_le_of_mem_support_run trueG (fun _ ↦ True) (fun t ↦ costPiF t + costProgF t)
    (fun s ↦ (s.1.1 ++ s.1.2).length) (fun _ _ _ _ _ ↦ trivial) (fun t s _ z hz ↦ (trueG_size_flag t s z hz).1)
    Z n hZ trivial

/-- **A request's run adds at most `Csim + Pmax` edges**, in the ghost-marking world. -/
theorem size_trueG_flat {r : Statement × Secret} (hrel : Relation r.1 r.2) (s : SimState × Ghost)
    (z : (Option Proof5) × (SimState × Ghost))
    (hz : z ∈ support ((simulateQ trueG (flatImpl (Sum.inr r))).run s)) :
    (z.2.1.1 ++ z.2.1.2).length ≤ (s.1.1 ++ s.1.2).length + (Csim + Pmax) := by
  have e : flatImpl (Sum.inr r) = markQ >>= fun _ ↦ simFree r.1 := if_pos hrel
  have hz2 : z ∈ support ((simulateQ trueG (markQ >>= fun _ ↦ simFree r.1)).run s) := by
    rw [← e]; exact hz
  have hcost : QueryCostAtMost (markQ >>= fun _ ↦ simFree r.1) (fun t ↦ costPiF t + costProgF t)
      (Csim + Pmax) := by
    refine qca_add ?_ ?_
    · exact (isWeightBound_query costPiF _).bind (fun _ ↦ costPi_simFree r.1) |>.mono (by simp [costPiF])
    · exact (isWeightBound_query costProgF _).bind (fun _ ↦ costProg_simFree r.1) |>.mono (by simp [costProgF])
  exact size_trueG _ hcost s z hz2

/-- The weight of the flag's budget: a call one, a request `Csim + Pmax`. -/
def wB (t : MultiSpec.Domain) : ℕ := piCost t + (Csim + Pmax) * reqCost t

open Classical in
/-- **The flag's budget.** -/
theorem prFlag_flat_le {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) (X : OracleComp MultiSpec Bool) {Q K : ℕ}
    (hQ : QueryCostAtMost X piCost Q) (hK : QueryCostAtMost X reqCost K) (E P : PE)
    (hN : (E ++ P).length + (Q + (Csim + Pmax) * K) ≤ N) :
    prFlag (flat X) ((E, P), ⟨E ++ P, [], false⟩) ≤ (Q + (Csim + Pmax) * K : ℕ) * β := by
  unfold prFlag flat
  rw [← QueryImpl.simulateQ_compose]
  have hW : 1 ≤ Csim + Pmax := by rw [Csim_eq]; omega
  have h := Common.prEvent_run_bad_le (trueG ∘ₛ flatImpl) (fun s ↦ s.2.flag = true) (fun _ ↦ True) wB
    (fun s ↦ (s.1.1 ++ s.1.2).length) N β (fun _ _ _ _ _ ↦ trivial) ?_ ?_ X (Q + (Csim + Pmax) * K)
    (qca_add hQ (qca_scale (Csim + Pmax) hK)) ((E, P), ⟨E ++ P, [], false⟩) trivial (by simpa using hN)
  · simpa using h
  · intro t s _ z hz
    rcases t with q | r
    · have e : (trueG ∘ₛ flatImpl) (.inl q) = trueG (.inl q) := by
        simp [QueryImpl.apply_compose, flatImpl, rpoLift]
      rw [e] at hz
      have := (trueG_size_flag (.inl q) s z hz).1
      rcases q with n | q <;> simp only [wB, piCost, reqCost, costPiF, costProgF] at this ⊢ <;> omega
    · by_cases hrel : Relation r.1 r.2
      · have := size_trueG_flat hrel s z (by simpa [QueryImpl.apply_compose] using hz)
        have hw : wB (Sum.inr r) = Csim + Pmax := by simp [wB, piCost, reqCost]
        rw [hw]; exact this
      · simp only [QueryImpl.apply_compose, flatImpl] at hz
        rw [if_neg hrel] at hz
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
  · intro t s _ hs hsz
    rcases t with q | r
    · have e : (trueG ∘ₛ flatImpl) (.inl q) = trueG (.inl q) := by
        simp [QueryImpl.apply_compose, flatImpl, rpoLift]
      rw [e]
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_]
      · exact bot_le
      · rw [(trueG_size_flag (.inl q) s z hz).2 rfl]
        exact hs
    · simp only [QueryImpl.apply_compose, flatImpl]
      by_cases hrel : Relation r.1 r.2
      · rw [if_pos hrel]
        refine (hβ r.1 s.1 s.2 (by simpa using hs) (by simp only [wB, reqCost, piCost, List.length_append] at hsz ⊢; omega)).trans ?_
        simp only [wB, piCost, reqCost, mul_one, zero_add]
        calc β = 1 * β := (one_mul β).symm
          _ ≤ _ := by gcongr; exact_mod_cast hW
      · rw [if_neg hrel]
        simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
        simp [hs]

end

end V5z.Multi
