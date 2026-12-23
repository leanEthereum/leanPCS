-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the hybrid step `G_{i+1} ≈ G_i` (the `i`-th proof real against simulated) by the
-- pre-proof theorem `V5z.zeroKnowledge_pre`, the later simulated proofs emulated in its post-proof phase.
import ZK5End.MultiBudget

/-!
# The hybrid step and the chain

The hybrids `G_j = hybRun j A 0` (`ZK5End.MultiHyb`): the first `j` proofs real, the others simulated. Step `i`
(`G_{i+1}` against `G_i`) is one application of `zeroKnowledge_pre` (`ZK5End.PreEnd`):

* **the pre-proof phase** `preAdv A i`: the distinguisher cut at its `i`-th request in the relation (`cut`), the
  earlier ones answered by the deployed prover, a computation of the model of at most `Q + i · Creal` calls; it
  returns that request (or, if the distinguisher stopped first, a fixed pair of the relation, `w₀`);
* **the post-proof phase** `postD A Qd`: the distinguisher's continuation on the proof, its later requests answered
  by the simulator with its programming kept privately (`emulRun`), at most `Qd = Q + K · Csim` calls (`capRPO`).

The pre-proof theorem's real experiment is within `eD` of `G_{i+1}`, its ideal one of `G_i` (`close_emulate`,
`prFlag_flat_le`), so **`step`**: `Within G_{i+1} G_i (ζPre (Q + i Creal) Qd + 2 eD)`; **`chain`**: the real experiment
is within the sum over `i < K` of the ideal one.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (CloseF)
open V5zCore.PlainZkTable.Emulate (cInv)
open scoped ENNReal

set_option autoImplicit false

-- The coins' draw is never unfolded here (a closed computation over `padRows` words).
attribute [local irreducible] V5z.sampleCoins5

noncomputable section

/-! ### Helpers -/

theorem closeF_bind_supp {γ β : Type} (Y : ProbComp γ) {f g : γ → ProbComp β} {e : ℝ≥0∞}
    (h : ∀ a ∈ support Y, CloseF (f a) (g a) e) : CloseF (Y >>= f) (Y >>= g) e := by
  classical
  refine (CloseF.bind_left Y (fun a ↦ if a ∈ support Y then e else 1) fun a ↦ ?_).mono ?_
  · split_ifs with ha
    · exact h a ha
    · exact CloseF.of_one_le le_rfl
  · calc ∑' a, Pr{let y ← Y}[y = a] * (if a ∈ support Y then e else 1)
        ≤ ∑' a, Pr{let y ← Y}[y = a] * e := ENNReal.tsum_le_tsum fun a ↦ by
          split_ifs with ha
          · exact le_rfl
          · rw [prEvent_eq_zero_of_not_mem_support Y ha, zero_mul, zero_mul]
      _ = e := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem closeF_of_eq {γ : Type} {X Y : ProbComp γ} (h : ∀ a, Pr{let y ← X}[y = a] = Pr{let y ← Y}[y = a])
    (e : ℝ≥0∞) : CloseF X Y e := fun g _ ↦ by
  simp_rw [h]
  exact le_self_add

theorem prEvent_bind_const {γ β : Type} (Y : ProbComp γ) (b : β) (a : β) :
    Pr{let y ← Y >>= fun _ ↦ (pure b : ProbComp β)}[y = a] = Pr{let y ← (pure b : ProbComp β)}[y = a] := by
  rw [prEvent_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem within_of_closeF {A B : ProbComp Bool} {e : ℝ≥0∞} (h₁ : CloseF A B e) (h₂ : CloseF B A e) :
    V5z.Within A B e :=
  ⟨h₁.prEvent_le _, h₂.prEvent_le _⟩

theorem run'_liftSim_bind {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (f : α → StateT SimState ProbComp β) (s : SimState) :
    (liftSim X >>= f).run' s = (liftSim X).run s >>= fun z ↦ (f z.1).run' z.2 := by
  rw [StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

theorem run'_bind {α β : Type} (X : StateT SimState ProbComp α) (f : α → StateT SimState ProbComp β)
    (s : SimState) : (X >>= f).run' s = X.run s >>= fun z ↦ (f z.1).run' z.2 := by
  rw [StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

theorem mem_support_liftSim {α : Type} (X : OracleComp RandomPermutationOracles α) (s : SimState)
    {z : α × SimState} (hz : z ∈ support ((liftSim X).run s)) : z.1 ∈ support X := by
  refine OracleComp.support_simulateQ_run'_subset progOracle X s ?_
  rw [StateT.run'_eq, support_map]
  exact ⟨z, hz, rfl⟩

/-- **Two continuations of a model computation**, compared from every state it may reach from the empty one. -/
theorem closeF_liftSim {γ : Type} (X : OracleComp RandomPermutationOracles γ) {n : ℕ}
    (hX : QueryCostAtMost X permutationCallCost n) {f g : γ → StateT SimState ProbComp Bool} {e : ℝ≥0∞}
    (h : ∀ c ∈ support X, ∀ E : PE, E.length ≤ n →
      CloseF ((f c).run' (E, [])) ((g c).run' (E, [])) e ∧ CloseF ((g c).run' (E, [])) ((f c).run' (E, [])) e) :
    V5z.Within ((liftSim X >>= f).run' simS₀) ((liftSim X >>= g).run' simS₀) e := by
  rw [run'_liftSim_bind, run'_liftSim_bind]
  have hz : ∀ z ∈ support ((liftSim X).run simS₀), z.1 ∈ support X ∧ z.2 = (z.2.1, []) ∧ z.2.1.length ≤ n :=
    fun z hz ↦ by
      obtain ⟨h1, h2⟩ := size_liftSim X hX [] [] z hz
      exact ⟨mem_support_liftSim X _ hz, Prod.ext rfl h1, by simpa using h2⟩
  refine within_of_closeF (closeF_bind_supp _ fun z hzs ↦ ?_) (closeF_bind_supp _ fun z hzs ↦ ?_)
  · obtain ⟨h1, h2, h3⟩ := hz z hzs
    rw [h2]; exact (h z.1 h1 z.2.1 h3).1
  · obtain ⟨h1, h2, h3⟩ := hz z hzs
    rw [h2]; exact (h z.1 h1 z.2.1 h3).2

theorem liftSim_bind' {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) : liftSim (X >>= f) = liftSim X >>= fun a ↦ liftSim (f a) :=
  simulateQ_bind _ _ _

/-! ### The step's phases -/

/-- A fixed secret (its statement in the relation with it). -/
def w₀ : Secret := ⟨Vector.replicate 32 0, Vector.replicate depth (Vector.replicate 32 0), Vector.replicate depth false⟩

theorem rel_w₀ : Relation w₀.statement w₀ := rfl

open Classical in
/-- The pre-proof phase's output from the cut. -/
def outPre (c : CutOut Bool) : CutOut Bool × Statement × Secret :=
  match c with
  | .inl b => (.inl b, w₀.statement, w₀)
  | .inr (r, k) => if Relation r.1 r.2 then (.inr (r, k), r.1, r.2) else (.inl false, w₀.statement, w₀)

/-- **The pre-proof phase of step `i`.** -/
def preAdv (A : MultiAdv5) (i : ℕ) : V5z.PreAdv5 (CutOut Bool) :=
  (outPre <$> cut A i : OracleComp RandomPermutationOracles (CutOut Bool × Statement × Secret))

/-- **The post-proof phase**: the verdict, or the continuation on the proof with the later requests simulated and
their programming kept privately, at most `Qd` calls. -/
def postD (Qd : ℕ) : CutOut Bool → V5z.Distinguisher5
  | .inl b => fun _ ↦ pure b
  | .inr (_, k) => fun p ↦ capRPO (emulRun (k p)) Qd

theorem queryCost_realProve (r : Statement × Secret) :
    QueryCostAtMost (realProve r) permutationCallCost Creal := by
  unfold realProve
  generalize hS : V5z.sampleCoins5 = S
  exact V5z.StepWT.QCR.bind_le (a := 0) (b := Creal) (qcr_of_sampleCoins5_eq hS)
    (fun coins ↦ queryCost_proveWithPcs5_real _ _ _) (by omega)


theorem qca_cut (A : MultiAdv5) (i : ℕ) {Q : ℕ} (hQ : QueryCostAtMost A piCost Q) :
    QueryCostAtMost (cut A i) permutationCallCost (Q + i * Creal) := by
  exact qca_cutW realProve queryCost_realProve A i Q hQ

/-! ### The step -/

/-- The post-proof phase's calls. -/
def Qd (K Q : ℕ) : ℕ := Q + K * Csim

/-- A bound on a proof's calls and programmed edges. -/
def Cm : ℕ := Creal + Csim + Pmax

/-- A bound on the state's edges after the pre-proof phase and the proof. -/
def L0 (K Q : ℕ) : ℕ := Q + K * Cm

/-- The emulation's size bound. -/
def Lmx (K Q : ℕ) : ℕ := L0 K Q + Qd K Q + K * Pmax

/-- **The emulation's error**: the programmed outputs hit by a fresh answer, and the flag. -/
def eD (K Q : ℕ) (β : ℝ≥0∞) : ℝ≥0∞ :=
  (Qd K Q : ℕ) * ((K * Pmax : ℕ) * cInv KeccakState (Lmx K Q)) + (Q + (Csim + Pmax) * K : ℕ) * β

/-- **The continuation against its emulation**, from a state of at most `L0` edges. -/
theorem close_tail {β : ℝ≥0∞} {N K Q : ℕ} (hβ : FlagCall β N) (hN : L0 K Q + (Q + (Csim + Pmax) * K) ≤ N)
    (hL : Lmx K Q < Fintype.card KeccakState) (k : Option Proof5 → OracleComp MultiSpec Bool)
    (hk : ∀ p, QueryCostAtMost (k p) piCost Q ∧ QueryCostAtMost (k p) reqCost K) (p : Option Proof5)
    (E P : PE) (hEP : E.length + P.length ≤ L0 K Q) :
    CloseF ((simulateQ trueMulti (k p)).run' (E, P)) ((liftSim (capRPO (emulRun (k p)) (Qd K Q))).run' (E, P))
        (eD K Q β) ∧
      CloseF ((liftSim (capRPO (emulRun (k p)) (Qd K Q))).run' (E, P)) ((simulateQ trueMulti (k p)).run' (E, P))
        (eD K Q β) := by
  unfold Qd
  rw [capRPO_eq _ _ (queryCost_emulRun (hk p).1 (hk p).2)]
  have h := close_emulate (k p) (hk p).1 (hk p).2 E P hL (by unfold Lmx Qd; omega)
  have hf := prFlag_flat_le hβ (k p) (hk p).1 (hk p).2 E P (by simp only [List.length_append]; omega)
  have hle : ((Q + K * Csim : ℕ) : ℝ≥0∞) * ((K * Pmax : ℕ) * cInv KeccakState (Lmx K Q)) +
      prFlag (flat (k p)) ((E, P), ⟨E ++ P, [], false⟩) ≤ eD K Q β := by
    unfold eD Qd
    exact add_le_add_right hf _
  exact ⟨h.1.mono hle, h.2.mono hle⟩

theorem cm_ge (i K : ℕ) (hi : i < K) : i * Creal + Cm ≤ K * Cm := by
  have h1 : i * Creal ≤ i * Cm := Nat.mul_le_mul_left i (by unfold Cm; omega)
  have h2 : (i + 1) * Cm ≤ K * Cm := Nat.mul_le_mul_right Cm hi
  rw [Nat.add_one_mul] at h2
  omega

/-- **The real side**: `G_{i+1}` against the pre-proof theorem's real experiment. -/
theorem step_real (A : MultiAdv5) {K Q : ℕ} (hQ : QueryCostAtMost A piCost Q) (hK : QueryCostAtMost A reqCost K)
    {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) (hN : L0 K Q + (Q + (Csim + Pmax) * K) ≤ N)
    (hL : Lmx K Q < Fintype.card KeccakState) {i : ℕ} (hi : i < K) :
    V5z.Within ((hybRun (i + 1) A 0).run' simS₀)
      (V5z.pcsExperiment5Pre (realPcs queryPermutation nonceFuel) (preAdv A i) (postD (Qd K Q))) (eD K Q β) := by
  rw [hybRun_cut (i + 1) A i 0 (by omega), Nat.zero_add]
  unfold V5z.pcsExperiment5Pre preAdv
  rw [V5z.StepWT.runWithRandomPermutation_eq, bind_map_left, simulateQ_bind]
  refine closeF_liftSim (cut A i) (qca_cut A i hQ) fun c hc E hE ↦ ?_
  rcases c with b | ⟨r, k⟩
  · have ho : outPre (.inl b) = (.inl b, w₀.statement, w₀) := rfl
    simp only [hybTail, ho]
    rw [if_pos rel_w₀, ← bind_assoc, simulateQ_bind, run'_bind]
    refine ⟨closeF_of_eq (fun a ↦ ?_) _, closeF_of_eq (fun a ↦ ?_) _⟩
    · rw [StateT.run'_eq, StateT.run_pure, map_pure]
      exact (prEvent_bind_const _ b a).symm
    · rw [StateT.run'_eq, StateT.run_pure, map_pure]
      exact prEvent_bind_const _ b a
  · obtain ⟨hrel, hk⟩ := cut_supp A i Q K hQ hK _ hc r k rfl
    have ho : outPre (.inr (r, k)) = (.inr (r, k), r.1, r.2) := by simp [outPre, hrel]
    simp only [hybTail, ho, if_pos (Nat.lt_succ_self i)]
    rw [if_pos hrel, ← bind_assoc]
    show CloseF ((liftSim (realProve r) >>= fun p ↦ hybRun (i + 1) (k p) (i + 1)).run' (E, []))
        ((liftSim (realProve r >>= fun p ↦ capRPO (emulRun (k p)) (Qd K Q))).run' (E, [])) _ ∧
      CloseF ((liftSim (realProve r >>= fun p ↦ capRPO (emulRun (k p)) (Qd K Q))).run' (E, []))
        ((liftSim (realProve r) >>= fun p ↦ hybRun (i + 1) (k p) (i + 1)).run' (E, [])) _
    rw [liftSim_bind', run'_bind, run'_bind]
    simp only [hybRun_ge (i + 1) _ (i + 1) le_rfl]
    have key : ∀ z ∈ support ((liftSim (realProve r)).run (E, [])),
        CloseF ((simulateQ trueMulti (k z.1)).run' z.2) ((liftSim (capRPO (emulRun (k z.1)) (Qd K Q))).run' z.2)
          (eD K Q β) ∧
        CloseF ((liftSim (capRPO (emulRun (k z.1)) (Qd K Q))).run' z.2) ((simulateQ trueMulti (k z.1)).run' z.2)
          (eD K Q β) := by
      intro z hz
      obtain ⟨h1, h2⟩ := size_liftSim (realProve r) (queryCost_realProve r) E [] z hz
      have e : z.2 = (z.2.1, []) := Prod.ext rfl h1
      rw [e]
      exact close_tail hβ hN hL k hk z.1 z.2.1 [] (by
        have := cm_ge i K hi; unfold L0; simp only [List.length_nil]; unfold Cm at this ⊢; omega)
    exact ⟨closeF_bind_supp _ fun z hz ↦ (key z hz).1, closeF_bind_supp _ fun z hz ↦ (key z hz).2⟩

/-- **The ideal side**: `G_i` against the pre-proof theorem's ideal experiment. -/
theorem step_ideal (A : MultiAdv5) {K Q : ℕ} (hQ : QueryCostAtMost A piCost Q) (hK : QueryCostAtMost A reqCost K)
    {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N) (hN : L0 K Q + (Q + (Csim + Pmax) * K) ≤ N)
    (hL : Lmx K Q < Fintype.card KeccakState) {i : ℕ} (hi : i < K) :
    V5z.Within ((hybRun i A 0).run' simS₀)
      (V5z.idealExperiment5Pre simS₀ simulator5 progOracle (preAdv A i) (postD (Qd K Q))) (eD K Q β) := by
  rw [hybRun_cut i A i 0 (by omega), Nat.zero_add]
  unfold V5z.idealExperiment5Pre preAdv
  rw [simulateQ_map, bind_map_left]
  refine closeF_liftSim (cut A i) (qca_cut A i hQ) fun c hc E hE ↦ ?_
  rcases c with b | ⟨r, k⟩
  · have ho : outPre (.inl b) = (.inl b, w₀.statement, w₀) := rfl
    simp only [hybTail, ho]
    rw [if_pos rel_w₀, run'_bind]
    refine ⟨closeF_of_eq (fun a ↦ ?_) _, closeF_of_eq (fun a ↦ ?_) _⟩
    · simp only [postD, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (prEvent_bind_const _ b a).symm
    · simp only [postD, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact prEvent_bind_const _ b a
  · obtain ⟨hrel, hk⟩ := cut_supp A i Q K hQ hK _ hc r k rfl
    have ho : outPre (.inr (r, k)) = (.inr (r, k), r.1, r.2) := by simp [outPre, hrel]
    simp only [hybTail, ho, if_neg (Nat.lt_irrefl i)]
    rw [if_pos hrel, run'_bind, run'_bind]
    simp only [hybRun_ge i _ (i + 1) (Nat.le_succ i)]
    have key : ∀ z ∈ support ((simulator5 r.1).run (E, [])),
        CloseF ((simulateQ trueMulti (k z.1)).run' z.2) ((simulateQ progOracle (capRPO (emulRun (k z.1)) (Qd K Q))).run' z.2)
          (eD K Q β) ∧
        CloseF ((simulateQ progOracle (capRPO (emulRun (k z.1)) (Qd K Q))).run' z.2) ((simulateQ trueMulti (k z.1)).run' z.2)
          (eD K Q β) := by
      intro z hz
      have hs := size_simulator5 r.1 (E, []) z hz
      exact close_tail hβ hN hL k hk z.1 z.2.1 z.2.2 (by
        have := cm_ge i K hi; unfold L0; simp only [List.length_nil] at hs; unfold Cm at this ⊢
        omega)
    exact ⟨closeF_bind_supp _ fun z hz ↦ (key z hz).1, closeF_bind_supp _ fun z hz ↦ (key z hz).2⟩

end

end V5z.Multi
