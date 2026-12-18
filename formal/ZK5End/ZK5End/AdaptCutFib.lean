-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the simulated prefix's runs split over the commitment's
-- answer (`ZK_PLAIN_WHIR.md` §4: the theorems used conditioned on the answers); VCVio's probability laws.
import ZK5End.AdaptCutHyb
import ZK5End.StepReveal
import PlainZkTable.CoupleTrace

/-!
# The simulated prefix split over the answer: `prob_preOne_true`, `within_of_fib`

In the simulated prefix `preOne L true D mid` the mask `r` is read only through the commitment's out-of-domain answer
`ansOf L D r z = tableEval (L.table D r) z` (`simCommit` draws the chain answers, the levels, the root and `z` with
no mask), until the continuation. So any experiment `(preOne L true D mid >>= k).run' s₀` is a sum over the
mask-free commitment (`simCommitPre`, its state `s₁`), the answer `o`, `mid`'s output and state `y` on `⟨root, o⟩`,
of **the continuation weighted over the answer's fibre** (`fibSum`):
`Σ_{r : ansOf L D r z = o} μ r · Pr[k (r, ⟨root, o⟩, y.1) from y.2]` (`prob_preOne_true`, `μ` the mask's law).

**`within_of_fib`**: two continuations whose fibre sums are within a third continuation's (`bad`) at every
commitment with `GZ z` are within the bad continuation's probability plus `Pr[¬ GZ z]` (the commitment's point). This
is the adaptive claim reduced to **one opening from a fixed state, the mask uniform on the answer's fibre**: the
static theorems (Theorems 1 and 5) conditioned on the answer.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep coinsOf)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-! ### The fibres of the answer -/

/-- **The commitment's answer** at `z` of the table of data `D` and mask `r`. -/
def ansOf (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (z : List E) : E := tableEval (L.table D r).toArray z

/-- The mask's law (`sampleWords` on the model's coins). -/
def maskDist : ProbComp (Fin L.maskDim → K) := simulateQ coinsOf (sampleWords L.maskDim)

/-- The mask's weights. -/
def μm (r : Fin L.maskDim → K) : ℝ≥0∞ := Pr{let x ← maskDist L}[x = r]

/-- **The answer's fibre**: the masks with the answer `o` at `z`. -/
def fib (D : Fin L.dataDim → K) (z : List E) (o : E) : Finset (Fin L.maskDim → K) :=
  Finset.univ.filter fun r ↦ ansOf L D r z = o

/-- The answers the masks give at `z`. -/
def answers (D : Fin L.dataDim → K) (z : List E) : Finset E := Finset.univ.image fun r ↦ ansOf L D r z

/-- The prefix's output type. -/
abbrev PreOut (σ : Type) : Type := (Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))

/-- The prefix's output at the mask-free commitment `w`, the mask `r`, the answer `o`, `mid`'s output `e`. -/
def preOut {σ : Type} (w : SimPre) (r : Fin L.maskDim → K) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) :
    PreOut L σ :=
  (r, (Hd5.sim L.n w.ys w.levels w.z, ⟨w.root, o⟩), e)

/-- **A continuation weighted over the answer's fibre**, from the state `s`. -/
def fibSum {σ : Type} (k : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K) (w : SimPre)
    (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState) : ℝ≥0∞ :=
  ∑ r ∈ fib L D w.z o, μm L r * Pr{let b ← (k (preOut L w r o e)).run' s}[b = true]

/-- **The experiment after the mask-free commitment** `w` (state `s₁`): over the answers `o`, `mid` on `⟨root, o⟩`,
the continuation's fibre sum. -/
def innerSum {σ : Type} (k : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (w : SimPre)
    (s₁ : SimState) : ℝ≥0∞ :=
  ∑ o ∈ answers L D w.z, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
    Pr{let x ← (liftSim (mid ⟨w.root, o⟩)).run s₁}[x = y] * fibSum L k D w o y.1 y.2

/-! ### The split -/

/-- The simulated prefix: the mask, the mask-free commitment, `mid` on the root and the mask's answer. -/
theorem preOne_true_eq {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) :
    preOne L true D mid = liftSim (sampleWords L.maskDim) >>= fun r ↦ simCommitPre L.n >>= fun w ↦
      liftSim (mid ⟨w.root, ansOf L D r w.z⟩) >>= fun e ↦ pure (preOut L w r (ansOf L D r w.z) e) := by
  unfold preOne oneCommit
  simp only [if_pos, simCommit_eq, bind_assoc, pure_bind]
  rfl

theorem fibSum_le_mass {σ : Type} (k : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K)
    (w : SimPre) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState) :
    fibSum L k D w o e s ≤ ∑ r ∈ fib L D w.z o, μm L r :=
  Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right' (prEvent_le_one _)

/-- The mask weights sum to one. -/
theorem sum_μm : ∑ r, μm L r = 1 := by
  have h := tsum_prEvent_eq_one (maskDist L)
  rw [tsum_fintype] at h
  exact h

/-- The fibres' masses over the answers sum to one. -/
theorem sum_fib_mass (D : Fin L.dataDim → K) (z : List E) :
    ∑ o ∈ answers L D z, ∑ r ∈ fib L D z o, μm L r = 1 := by
  classical
  rw [← sum_μm L]
  exact Finset.sum_fiberwise_of_maps_to (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) _

/-- The experiment after a commitment is at most one. -/
theorem innerSum_le_one {σ : Type} (k : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (w : SimPre)
    (s₁ : SimState) : innerSum L k D mid w s₁ ≤ 1 := by
  rw [← sum_fib_mass L D w.z]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  calc ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
        Pr{let x ← (liftSim (mid ⟨w.root, o⟩)).run s₁}[x = y] * fibSum L k D w o y.1 y.2
      ≤ ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
        Pr{let x ← (liftSim (mid ⟨w.root, o⟩)).run s₁}[x = y] * ∑ r ∈ fib L D w.z o, μm L r :=
        ENNReal.tsum_le_tsum fun y ↦ by gcongr; exact fibSum_le_mass L k D w o y.1 y.2
    _ ≤ ∑ r ∈ fib L D w.z o, μm L r := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (tsum_prEvent_le_one _)

/-- **The split of the simulated prefix's experiments** over the mask-free commitment and the answer. -/
theorem prob_preOne_true {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (k : PreOut L σ → StateT SimState ProbComp Bool) (s₀ : SimState) :
    Pr{let b ← (preOne L true D mid >>= k).run' s₀}[b = true] =
      ∑' ws : SimPre × SimState, Pr{let x ← (simCommitPre L.n).run s₀}[x = ws] *
        innerSum L k D mid ws.1 ws.2 := by
  classical
  rw [preOne_true_eq]
  simp only [bind_assoc, pure_bind]
  rw [run'_bind_eq, indep_sampleWords L.maskDim s₀, bind_map_left, prEvent_bind_eq_tsum]
  simp_rw [run'_bind_eq, prEvent_bind_eq_tsum]
  -- `Σ_r μ r Σ_ws P ws Σ_y M y P_k` to `Σ_ws P ws Σ_r μ r Σ_y M y P_k`
  conv_lhs => enter [1, r]; rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ws ↦ ?_
  simp only [mul_left_comm _ (Pr{let x ← (simCommitPre L.n).run s₀}[x = ws])]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := answers L D ws.1.z)
    (g := fun r ↦ ansOf L D r ws.1.z) (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))]
  unfold innerSum
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  unfold fibSum fib
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]]
  exact (V5zCore.PlainZkTable.sum_tsum_swap _ _ _ _)

/-! ### Closeness from the fibres -/

/-- The experiments after a commitment add up over the answers and `mid`'s outputs. -/
theorem innerSum_add {σ : Type} (k k' : PreOut L σ → StateT SimState ProbComp Bool) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (w : SimPre)
    (s₁ : SimState) :
    innerSum L k D mid w s₁ + innerSum L k' D mid w s₁ =
      ∑ o ∈ answers L D w.z, ∑' y : (Bool ⊕ (σ × Commitment × Claim)) × SimState,
        Pr{let x ← (liftSim (mid ⟨w.root, o⟩)).run s₁}[x = y] *
          (fibSum L k D w o y.1 y.2 + fibSum L k' D w o y.1 y.2) := by
  unfold innerSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun y ↦ (mul_add _ _ _).symm

/-- **Closeness from the fibres**: two continuations whose fibre sums are within two bad continuations' at every
commitment with `GZ z` give experiments within the bad continuations' probabilities plus `Pr[GZ z = false]`. -/
theorem within_of_fib {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (k₀ k₁ bad₀ bad₁ : PreOut L σ → StateT SimState ProbComp Bool) (GZ : List E → Bool) (s₀ : SimState)
    (h : ∀ (w : SimPre) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState), GZ w.z = true →
      fibSum L k₀ D w o e s ≤ fibSum L k₁ D w o e s + (fibSum L bad₀ D w o e s + fibSum L bad₁ D w o e s) ∧
      fibSum L k₁ D w o e s ≤ fibSum L k₀ D w o e s + (fibSum L bad₀ D w o e s + fibSum L bad₁ D w o e s)) :
    Within ((preOne L true D mid >>= k₀).run' s₀) ((preOne L true D mid >>= k₁).run' s₀)
      (Pr{let b ← (preOne L true D mid >>= bad₀).run' s₀}[b = true] +
        Pr{let b ← (preOne L true D mid >>= bad₁).run' s₀}[b = true] +
        Pr{let ws ← (simCommitPre L.n).run s₀}[GZ ws.1.z = false]) := by
  classical
  have key : ∀ {a b : PreOut L σ → StateT SimState ProbComp Bool},
      (∀ (w : SimPre) (o : E) (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState), GZ w.z = true →
        fibSum L a D w o e s ≤ fibSum L b D w o e s + (fibSum L bad₀ D w o e s + fibSum L bad₁ D w o e s)) →
      Pr{let x ← (preOne L true D mid >>= a).run' s₀}[x = true] ≤
        Pr{let x ← (preOne L true D mid >>= b).run' s₀}[x = true] +
          (Pr{let x ← (preOne L true D mid >>= bad₀).run' s₀}[x = true] +
            Pr{let x ← (preOne L true D mid >>= bad₁).run' s₀}[x = true] +
            Pr{let ws ← (simCommitPre L.n).run s₀}[GZ ws.1.z = false]) := by
    intro a b hab
    rw [prob_preOne_true, prob_preOne_true, prob_preOne_true, prob_preOne_true, prEvent_eq_tsum_ite,
      ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun ws ↦ ?_
    by_cases hz : GZ ws.1.z = true
    · rw [if_neg (by simp [hz]), add_zero, ← mul_add, ← mul_add]
      gcongr
      rw [innerSum_add]
      unfold innerSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun o _ ↦ ?_
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun y ↦ ?_
      rw [← mul_add]
      gcongr
      exact hab ws.1 o y.1 y.2 hz
    · rw [if_pos (by simpa using hz)]
      calc Pr{let x ← (simCommitPre L.n).run s₀}[x = ws] * innerSum L a D mid ws.1 ws.2
          ≤ Pr{let x ← (simCommitPre L.n).run s₀}[x = ws] :=
            mul_le_of_le_one_right' (innerSum_le_one L a D mid ws.1 ws.2)
        _ ≤ _ := le_add_self.trans le_add_self
  exact ⟨key fun w o e s hz ↦ (h w o e s hz).1, key fun w o e s hz ↦ (h w o e s hz).2⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.within_of_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.within_of_fib
