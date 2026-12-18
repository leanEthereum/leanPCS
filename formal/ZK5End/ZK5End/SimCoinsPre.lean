-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `PreLam` (`SimCoins.lean`) from its core, the grinding of `λ`
-- in the simulated commitment's run with the mask fixed (`CoreGrind`).
import ZK5End.SimCoins
import ZK5End.AdaptGlueW
import ZK5End.StepWTCost

/-!
# `PreLam` from the grinding core

`PreLam` asks, in the computed coins `simCoinsM`, `E[g z λ] ≤ (Q + 1) avgZL g + εpre Q Qpre`. Only the run up to `λ`
matters: the mask is drawn first and changes no edge (`liftSim_len`), the commitment's answer is a function of the
out-of-domain point once the mask is fixed, a cut claim gives nothing, and after `λ` the coins' computation
(`tailAfter`) keeps `λ`. So `PreLam` follows from **`CoreGrind L εpre`**: for every function `o` of the
out-of-domain point (the committed answer) and every `mid`, the run **`lamRun L o mid`** (the simulated commitment,
`mid` on it, then for a claim on the commitment's root of at most `L.n` coordinates `lamPre`: the claim's sponge, the root's halves, the
out-of-domain point, `λ`) has `E[g z λ] ≤ (Q + 1) avgZL g + εpre Q Qpre` from every `E₀` of at most `Qpre` edges.

* **`preLam_of_core`**: `CoreGrind L εpre → PreLam L nq good εpre`, for every `nq`, `good`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Expectations -/

section Expect

variable {α β γ : Type}

theorem expect_def (X : ProbComp β) (F : β → ℝ≥0∞) : expect X F = ∑' a, Pr{let y ← X}[y = a] * F a := rfl

theorem expect_pure (b : β) (F : β → ℝ≥0∞) : expect (pure b : ProbComp β) F = F b := by
  classical
  unfold expect
  rw [tsum_eq_single b fun o ho ↦ by rw [prEvent_pure, if_neg (Ne.symm ho), zero_mul]]
  rw [prEvent_pure, if_pos rfl, one_mul]

theorem expect_bind (X : ProbComp α) (k : α → ProbComp β) (F : β → ℝ≥0∞) :
    expect (X >>= k) F = ∑' a, Pr{let y ← X}[y = a] * expect (k a) F := by
  unfold expect
  rw [tsum_prEvent_bind_mul]

theorem expect_map (X : ProbComp α) (f : α → β) (F : β → ℝ≥0∞) :
    expect (f <$> X) F = expect X (F ∘ f) := by
  rw [map_eq_bind_pure_comp, expect_bind]
  unfold expect
  refine tsum_congr fun a ↦ ?_
  rw [Function.comp_apply, ← expect, expect_pure]
  rfl

theorem prEvent_eq_of_not_mem {X : ProbComp α} {a : α} (h : a ∉ support X) : Pr{let y ← X}[y = a] = 0 :=
  (prEvent_eq_zero_iff _ _).2 fun y hy he ↦ h (he ▸ hy)

theorem expect_le_const (X : ProbComp α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ a ∈ support X, F a ≤ c) :
    expect X F ≤ c := by
  unfold expect
  calc ∑' a, Pr{let y ← X}[y = a] * F a ≤ ∑' a, Pr{let y ← X}[y = a] * c := by
        refine ENNReal.tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ support X
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [prEvent_eq_of_not_mem ha, zero_mul, zero_mul]
    _ = (∑' a, Pr{let y ← X}[y = a]) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by gcongr; exact (tsum_prEvent_eq_one X).le
    _ = c := one_mul c

theorem expect_bind_le_const (X : ProbComp α) (k : α → ProbComp β) (F : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ support X, expect (k a) F ≤ c) : expect (X >>= k) F ≤ c := by
  rw [expect_bind]
  calc ∑' a, Pr{let y ← X}[y = a] * expect (k a) F ≤ ∑' a, Pr{let y ← X}[y = a] * c := by
        refine ENNReal.tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ support X
        · exact mul_le_mul' le_rfl (h a ha)
        · rw [prEvent_eq_of_not_mem ha, zero_mul, zero_mul]
    _ = (∑' a, Pr{let y ← X}[y = a]) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by gcongr; exact (tsum_prEvent_eq_one X).le
    _ = c := one_mul c

theorem expect_bind_le (X : ProbComp α) (k : α → ProbComp β) (k' : α → ProbComp γ) (F : β → ℝ≥0∞)
    (F' : γ → ℝ≥0∞)
    (h : ∀ a ∈ support X, expect (k a) F ≤ expect (k' a) F') : expect (X >>= k) F ≤ expect (X >>= k') F' := by
  rw [expect_bind, expect_bind]
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support X
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [prEvent_eq_of_not_mem ha, zero_mul, zero_mul]

variable {σ : Type}

theorem run'_map_eq (X : StateT σ ProbComp α) (f : α → β) (s : σ) : (f <$> X).run' s = f <$> X.run' s := by
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **A step and its continuation, compared pointwise** on the step's support. -/
theorem expect_run_bind_le (X : StateT σ ProbComp α) (k : α → StateT σ ProbComp β)
    (k' : α → StateT σ ProbComp γ) (F : β → ℝ≥0∞) (F' : γ → ℝ≥0∞) (s : σ) (h : ∀ p ∈ support (X.run s), expect ((k p.1).run' p.2) F ≤ expect ((k' p.1).run' p.2) F') :
    expect ((X >>= k).run' s) F ≤ expect ((X >>= k').run' s) F' := by
  rw [run'_bind_eq, run'_bind_eq]
  exact expect_bind_le _ _ _ _ _ h

theorem expect_run_bind_le_const (X : StateT σ ProbComp α) (k : α → StateT σ ProbComp β) (F : β → ℝ≥0∞)
    (c : ℝ≥0∞) (s : σ) (h : ∀ p ∈ support (X.run s), expect ((k p.1).run' p.2) F ≤ c) :
    expect ((X >>= k).run' s) F ≤ c := by
  rw [run'_bind_eq]
  exact expect_bind_le_const _ _ _ _ h

end Expect

/-! ### The run up to `λ` -/

/-- The value of `g` at a run's `(z, λ)`, `0` at none. -/
def lamVal {n : ℕ} (g : (Fin 1 → Fin n → E) → E → ℝ≥0∞) : Option (List E × E) → ℝ≥0∞
  | none => 0
  | some (z, lam) => g (fun _ i ↦ z.getD i 0) lam

variable (L : V5zCore.Layout)

/-- **After the commitment, the run up to `λ`**: `mid` on the commitment's root and the answer `o z`, then for a
claim on that root of at most `L.n` coordinates the opening up to `λ` (`lamPre`). Returns the commitment's
out-of-domain point and `λ`. -/
def lamRest (w : SimPre) (o : List E → E) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp (Option (List E × E)) := do
  let e ← liftSim (mid ⟨w.root, o w.z⟩)
  match e with
  | .inl _ => pure none
  | .inr (_, c, claim) =>
    if c.root = w.root ∧ claim.point.length ≤ L.n then
      (fun q ↦ some (w.z, q.2.1)) <$> lamPre simPerm w.root c claim
    else pure none

/-- **The run up to `λ`**: the simulated commitment, then `lamRest`. -/
def lamRun (o : List E → E) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp (Option (List E × E)) :=
  simCommitPre L.n >>= fun w ↦ lamRest L w o mid

/-- **The grinding core**: from every `E₀` of at most `Qpre` edges, for every committed answer `o` (a function of
the out-of-domain point) and every `mid` of at most `Q` calls, `E[g z λ] ≤ (Q + 1) avgZL g + εpre Q Qpre` for every
`[0, 1]`-valued `g`. -/
def CoreGrind (εpre : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
    ∀ (o : List E → E) (g : (Fin 1 → Fin L.n → E) → E → ℝ≥0∞), (∀ z lam, g z lam ≤ 1) →
      expect ((lamRun L o mid).run' (E₀, [])) (lamVal g) ≤ (Q + 1) * avgZL g + εpre Q Qpre

/-! ### `PreLam` from the core -/

/-- After the commitment, the computed coins' value is at most the run up to `λ`'s. -/
theorem expect_coinsContM_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq : ℕ)
    (g : (Fin 1 → Fin L.n → E) → E → ℝ≥0∞) (r : Fin L.maskDim → K) (w : SimPre)
    (e : Bool ⊕ (σ × Commitment × Claim)) (s : SimState) :
    expect ((coinsContM L fake good D nq
        (r, (Hd5.sim L.n w.ys w.levels w.z, (⟨w.root, tableEval (L.table D r).toArray w.z⟩ : Commitment)), e)).run' s)
        (optVal fun _ co ↦ g co.z co.lam) ≤
      expect ((match e with
        | .inl _ => pure none
        | .inr (_, c, claim) =>
          if c.root = w.root ∧ claim.point.length ≤ L.n then
            (fun q ↦ some (w.z, q.2.1)) <$> lamPre simPerm w.root c claim
          else pure none :
          StateT SimState ProbComp (Option (List E × E))).run' s) (lamVal g) := by
  classical
  unfold coinsContM
  by_cases hf : flagOf L good D (r, (Hd5.sim L.n w.ys w.levels w.z,
      (⟨w.root, tableEval (L.table D r).toArray w.z⟩ : Commitment)), e) = true
  · rw [if_pos hf, StateT.run'_eq, StateT.run_pure, map_pure, expect_pure]
    exact zero_le
  · rw [if_neg hf]
    rcases e with b | ⟨st, c, claim⟩
    · simp only [StateT.run'_eq, StateT.run_pure, map_pure, expect_pure, optVal, lamVal, le_refl]
    · obtain ⟨hc, -, hl⟩ := flagOf_false L good D r _ _ st c claim hf
      have hroot : c.root = w.root ∧ claim.point.length ≤ L.n := ⟨by rw [hc], hl⟩
      simp only [hroot, and_self, if_true]
      rw [run'_map_eq, run'_map_eq, coinTail, run'_bind_eq, expect_map, expect_map, expect_bind,
        StateT.run'_eq, expect_map, expect_def]
      refine ENNReal.tsum_le_tsum fun p ↦ mul_le_mul' le_rfl ?_
      rw [run'_map_eq, expect_map]
      refine expect_le_const _ _ _ fun _ _ ↦ le_of_eq ?_
      rfl

/-- **`PreLam` from the grinding core.** -/
theorem preLam_of_core {εpre : ℕ → ℕ → ℝ≥0∞} (h : CoreGrind L εpre) (nq : ℕ) (good : List E → Prop) :
    PreLam L nq good εpre := by
  classical
  intro fake D σ mid Q Qpre E₀ hE hQ g hg
  unfold simCoinsM preOne
  simp only [bind_assoc, pure_bind]
  refine expect_run_bind_le_const _ _ _ _ _ fun z hz ↦ ?_
  obtain ⟨hlen, h2⟩ := GlueW.liftSim_len _ 0 (queryCost_sampleWords L.maskDim) _ z hz
  have hs : z.2 = (z.2.1, []) := Prod.ext rfl h2
  rw [hs]
  have hE' : z.2.1.length ≤ Qpre := by simp at hlen; omega
  refine le_trans ?_ (h mid Q Qpre z.2.1 hE' hQ (fun zz ↦ tableEval (L.table D z.1).toArray zz) g hg)
  unfold oneCommit lamRun lamRest
  rw [if_pos rfl, simCommit_eq]
  simp only [bind_assoc, pure_bind]
  apply expect_run_bind_le
  intro w _
  apply expect_run_bind_le
  intro e _
  exact expect_coinsContM_le L fake good D nq g z.1 w.1 e.1 e.2

end

end V5z.StepWT

/-- info: 'V5z.StepWT.preLam_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.preLam_of_core
