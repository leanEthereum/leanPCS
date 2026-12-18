-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the pre-proof flags' commitment swaps (`T`'s, then `W`'s), by `FlagStep` reversed (`ZK5End.PreFlagSwap`)
-- mixed over the environments' prefixes (`ZK5End.AdaptGlueT`, `ZK5End.AdaptGlueW`).
import ZK5End.PreEnv
import ZK5End.PreFlagSwap
import ZK5End.TightSteps
import ZK5End.AssembleBound

/-!
# The pre-proof flags, reduced to the world `true, true`

* **`flagExpT_swap`** (any environment of `T`): `T`'s bad opening in the world `false, false` is at most the world
  `false, true`'s plus `εFlag tLayout Q` (`FlagStep` reversed at `T`, mixed over the run before `T`'s commitment).
* **`flagExpW2_swap`** (any environment of `W`, `T` simulated): `W`'s bad opening in the world `false, true` is at
  most the world `true, true`'s plus `εFlag wLayout Q` (`FlagStep` reversed at `W`, mixed over the prefix;
  `flagExpW2_eqdX`: the world `simW, true` as the prefix then `flagAt wLayout simW`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Generic -/

/-- **Mixing a pointwise bound plus a constant.** -/
theorem prEvent_bind_le_add_of_support {α : Type} (M : ProbComp α) (f g : α → ProbComp Bool) (c : ℝ≥0∞)
    (h : ∀ x ∈ support M, Pr{let b ← f x}[b = true] ≤ Pr{let b ← g x}[b = true] + c) :
    Pr{let b ← M >>= f}[b = true] ≤ Pr{let b ← M >>= g}[b = true] + c := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let z ← M}[z = x] * Pr{let b ← f x}[b = true]
      ≤ ∑' x, (Pr{let z ← M}[z = x] * Pr{let b ← g x}[b = true] + Pr{let z ← M}[z = x] * c) := by
        refine ENNReal.tsum_le_tsum fun x ↦ ?_
        by_cases hx : x ∈ support M
        · rw [← mul_add]
          exact mul_le_mul' le_rfl (h x hx)
        · simp [prEvent_eq_zero_of_not_mem_support M hx]
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem qcrF_map {α β : Type} {X : OracleComp RandomPermutationOracles α} {n : ℕ} (f : α → β) (h : QCR X n) :
    QCR (f <$> X) n := by
  rw [map_eq_bind_pure_comp]
  exact h.bind_le (b := 0) (fun _ ↦ qcr_pure _ _) (by omega)

/-! ### `T`'s swap, any environment -/

section TSwap

variable {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}

/-- `flagExpT` in the world `false, simT` is the generic run with the flag's tail. -/
theorem flagExpT_eq' (good : List E → Prop) (simT : Bool) (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    flagExpT good false simT pre₀ pre₁ pre₂ mid₁ mid₂ =
      (bodyG simT (fun _ ↦ false) (tailF (BadOne tLayout good)) pre₀ pre₁ pre₂ mid₁ mid₂).run' simS₀ := by
  unfold flagExpT
  refine congrArg (fun x ↦ StateT.run' x simS₀) ?_
  unfold bodyG
  simp only [hybPcs_commit_oneW, hybPcs_commit_oneT]
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun q ↦ bind_congr fun pW ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₂, D⟩
  · rfl
  · refine bind_congr fun pT ↦ bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₃, cW, clW⟩
    · rfl
    · refine bind_congr fun oW ↦ bind_congr fun e₂ ↦ ?_
      rcases e₂ with b | ⟨st₄, cT, clT⟩ <;> rfl

/-- `oneG` with the flag's tail is `flagAt`. -/
theorem oneG_flag_eq (simT : Bool) (good : List E → Prop) (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) (E₀ : Edges) :
    (oneG simT (fun _ ↦ false) (tailF (BadOne tLayout good)) D mid).run' (E₀, []) =
      flagAt tLayout simT good D mid E₀ := by
  unfold flagAt
  refine congrArg (fun x ↦ StateT.run' x (E₀, [])) ?_
  unfold oneG preOne
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

theorem kerG_flagAt (simT : Bool) (good : List E → Prop)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (st₂ : σ₂) (D : MaskKer.TData) (wh : Tree × Array K) (E₀ : Edges) :
    kerG simT (fun _ ↦ false) (tailF (BadOne tLayout good)) mid₁ mid₂ (.inr (st₂, D, wh), E₀) =
      flagAt tLayout simT good D.vec (midRunT mid₁ mid₂ st₂ wh) E₀ :=
  oneG_flag_eq simT good D.vec _ E₀

/-- **`T`'s swap for any environment**: `T`'s bad opening in the world `false, false` is at most the world
`false, true`'s plus `εFlag tLayout Q`, for environments of `Q₀ + … + Q₄ + 2 qo ≤ Q` calls (`W`'s two operations
`qo` each). -/
theorem flagExpT_swap [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] {good : List E → Prop} {qo : ℕ}
    (hqc : ∀ t, QueryCostAtMost (commitmentWith queryPermutation wLayout.n t) permutationCallCost qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ wLayout.n →
      QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost qo)
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Q₀ Q₁ Q₂ Q₃ Q₄ Q : ℕ) (hsum : Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + 2 * qo ≤ Q)
    (h₀ : QueryCostAtMost pre₀ permutationCallCost Q₀) (h₁ : ∀ s, QueryCostAtMost (pre₁ s) permutationCallCost Q₁)
    (h₂ : ∀ s c, QueryCostAtMost (pre₂ s c) permutationCallCost Q₂)
    (h₃ : ∀ s c, QueryCostAtMost (mid₁ s c) permutationCallCost Q₃)
    (h₄ : ∀ s o, QueryCostAtMost (mid₂ s o) permutationCallCost Q₄) (hs : ∀ s c, ShortClaims wLayout.n (mid₁ s c)) :
    Pr{let b ← flagExpT good false false pre₀ pre₁ pre₂ mid₁ mid₂}[b = true] ≤
      Pr{let b ← flagExpT good false true pre₀ pre₁ pre₂ mid₁ mid₂}[b = true] + V5z.FlagStep.εFlag tLayout Q := by
  have eF : ∀ simT, Pr{let b ← flagExpT good false simT pre₀ pre₁ pre₂ mid₁ mid₂}[b = true] =
      Pr{let b ← (simulateQ lazyRandomPermutationOracles (preRunT pre₀ pre₁ pre₂)).run [] >>=
        kerG simT (fun _ ↦ false) (tailF (BadOne tLayout good)) mid₁ mid₂}[b = true] := fun simT ↦ by
    rw [flagExpT_eq']
    exact bodyG_run _ _ _ _ _ _ _ _ fun b ↦ b = true
  rw [eF false, eF true]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun p hp ↦ ?_
  rcases p with ⟨b | ⟨st₂, D, wh⟩, E₀⟩
  · simp [kerG]
  · have hE : E₀.length ≤ Q₀ + (Q₁ + (qo + (Q₂ + 0))) := by
      simpa using length_run_lazy _ (cost_preRunT pre₀ pre₁ pre₂ hqc h₀ h₁ h₂) [] _ hp
    rw [kerG_flagAt, kerG_flagAt]
    have h := V5z.FlagStep.flagStepRev_T good E₀ D.vec (midRunT mid₁ mid₂ st₂ wh) (Q₃ + (qo + Q₄))
      (Q - (Q₀ + (Q₁ + (qo + (Q₂ + 0))))) (Q₀ + (Q₁ + (qo + (Q₂ + 0)))) hE (by omega)
      (cost_midRunT mid₁ mid₂ hqo h₃ h₄ hs st₂ wh)
    rwa [Nat.sub_add_cancel (by omega)] at h

end TSwap

/-! ### `W`'s swap, any environment (`T` simulated around it) -/

section WSwap

open V5z.StepWT.GlueW

variable {σ₀ σ₁ σ₂ σ₃ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
  (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
  (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
  (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))

/-- **A bad opening after the mask**, `W` committed in the world `simX`. -/
def flagRGX (simX : Bool) {σ : Type} (bad : Array K → Commitment → Commitment → Claim → Bool)
    (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (r : Fin wLayout.maskDim → K) : StateT SimState ProbComp Bool := do
  let p ← oneCommit wLayout simX (wLayout.table D r).toArray
  let e ← liftSim (mid p.2)
  match e with
  | .inl _ => pure false
  | .inr (_, c, claim) => pure (bad (wLayout.table D r).toArray p.2 c claim)

theorem flagAt_eqW (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (E₀ : Edges) :
    flagAt wLayout simX good D mid E₀ =
      (liftSim (sampleWords wLayout.maskDim) >>= flagRGX simX (BadOne wLayout good) D mid).run' (E₀, []) := by
  unfold flagAt preOne flagRGX
  refine congrArg (fun x ↦ StateT.run' x (E₀, [])) ?_
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

theorem flagRGX_congr (simX : Bool) {σ : Type} {bad bad' : Array K → Commitment → Commitment → Claim → Bool} {n : ℕ}
    (hb : ∀ t com c claim, claim.point.length ≤ n → bad t com c claim = bad' t com c claim)
    (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (hS : ∀ c, ShortClaims n (mid c)) (E₀ : Edges) :
    (liftSim (sampleWords wLayout.maskDim) >>= flagRGX simX bad D mid).run' (E₀, []) =ᵈ
      (liftSim (sampleWords wLayout.maskDim) >>= flagRGX simX bad' D mid).run' (E₀, []) := by
  simp only [StateT.run'_eq]
  refine EvalDistEq.map_congr _ ?_
  simp only [StateT.run_bind, flagRGX]
  refine EvalDistEq.bind_right _ fun w ↦ EvalDistEq.bind_right _ fun p ↦ ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun v hv ↦ ?_
  rcases v with ⟨e, s'⟩
  rcases e with b | ⟨q, c, claim⟩
  · exact EvalDistEq.rfl
  · dsimp only
    rw [hb _ _ _ _ (hS p.1.2 q c claim (mem_support_liftSim hv))]

theorem flagExpW2_bodyX (good : List E → Prop) (simW : Bool) :
    flagExpW2 good simW true pre₀ pre₁ mid₁ mid₂ =
      (do
        let st₀ ← liftSim pre₀
        let r ← liftSim (sampleWords wLayout.maskDim)
        let e ← liftSim (pre₁ st₀)
        Sum.elim (fun _ ↦ pure false) (fun y ↦ flagRGX simW (BadOpen good) y.2 (midE mid₁ mid₂ y.1) r) e :
          StateT SimState ProbComp Bool).run'
          simS₀ := by
  unfold flagExpW2
  refine congrArg (fun x : StateT SimState ProbComp Bool ↦ x.run' simS₀) ?_
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₁, D⟩
  · rfl
  · simp only [Sum.elim_inr, flagRGX]
    rw [hybPcs_commit_oneW]
    refine bind_congr fun pW ↦ ?_
    simp only [midE, liftSim, simulateQ_bind, bind_assoc]
    refine bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₂, tt⟩
    · simp
    · dsimp only
      rw [hybPcs_commit_oneT, oneCommit_T]
      simp only [simulateQ_bind, bind_assoc, bind_map_left, liftSim]
      refine bind_congr fun pT ↦ bind_congr fun e₂ ↦ ?_
      rcases e₂ with b | ⟨st₃, cW, clW⟩ <;> simp

/-- **`W`'s bad opening in the world `simW, true` is the prefix then `flagAt wLayout simW`**, `W`'s claims short. -/
theorem flagExpW2_eqdX (good : List E → Prop) (simW : Bool) (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) :
    flagExpW2 good simW true pre₀ pre₁ mid₁ mid₂ =ᵈ
      preRunW pre₀ pre₁ >>= fun z ↦
        Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
          (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagAt wLayout simW good y.2 (midE mid₁ mid₂ y.1) z.2) z.1 := by
  rw [flagExpW2_bodyX]
  refine (prefix_swap_elim (S := SimState) (γ := σ₁ × (Fin wLayout.dataDim → K))
    (indep_sampleWords wLayout.maskDim) (liftSim pre₀) (fun st₀ ↦ liftSim (pre₁ st₀)) (fun _ ↦ pure false)
    (fun y r ↦ flagRGX simW (BadOpen good) y.2 (midE mid₁ mid₂ y.1) r) simS₀).trans ?_
  rw [GlueW.run_prefix]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  rcases z with ⟨b | ⟨st₁, D⟩, E₀⟩
  · simp only [Sum.elim_inl, StateT.run'_eq, StateT.run_pure, map_pure]
    exact EvalDistEq.rfl
  · rw [Sum.elim_inr, Sum.elim_inr, flagAt_eqW]
    refine flagRGX_congr (n := wLayout.n) simW (fun t com c claim hl ↦ ?_) D _ (midE_short mid₁ mid₂ hS st₁) E₀
    show (BadOpen good t com c claim) = (BadOpen good t com c claim || decide (wLayout.n < claim.point.length))
    rw [decide_eq_false (Nat.not_lt.2 hl), Bool.or_false]

/-- The flag's kernel at one outcome of the prefix. -/
def elimW (simW : Bool) (good : List E → Prop) (e : Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) (E₀ : Edges) :
    ProbComp Bool :=
  Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
    (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagAt wLayout simW good y.2 (midE mid₁ mid₂ y.1) E₀) e

/-- `flagExpW2`'s verdict in the world `simW, true`, as the prefix then `flagAt wLayout simW`. -/
theorem flagExpW2_pr_eq (good : List E → Prop) (simW : Bool) (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) :
    Pr{let b ← flagExpW2 good simW true pre₀ pre₁ mid₁ mid₂}[b = true] =
      Pr{let b ← preRunW pre₀ pre₁ >>= fun z ↦ elimW mid₁ mid₂ simW good z.1 z.2}[b = true] :=
  flagExpW2_eqdX pre₀ pre₁ mid₁ mid₂ good simW hS fun b ↦ b = true

/-- The swap at one outcome of the prefix. -/
theorem flagExpW2_swap_point [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop)
    {Qp Q₁ Q : ℕ} (hsum : Qp + Q₁ ≤ Q)
    (hmid : ∀ st₁ c, QueryCostAtMost (midE mid₁ mid₂ st₁ c) permutationCallCost Q₁)
    (e : Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) (E₀ : Edges) (hE : E₀.length ≤ Qp) :
    Pr{let b ← elimW mid₁ mid₂ false good e E₀}[b = true] ≤
      Pr{let b ← elimW mid₁ mid₂ true good e E₀}[b = true] + V5z.FlagStep.εFlag wLayout Q := by
  rcases e with b | ⟨st₁, D⟩
  · rw [elimW, elimW, Sum.elim_inl, Sum.elim_inl]
    exact le_self_add
  · rw [elimW, elimW, Sum.elim_inr, Sum.elim_inr]
    have h := V5z.FlagStep.flagStepRev_W good E₀ D (midE mid₁ mid₂ st₁) Q₁ (Q - Qp) Qp hE (by omega) (hmid st₁)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h

/-- **`W`'s swap for any environment** (`T` simulated around it): `W`'s bad opening in the world `false, true` is
at most the world `true, true`'s plus `εFlag wLayout Q`, for a prefix of `Qp` calls and a `midE` of `Q₁`,
`Qp + Q₁ ≤ Q`. -/
theorem flagExpW2_swap [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop)
    (hS : ∀ s c, ShortClaims wLayout.n (mid₂ s c)) {Qp Q₁ Q : ℕ} (hsum : Qp + Q₁ ≤ Q)
    (hpre : QueryCostAtMost (pre₀ >>= pre₁) permutationCallCost Qp)
    (hmid : ∀ st₁ c, QueryCostAtMost (midE mid₁ mid₂ st₁ c) permutationCallCost Q₁) :
    Pr{let b ← flagExpW2 good false true pre₀ pre₁ mid₁ mid₂}[b = true] ≤
      Pr{let b ← flagExpW2 good true true pre₀ pre₁ mid₁ mid₂}[b = true] + V5z.FlagStep.εFlag wLayout Q := by
  rw [flagExpW2_pr_eq pre₀ pre₁ mid₁ mid₂ good false hS, flagExpW2_pr_eq pre₀ pre₁ mid₁ mid₂ good true hS]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun z hz ↦ ?_
  have hE : z.2.length ≤ Qp := by
    simpa using length_run_lazy _ hpre [] _ hz
  exact flagExpW2_swap_point mid₁ mid₂ good hsum hmid z.1 z.2 hE

end WSwap

end

end V5z.StepWT
