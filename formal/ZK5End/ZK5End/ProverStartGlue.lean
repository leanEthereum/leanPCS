-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`): `NoConfStart`'s glue with `T`'s opening's good start (`GoodTH`) carried: the starts where
-- it fails are charged to the run before `T`'s opening (`GoodTHBoundW`).
import ZK5End.ProverIdeal

/-!
# `StepW` from `ProverStartT'` and the good starts' bound

`ProverStartT'` (`ZK5End.ProverStartRest`) bounds `T`'s prover's own edges only from a good start (`GoodTH`: the
claim on `28` coordinates at a good point, `T`'s out-of-domain point outside `GT2`'s degenerate set, the opening's
prefix returning it). So `StartBoundW` is restated with the bad starts' mass added (`StartBoundW'`: over the run
before `T`'s opening, `bodyX … (postA post₁)`), and that mass is **a hypothesis** (`GoodTHBoundW η`):

* **`startBoundW'_of_prover : ProverStartT' δ → StartBoundW' (ρW δ)`**;
* **`noConfBoundW_of_start' : StartBoundW' ρ → Monotone ρ → GoodTHBoundW η → NoConfBoundW qoT (κW ρ + η)`**;
* **`stepW_closed'' : … → StepW fun Q ↦ epsW ε (κW (ρW δ) + η) (4 Q + QrWT) + δT`**, from `C5.WiringCheck5`,
  `AdaptOne wLayout`, `ProverStartT' δ` (`δ` monotone) and `GoodTHBoundW η`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64)
open MerkleHide.KeccakLeaf (keccakChain)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-- **An event bounded off a bad first draw.** -/
theorem prEvent_bind_le_bad {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (P : β → Prop) (B : α → Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx, ¬ B a → Pr{let b ← f a}[P b] ≤ c) :
    Pr{let b ← mx >>= f}[P b] ≤ c + Pr{let a ← mx}[B a] := by
  classical
  rw [prEvent_bind_eq_tsum]
  calc ∑' a, Pr{let x ← mx}[x = a] * Pr{let b ← f a}[P b]
      ≤ ∑' a, Pr{let x ← mx}[x = a] * ((if B a then 1 else 0) + c) := by
        refine ENNReal.tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ support mx
        · gcongr
          by_cases hb : B a
          · simp only [hb, ite_true]
            exact (prEvent_le_one _).trans le_self_add
          · simp only [hb, ite_false, zero_add]
            exact h a ha hb
        · simp [prEvent_eq_zero_of_not_mem_support mx ha]
    _ = Pr{let a ← mx}[B a] + c := by
        rw [PcsQuotient.EndToEnd.tsum_add_const, PcsQuotient.EndToEnd.tsum_ind]
    _ = c + Pr{let a ← mx}[B a] := add_comm _ _

variable {σ₄ : Type}

/-- **`T`'s opening starts well** on the run's outcome before it: on a claim for `T`, `GoodTH` from the state
there. -/
def THGood (w : (Bool ⊕ (TH × σ₄ × Commitment × Claim)) × SimState) : Prop :=
  ∀ a, w.1 = .inr a → GoodTH a.1 a.2.2.1 a.2.2.2 w.2

end

/-- **`StartBoundW` with the bad starts' mass**: the opened leaves' first blocks on the edges' inputs, at most
`Lb` edges, with probability at most `ρ Lb` plus the mass of a bad start of `T`'s opening (`¬ THGood`) in the run
before it. -/
def StartBoundW' (ρ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (simW : Bool) (st₁ : σ₁) (D : Fin wLayout.dataDim → K) (s : SimState) (Lb : ℕ),
    Pr{let z ← (bodyX simW D (midE mid₁ mid₂ st₁) (postPre post₁)).run s}[StartBad z ∧ Good Lb z] ≤
      ρ Lb + Pr{let w ← (bodyX simW D (midE mid₁ mid₂ st₁) (postA post₁)).run s}[¬ THGood w]

/-- **`StartBoundW'` from `T`'s prover's own edges' bound at good starts.** -/
theorem startBoundW'_of_prover {δ : ℕ → ℝ≥0∞} (hP : ProverStartT' δ) : StartBoundW' (ρW δ) := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ simW st₁ D s Lb
  rw [bodyX_postPre post₁, StateT.run_bind]
  refine prEvent_bind_le_bad _ _ _ (fun w ↦ ¬ THGood w) _ fun w _ hgw ↦ ?_
  have hg : THGood w := not_not.1 hgw
  rcases w with ⟨e, s'⟩
  rcases e with b | ⟨th, st₄, cT, clT⟩
  · refine le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun z hz h ↦ ?_) (pr_false_le _ _)
    simp only [kT, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨⟨x, hx, -⟩, -⟩ := h
    simp at hx
  · have hG : GoodTH th cT clT s' := hg _ rfl
    simp only [kT, StateT.run_map, prEvent_map]
    by_cases hs : (s'.1 ++ s'.2).length ≤ Lb
    · calc _ ≤ Pr{let z ← (tOpenRun th cT clT).run s'}[
              (∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ s'.1 ++ s'.2,
                keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1) ∨
              ((z.2.1 ++ z.2.2).length ≤ Lb ∧ ∃ i ∈ revList tLayout (revOpen tLayout th.2.1.toArray (cT, clT) z.1.2),
                ∃ e ∈ z.2.1 ++ z.2.2, e ∉ s'.1 ++ s'.2 ∧
                  keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1)] := by
            refine prEvent_mono_of_support _ _ _ fun z _ h ↦ ?_
            obtain ⟨⟨x, hx, i, hi, e, he, heq⟩, hgz⟩ := h
            have hx' := Sum.inr.inj hx
            subst hx'
            by_cases hes : e ∈ s'.1 ++ s'.2
            · exact Or.inl ⟨i, Finset.mem_range.2 (nLeaves_T ▸ lt_of_mem_revList hi), e, hes, heq⟩
            · exact Or.inr ⟨good_le hgz, i, hi, e, he, hes, heq⟩
        _ ≤ _ + _ := prEvent_or_le _ _ _
        _ ≤ (s'.1 ++ s'.2).length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) + δ Lb :=
            add_le_add (prEvent_tOpen_pre th cT clT s' _) (hP th cT clT s' Lb hG hs)
        _ ≤ ρW δ Lb := by
            unfold ρW
            exact add_mul_le hs _ _
    · exact tOpen_long th cT clT s' Lb hs _ _ fun z h ↦ good_le h.2

/-- **The bad starts' mass**, a hypothesis: in `NoConfBoundW`'s setting, `T`'s opening starts badly (`¬ THGood`)
in the run before it with probability at most `η Q`. -/
def GoodTHBoundW (η : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qoT ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      Pr{let w ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postA post₁)).run (E₀, [])}[¬ THGood w] ≤ η Q

set_option linter.constructorNameAsVariable false in
/-- **`NoConfBoundW` from `StartBoundW'` and the bad starts' bound.** -/
theorem noConfBoundW_of_start' {ρ η : ℕ → ℝ≥0∞} (hS : StartBoundW' ρ) (hρ : Monotone ρ) (hη : GoodTHBoundW η) :
    NoConfBoundW qoT fun Q ↦ κW ρ Q + η Q := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  have hqc : ∀ tt, QCR (tCommitM tt) qoT := fun tt ↦
    (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _))
  have hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qoT := fun tree t c cl hv ↦
    (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)
  have hI := inv_bodyX post₁ hqc hqo mid₁ mid₂ h₂ h₃ h₄ hs₂ hs₄ simW y.1 y.2
  unfold Inv at hI
  have hI2 := hI (E₀, [])
  set Lb := Qp + (E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
    (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT))) + 4 * 2 ^ height wLayout.n with hLb
  have hcap : ∀ i ∈ Finset.range (2 ^ height tLayout.n), ∀ k : Fin 4,
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, [])}[CapBad i k z ∧ Good Lb z] ≤
        Lb * (2 * c64 ^ 8) := fun i hi k ↦
    capBad_le post₁ mid₁ mid₂ simW y.1 y.2 (E₀, []) _ rfl (Finset.mem_range.1 hi) k Lb
  have hstart := (hS mid₁ mid₂ post₁ simW y.1 y.2 (E₀, []) Lb).trans
    (add_le_add le_rfl (hη mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀))
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, []) = R at hI2 hcap hstart ⊢
  have hGood : ∀ z ∈ support R, Good Lb z := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hI2 z hz
    simp only [List.length_nil, zero_add] at h1 h2
    simp only [Good, List.length_append]
    rw [hLb]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n + (Q₂ + (qoT + Q₃)) +
      (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qoT)) = A at h1 ⊢
    generalize 4 * 2 ^ height wLayout.n = B at h2 ⊢
    omega
  have hLbQ : Lb ≤ Q + cW := by
    rw [hLb, cW]
    generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = a at *
    generalize V5zCore.PlainZkTable.qpo wLayout.n = b at *
    generalize 4 * 2 ^ height wLayout.n = c at *
    generalize 4 * 2 ^ height tLayout.n = d at *
    generalize qoT = e at *
    omega
  calc Pr{let z ← R}[ConfT z]
      ≤ Pr{let z ← R}[(StartBad z ∧ Good Lb z) ∨
          ∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k z ∧ Good Lb z] :=
        prEvent_mono_of_support _ _ _ fun z hz h ↦ by
          rcases conf_cases z h with h | ⟨i, hi, k, hk⟩
          · exact Or.inl ⟨h, hGood z hz⟩
          · exact Or.inr ⟨i, hi, k, hk, hGood z hz⟩
    _ ≤ Pr{let z ← R}[StartBad z ∧ Good Lb z] +
          Pr{let z ← R}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ k : Fin 4, CapBad i k z ∧ Good Lb z] :=
        prEvent_or_le _ _ _
    _ ≤ (ρ Lb + η Q) + ∑ _i ∈ Finset.range (2 ^ height tLayout.n), ∑ _k : Fin 4, (Lb : ℝ≥0∞) * (2 * c64 ^ 8) := by
        refine add_le_add hstart ((prEvent_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun i hi ↦
          (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hcap i hi k)))
    _ = ρ Lb + (Lb : ℝ≥0∞) * ((2 ^ height tLayout.n : ℕ) * (4 * (2 * c64 ^ 8))) + η Q := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
    _ ≤ κW ρ Q + η Q := by
        unfold κW
        gcongr
        exact hρ hLbQ

/-- **`StepW` from `C5.WiringCheck5`, `AdaptOne wLayout`, `T`'s prover's own edges' bound at good starts and the
bad starts' bound.** -/
theorem stepW_closed'' (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre)
    {δ : ℕ → ℝ≥0∞} (hP : ProverStartT' δ) (hδ : Monotone δ) {η : ℕ → ℝ≥0∞} (hη : GoodTHBoundW η) :
    StepW fun Q ↦ epsW ε (fun Q ↦ κW (ρW δ) Q + η Q) (4 * Q + QrWT) + δT :=
  stepW_of_noConf hW hA (noConfBoundW_of_start' (startBoundW'_of_prover hP) (ρW_mono hδ) hη)

/-- **`StepW` from the rest's two bounds** (`RestCostT`, `RestIdealT`) and the bad starts' bound. -/
theorem stepW_of_rest (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre)
    {δc δi : ℕ → ℝ≥0∞} (hc : RestCostT δc) (hi : RestIdealT δi) (hδc : Monotone δc) (hδi : Monotone δi)
    {η : ℕ → ℝ≥0∞} (hη : GoodTHBoundW η) :
    StepW fun Q ↦ epsW ε (fun Q ↦ κW (ρW (δP fun Lb ↦ δi Lb + δc Lb)) Q + η Q) (4 * Q + QrWT) + δT :=
  stepW_closed'' hW hA (proverStartT_of_ideal hc hi)
    (δP_mono fun a b hab ↦ add_le_add (hδi hab) (hδc hab)) hη

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.stepW_closed''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_closed''

/-- info: 'V5z.StepWT.GlueW.stepW_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_of_rest
