-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the bad openings behind a pre-proof phase, bounded (`FlagTPre goodT`, `FlagW2Pre goodW`), from the
-- commitment swaps (`ZK5End.PreFlagW`), the world `true, true` as the hybrid's phase (`ZK5End.PreFlagH1`), the flag
-- there at non-degenerate challenges (`ZK5End.PreFlagH`) and the phase's bound (`ZK5End.PrePhase`).
import ZK5End.PreFlagH1
import ZK5End.PreFlagW

/-!
# The bad openings behind a pre-proof phase

* **`phaseFlag_le`**: from any state, the hybrid's phase then the flag (`phaseFlag`) is raised with probability at
  most that of the phase's output not being `GoodF … alphaBad (badS alphaBad)` (`flagFinH_false`).
* **`flagWF_true_le`**: `flagWF goodW goodT true A D` is raised with probability at most
  `εH Qpre = εRevealBad + 2 · εPhF alphaBad (5 · 2^23 + 12) Qpre` (`hybPhaseBad_pre`, mixed over the pre-proof
  phase's run).
* **`flagTPre_goodT`**, **`flagW2Pre_goodW`**: `FlagTPre goodT δTP`, `FlagW2Pre goodW δWP` with
  `δTP Qpre Q = εH Qpre + εFlag tLayout (3 Q + QrTWT + Qpre) + εFlag wLayout (2 Q + QrWTT + Qpre)`,
  `δWP Qpre Q = εH Qpre + εFlag wLayout (2 Q + QrWTT + Qpre)`, given `WiringCheck5`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open PcsQuotient5.C5 (alphaBad badS)
open PcsQuotient.EndToEnd (StateIndep RProg)
open PcsQuotient.EndToEnd.RProg (liftAns semL)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

/-- A bind is raised at most as often as its first part lands where the continuation can be raised. -/
theorem prEvent_bind_le_of_imp {α : Type} (X : ProbComp α) (k : α → ProbComp Bool) (P : α → Prop)
    (h : ∀ a ∈ support X, ¬ P a → ∀ b ∈ support (k a), b = false) :
    Pr{let b ← X >>= k}[b = true] ≤ Pr{let a ← X}[P a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support X
  · by_cases hP : P a
    · rw [if_pos hP]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [if_neg hP]
      have : Pr{let b ← k a}[b = true] = 0 :=
        prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hbt ↦ by rw [h a ha hP b hb] at hbt; cases hbt
      rw [this, mul_zero]
  · rw [prEvent_eq_zero_of_not_mem_support X ha, zero_mul]
    exact zero_le

/-- `pure` answers are `liftAns`, at any types. -/
theorem pure_eq_liftAns {σ Q R : Type} (g : Q → R) :
    (fun q ↦ (pure (g q) : StateT σ ProbComp R)) = liftAns (fun q ↦ (pure (g q) : ProbComp R)) := by
  funext q s
  simp only [liftAns, map_pure]
  rfl

/-- The run's outcome without its log is in the run's support, at any program (so that the kernel never meets the
concrete one). -/
theorem interp_mem_of_semL {σ Q R α : Type} (f : Q → StateT σ ProbComp R) (ν : Q → ProbComp R)
    (hf : f = liftAns ν) (P : RProg σ Q R α) (s : σ) (y : α × σ × List (Q × R))
    (hy : y ∈ support (semL ν P s [])) : (y.1, y.2.1) ∈ support ((RProg.interp f P).run s) := by
  subst hf
  rw [PcsQuotient.EndToEnd.RProg.interp_liftAns_run _ _ _ [], support_map]
  exact ⟨y, hy, rfl⟩

/-- A property of the run's outcome that holds on the whole support of the interpreted run holds on the outcome
of the run without its log, at any program. -/
theorem semL_outcome_of_interp {σ Q R α : Type} (f : Q → StateT σ ProbComp R) (ν : Q → ProbComp R)
    (hf : f = liftAns ν) (P : RProg σ Q R α) (s : σ) (T : α × σ → Prop)
    (hT : ∀ z ∈ support ((RProg.interp f P).run s), T z) :
    ∀ y ∈ support (semL ν P s []), T (y.1, y.2.1) :=
  fun y hy ↦ hT _ (interp_mem_of_semL f ν hf P s y hy)

/-- The parts of `GoodF` that the flag's lemma reads, at any parameters (so that the kernel never unfolds the
concrete ones). -/
theorem goodF_parts {GW GT : List E → Prop} {Aα : Finset E} {S : E → Finset E} {stmt : Statement} {o : PhaseOut5}
    (h : GoodF GW GT Aα S stmt o) :
    o.α ∉ Aα ∧ ∀ r ∈ o.rest, r.2.2.1 ∉ S o.α ∧ r.2.2.1 ∉ Set.range (algebraMap K E) :=
  ⟨h.2.1, fun r hr ↦ ⟨h.2.2 r hr, (h.1.2 r hr).2⟩⟩

/-- **The hybrid's phase, then the flag**, from any state: at most the phase's mass off `GoodF`. -/
theorem phaseFlag_le (hW : C5.WiringCheck5) {stmt : Statement} {w : Secret} (hrel : Relation stmt w)
    (s : SimState) :
    Pr{let b ← (phaseFlag goodW goodT stmt w).run' s}[b = true] ≤
      Pr{let y ← (coinsDist5 >>= fun c ↦ semL (fun q ↦ pure (revG5 stmt w c q)) (phaseProg5 circuit5 stmt) s [])}[
        ¬ GoodF MaskUniform.GW MaskUniform.GT alphaBad (badS alphaBad) stmt y.1] := by
  unfold phaseFlag
  rw [StateT.run'_eq, StateT.run_bind, indep_sampleCoins5, bind_map_left, map_bind,
    prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun c ↦ mul_le_mul' le_rfl ?_
  have hans : (fun q ↦ (pure (revG5 stmt w c q) : StateT SimState ProbComp E)) =
      liftAns fun q ↦ pure (revG5 stmt w c q) := by
    funext q s
    simp only [liftAns, map_pure]
    rfl
  rw [StateT.run_bind, map_bind]
  dsimp only
  refine (prEvent_bind_le_of_imp _ _
    (fun a : PhaseOut5 × SimState ↦ ¬ GoodF MaskUniform.GW MaskUniform.GT alphaBad (badS alphaBad) stmt a.1)
    ?_).trans (le_of_eq ?_)
  · intro a ha hg b hb
    have hgood : GoodF MaskUniform.GW MaskUniform.GT alphaBad (badS alphaBad) stmt a.1 := not_not.1 hg
    rw [← StateT.run'_eq] at hb
    exact flagFinH_false hW hrel c s a ha (goodF_parts hgood).1 (goodF_parts hgood).2 b hb
  · rw [hans, PcsQuotient.EndToEnd.RProg.interp_liftAns_run _ _ _ [], prEvent_map]

/-- The pre-proof phase's bound on the world `true, true`'s flag. -/
noncomputable def εH (Qpre : ℕ) : ℝ≥0∞ := εRevealBad + 2 * εPhF alphaBad (5 * 2 ^ 23 + 12) Qpre

/-- **The flag of the world `true, true` behind a pre-proof phase of at most `Qpre` calls.** -/
theorem flagWF_true_le (hW : C5.WiringCheck5) (A : PreAdv5 σ) (D : σ → Distinguisher5) {Qpre : ℕ}
    (hA : QCR A Qpre) : Pr{let b ← flagWF goodW goodT true A D}[b = true] ≤ εH Qpre := by
  rw [flagWF_eq, StateT.run'_eq, StateT.run_bind, map_bind, prEvent_bind_eq_tsum]
  calc _ ≤ ∑' p, Pr{let q ← (liftSim A).run simS₀}[q = p] * εH Qpre := by
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        by_cases hp : p ∈ support ((liftSim A).run simS₀)
        · refine mul_le_mul' le_rfl ?_
          obtain ⟨hl, h2⟩ := GlueW.liftSim_len A Qpre hA simS₀ p hp
          have hs : p.2 = (p.2.1, []) := Prod.ext rfl h2
          have hl' : p.2.1.length ≤ Qpre := by simpa [simS₀] using hl
          show Pr{let b ← (bodyWF goodW goodT true D p.1).run' p.2}[b = true] ≤ _
          by_cases hR : Relation p.1.2.1 p.1.2.2
          · refine (bodyWF_le goodW goodT D p.1 hR p.2).trans ((phaseFlag_le hW hR p.2).trans ?_)
            rw [hs]
            exact hybPhaseBad_pre alphaBad (badS alphaBad) (fun a ↦ PcsQuotient5.C5.card_badS_le a) hR p.2.1 hl'
          · unfold bodyWF preWP₁
            simp only [hR, ↓reduceIte, liftSim, simulateQ_pure, pure_bind]
            exact (prT_bind_le _ _ (c := 0) (fun _ s ↦ prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s)
              p.2).trans zero_le
        · rw [prEvent_eq_zero_of_not_mem_support _ hp, zero_mul, zero_mul]
    _ = εH Qpre := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **`T`'s bad opening's bound behind a pre-proof phase.** -/
noncomputable def δTP (Qpre Q : ℕ) : ℝ≥0∞ :=
  εH Qpre + V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre)

/-- **`W`'s bad opening's bound behind a pre-proof phase.** -/
noncomputable def δWP (Qpre Q : ℕ) : ℝ≥0∞ := εH Qpre + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre)

/-- **`FlagTPre goodT δTP`**, given `WiringCheck5`. -/
theorem flagTPre_goodT (hW : C5.WiringCheck5) : FlagTPre goodT δTP := by
  intro σ A D Qpre Q hA hD
  refine (flagTPre_le' A D hA hD).trans ?_
  unfold δTP
  gcongr
  exact flagWF_true_le hW A D hA

/-- **`FlagW2Pre goodW δWP`**, given `WiringCheck5`. -/
theorem flagW2Pre_goodW (hW : C5.WiringCheck5) : FlagW2Pre goodW δWP := by
  intro σ A D Qpre Q hA hD
  refine (flagWPre_le' A D hA hD).trans ?_
  unfold δWP
  gcongr
  exact flagWF_true_le hW A D hA

end

end V5z.StepWT
