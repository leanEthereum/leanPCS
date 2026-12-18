-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `StepReveal` behind a pre-proof phase, after `ZK5End.StepReveal` (`hyb5_eq`, `ideal5_eq`,
-- `stepReveal_of`, generalized from the empty state to the pre-proof phase's edges).
import ZK5End.PrePhase
import ZK5End.PreDefs
import ZK5End.AdaptGlueW
import ZK5End.AssembleBound

/-!
# `StepRevealPre`

Both `hyb5Pre true true A D` and `idealExperiment5Pre simS₀ simulator5 progOracle A D` are the pre-proof phase's run
(from the empty state, against the simulator's oracle: its final state is `(E₀, [])`, `|E₀| ≤ Qpre`, no
programmed edge, `GlueW.liftSim_len`) mixed with the one-proof experiments from that state (`hyb5Pre_eq`,
`ideal5Pre_eq`). From any `(E₀, [])` the two are within `εRevealBad + εPh Qpre` (`stepReveal_at`, `stepReveal_of`
from `(E₀, [])`: `hyb5_eq_at`, `ideal5_eq_at`, the phase's bound `phaseGood5Pre`), so

**`stepRevealPre : StepRevealPre (fun Qpre _ ↦ εRevealPre Qpre)`**,
`εRevealPre Qpre = εRevealBad + (3 · 2^-128 + 3 · 2^-128 + 2^-128 + εfsPre Qpre)`, and
**`εRevealPre_le`**: `εRevealPre Qpre ≤ 2^-125 + (Qpre + 2^24) · 2^-184`.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (RProg StateIndep coinsOf eDist prEvent_eDist_ne_zero)
open PcsQuotient.EndToEnd.RProg
open scoped ENNReal

noncomputable section

/-! ### The one-proof experiments from any state -/

/-- **The hybrid's run** (both tables simulated) on a statement, a witness and a distinguisher. -/
def hybBody (stmt : Statement) (w : Secret) (D : Distinguisher5) : StateT SimState ProbComp Bool := do
  let coins ← liftSim sampleCoins5
  let proof ← proveWithPcs5 simPerm (hybPcs true true) nonceFuel circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins)
  simulateQ progOracle (D proof)

/-- **The ideal run**: `simulator5`, then the distinguisher. -/
def idealBody (stmt : Statement) (D : Distinguisher5) : StateT SimState ProbComp Bool :=
  simulator5 stmt >>= fun p ↦ simulateQ progOracle (D p)

theorem hyb5_eq_at (stmt : Statement) (w : Secret) (D : Distinguisher5) (s : SimState) :
    (hybBody stmt w D).run' s =
      (fun o ↦ o.1) <$> (coinsDist5 >>= fun coins ↦
        semL (fun q ↦ pure (revG5 stmt w coins q)) (fullProg5 circuit5 stmt D) s []) := by
  unfold hybBody
  rw [StateT.run'_eq, StateT.run_bind, indep_sampleCoins5, bind_map_left, map_bind, map_bind]
  refine congrArg _ (funext fun coins ↦ ?_)
  rw [hybrid_prove_eq circuit5 cellVars_circuit5]
  have hans : (fun q ↦ (pure (revAns5 circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins) q) :
      StateT SimState ProbComp E)) = liftAns fun q ↦ pure (revG5 stmt w coins q) := by
    funext q s
    simp only [liftAns, revG5, map_pure]
    rfl
  rw [hans, ← interp_fullProg5, interp_liftAns_run _ _ _ [], Functor.map_map]

theorem ideal5_eq_at (stmt : Statement) (D : Distinguisher5) (s : SimState) :
    (idealBody stmt D).run' s = (fun o ↦ o.1) <$> semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) s [] := by
  show Prod.fst <$> (simulator5Of circuit5 stmt >>= fun p ↦ simulateQ progOracle (D p)).run s = _
  rw [simulator5_eq, ← interp_fullProg5, uniAns5_eq, interp_liftAns_run _ _ _ [], Functor.map_map]

/-- **`stepReveal_of` from any state `s`**: the hybrid and the ideal run from `s` are within `δ + ε`, given
`RevealMass5 δ Good` and the simulator's phase from `s` leaving `Good` with probability at most `ε`. -/
theorem stepReveal_at {δ ε : ℝ≥0∞} {Good : Statement → PhaseOut5 → Prop} (hm : RevealMass5 δ Good)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (D : Distinguisher5) (s : SimState)
    (hp : Pr{let o ← (RProg.interp uniAns5 (phaseProg5 circuit5 stmt)).run' s}[¬ Good stmt o] ≤ ε) :
    Within ((hybBody stmt w D).run' s) ((idealBody stmt D).run' s) (δ + ε) := by
  classical
  obtain ⟨t1, t2⟩ := trace_le_approx (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) (fullProg5 circuit5 stmt D) s
    weight_ne_zero5 (fun o ↦ o.1 = true)
  have hsf : ∑' o, Pr{let y ← semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) s []}[y = o] *
      shortfall (fun _ ↦ eDist) coinsDist5 (revG5 stmt w) o.2.2 ≤ δ + ε := by
    rw [fullProg5, PcsQuotient.EndToEnd.tsum_semL_step_ret]
    exact shortfall_phase_le hm hrel s hp
  have hhyb : Pr{let b ← (hybBody stmt w D).run' s}[b = true] =
      Pr{let y ← (coinsDist5 >>= fun c ↦ semL (fun q ↦ pure (revG5 stmt w c q)) (fullProg5 circuit5 stmt D)
        s [])}[y.1 = true] := by
    rw [hyb5_eq_at, prEvent_map]
  have hid : Pr{let b ← (idealBody stmt D).run' s}[b = true] =
      Pr{let y ← semL (fun _ ↦ eDist) (fullProg5 circuit5 stmt D) s []}[y.1 = true] := by
    rw [ideal5_eq_at, prEvent_map]
  refine ⟨?_, ?_⟩
  · rw [hhyb, hid]
    exact t1.trans (by gcongr)
  · rw [hhyb, hid]
    exact t2.trans (by gcongr)

/-! ### The pre-proof phase's mixture -/

/-- **A mixture of pointwise close experiments** is close. -/
theorem within_mix {α : Type} (M : ProbComp α) {X Y : α → ProbComp Bool} {ε : ℝ≥0∞}
    (h : ∀ x ∈ support M, Within (X x) (Y x) ε) : Within (M >>= X) (M >>= Y) ε := by
  have hb := StepWT.Within.bind_of_support M (F := fun _ ↦ (pure false : ProbComp Bool)) (ε := ε)
    fun x hx ↦ StepWT.Within.mono (h x hx) le_self_add
  refine StepWT.Within.mono hb (le_of_eq ?_)
  have h0 : Pr{let b ← M >>= fun _ ↦ (pure false : ProbComp Bool)}[b = true] = 0 := by
    refine (prEvent_eq_zero_iff _ _).2 fun b hb h ↦ ?_
    rw [mem_support_bind_iff] at hb
    obtain ⟨_, _, hb⟩ := hb
    simp only [support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact absurd h (by decide)
  rw [h0, add_zero]

open Classical in
theorem hyb5Pre_eq {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    hyb5Pre true true A D = (simulateQ progOracle A).run simS₀ >>= fun p ↦
      if Relation p.1.2.1 p.1.2.2 then (hybBody p.1.2.1 p.1.2.2 (D p.1.1)).run' p.2 else pure false := by
  unfold hyb5Pre liftSim
  rw [StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  split_ifs
  · rfl
  · simp

open Classical in
theorem ideal5Pre_eq {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    idealExperiment5Pre simS₀ simulator5 progOracle A D = (simulateQ progOracle A).run simS₀ >>= fun p ↦
      if Relation p.1.2.1 p.1.2.2 then (idealBody p.1.2.1 (D p.1.1)).run' p.2 else pure false := by
  unfold idealExperiment5Pre
  rw [StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  split_ifs
  · rfl
  · simp

/-- **The revealed scalars' step's bound behind `Qpre` calls**: `εRevealBad + (3 · 2^-128 + 3 · 2^-128 + 2^-128 +
εfsPre Qpre)`. -/
noncomputable def εRevealPre (Qpre : ℕ) : ℝ≥0∞ :=
  εRevealBad + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsPre Qpre)

/-- **`StepReveal` behind a pre-proof phase**, with no hypothesis: with both tables simulated, the hybrid is within
`εRevealPre Qpre` of the simulator for every pre-proof phase of at most `Qpre` calls and every post-proof phase. -/
theorem stepRevealPre : StepRevealPre (fun Qpre _ ↦ εRevealPre Qpre) := by
  intro σ A D Qpre Q hA _
  show Within (hyb5Pre true true A D) (idealExperiment5Pre simS₀ simulator5 progOracle A D) (εRevealPre Qpre)
  rw [hyb5Pre_eq, ideal5Pre_eq]
  refine within_mix _ fun p hp ↦ ?_
  obtain ⟨hl, h2⟩ := StepWT.GlueW.liftSim_len A Qpre hA simS₀ p hp
  have hs : p.2 = (p.2.1, []) := Prod.ext rfl h2
  have hl' : p.2.1.length ≤ Qpre := by simpa [simS₀] using hl
  split_ifs with hrel
  · rw [hs]
    exact stepReveal_at (MaskUniform.revealMass5_good Values.valuesClose_closed) hrel (D p.1.1) _
      (phaseGood5Pre MaskUniform.prEvent_not_GW5 MaskUniform.prEvent_not_GT5 _ _ hl')
  · exact StepWT.Within.refl_add _ _

/-! ### In numbers -/

/-- `εRevealBad ≤ 2^-128` (`|K|^11 / |K|^315,689`). -/
theorem εRevealBad_le_pre : εRevealBad ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [V5z.εRevealBad, padRows_eq, ← pow_mul, ← pow_mul, div_eq_mul_inv, V5z.Assemble.inv_two_pow,
    V5z.Assemble.inv_two_pow, show 64 * 315689 = (128 + 20203264) + 64 * 11 by norm_num,
    V5z.Assemble.two_pow_mul_hw']
  exact V5z.Assemble.hw_le (by norm_num)

theorem eight_mul_inv_two_pow : (8 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ = ((2 : ℝ≥0∞) ^ 125)⁻¹ := by
  rw [V5z.Assemble.inv_two_pow, V5z.Assemble.inv_two_pow, ← V5z.Assemble.two_pow_mul_hw' 125 3]
  norm_num

/-- **`εRevealPre` in closed form**: `εRevealPre Qpre ≤ 2^-125 + (Qpre + 2^24) · 2^-184`. -/
theorem εRevealPre_le (Qpre : ℕ) :
    εRevealPre Qpre ≤ ((2 : ℝ≥0∞) ^ 125)⁻¹ + ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
  unfold εRevealPre
  calc _ ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 184)⁻¹) := by
        gcongr
        · exact εRevealBad_le_pre
        · exact εfsPre_le Qpre
    _ = 8 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by ring
    _ = _ := by rw [eight_mul_inv_two_pow]

end

/-! ### Axioms -/

/-- info: 'V5z.stepRevealPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepRevealPre

/-- info: 'V5z.εRevealPre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms εRevealPre_le

end V5z
