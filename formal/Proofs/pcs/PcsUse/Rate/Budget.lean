-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws).
module

public import PcsUse.Rate.Fresh
public import PcsUse.Budget

/-!
# Fresh rate answers, on a budget

`freshRate_le` bounds each first rate answer's bad set by one `b`. Here the bad set of a message may grow with the
rate evaluations before it, as long as a potential on their messages pays for it: a first answer's bad set of at most
`w H m` rate blocks, the potential `D` of the messages after it, is at most the potential before plus `κ`; any other
message added raises the potential by at most `κ`.

**`freshRate_budget_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, from `D [] = 0`, a message gets its
first rate answer in its bad set with probability at most `Q · κ / 2^1088 + Q² / 2^508`. Its parts are the digests'
(`PcsUse.Budget`): `PcsUse.prEvent_simRun_budget_le`, and `stepRateBad_budget`, the step of `StepRateBad` by
`PcsUse.step_budget` over `2^1088` (the rate evaluations' messages are the evaluations', `keys_simRateEvals`).
-/

@[expose] public section

open Security

open scoped ENNReal

namespace PcsUse.Rate

open LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm
open Spec.Verifier.Compile
open PcsUse (SimSt SpSt SpQuery SimLog Hfs simRun SimInv evalPotential)

/-- The rate evaluations' messages are the evaluations'. -/
theorem keys_simRateEvals (σ : SimSt) : (simRateEvals σ).map Prod.fst = (PcsUse.simEvals σ).map Prod.fst := by
  rw [simEvals_eq_map, List.map_map]
  rfl

open Classical in
/-- **A step brings a message its first rate answer in its bad set with probability at most some `ε`, whose sum
with the potential after the step is at most the potential before plus `κ / 2^1088`** (`PcsUse.step_budget`). -/
theorem stepRateBad_budget (Bad : RateBadSet) (w : RateEvals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {a // Bad H m a} ≤ w H m)
    (hfresh : ∀ (H : RateEvals) m, m ∉ H.map Prod.fst →
      w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache) (hc : pcsKit.CacheInv σ c) :
    ∃ ε, ε ≠ ∞ ∧ ε ≤ evalPotential (2 ^ 1088) D σ + (κ : ℝ≥0∞) / 2 ^ 1088 ∧
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        StepRateBad Bad σ (q, v.1.1)] ≤ ε ∧
      ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c),
        ε + evalPotential (2 ^ 1088) D v.1.2 ≤ evalPotential (2 ^ 1088) D σ + (κ : ℝ≥0∞) / 2 ^ 1088 := by
  refine PcsUse.step_budget (by simp) (StepRateBad Bad) (w (simRateEvals σ)) D κ q σ c
    (fun m hm ↦ by rw [← keys_simRateEvals] at hm ⊢; exact hfresh _ m hm) hany
    (fun x s β m hq hx hch hm hans ↦ ?_) fun hP ↦ prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ ?_
  · -- the message's first answer: fresh
    subst hq
    have hcm := PcsUse.cache_none_of_simAnswers hc hans
    refine (prEvent_mono _ (fun v : (SpSt × SimSt) × Hfs.QueryCache ↦
      StepRateBad Bad σ (.forward x, v.1.1)) (fun v ↦ Bad (simRateEvals σ) m v.1.1.1)
      fun v hv ↦ ?_).trans ?_
    · obtain ⟨x', s', β', m', hq, -, hch', hm', -, hbad⟩ := stepRateBad_imp hv
      cases hq
      rw [hch] at hch'
      cases hch'
      rw [hm] at hm'
      cases hm'
      exact hbad
    simp only [Common.simulator2, StateT.run_mk, hx, hch]
    rw [simulateQ_bind, StateT.run_bind, Common.rootedAnswer2_run_some _ hm,
      Common.roStep_of_none hcm]
    simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    simp only [prEvent_norm]
    change Pr{let u ← $ᵗ Common.DigestBytes320; let ec ← $ᵗ (Common.KRest320 × Common.KCap)}[
      Bad (simRateEvals σ) m (u, ec.1)] ≤ _
    exact prEvent_rate_le _ (hb _ m)
  · obtain ⟨x, s, β, m, hq, hx, hch, hm, hn, -⟩ := stepRateBad_imp hv
    exact hP ⟨x, s, β, m, hq, hx, hch, hm, (simRates_eq_none_iff σ m).mp hn⟩

/-! ## The game -/

open Classical in
/-- **The simulated run of an adversary of at most `Q` queries brings a first rate answer in its bad set with
probability at most `Q · κ / 2^1088`**, on the budget of `stepRateBad_budget` from `D [] = 0`. -/
theorem prEvent_simRun_freshRateBad_budget_le (Bad : RateBadSet) (w : RateEvals → Bytes → ℕ)
    (D : List Bytes → ℕ) (κ : ℕ) (hb : ∀ H m, Fintype.card {a // Bad H m a} ≤ w H m) (hD0 : D [] = 0)
    (hfresh : ∀ (H : RateEvals) m, m ∉ H.map Prod.fst →
      w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    {Q : ℕ} {α : Type} {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        FreshRateBad Bad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * ((κ : ℝ≥0∞) / 2 ^ 1088) := by
  have h := PcsUse.prEvent_simRun_budget_le (StepRateBad Bad) (evalPotential (2 ^ 1088) D)
    (fun q s hs ↦ stepRateBad_budget Bad w D κ hb hfresh hany q s.1.1 s.2 hs.2.1) A Q hA
    ((Common.SimState.init pcsKit.iv, []), ∅)
    ⟨rfl, fun m d hd ↦ by simp at hd, PcsUse.simPaths_init, PcsUse.length_simPaths_init.le⟩
  rw [evalPotential, PcsUse.simEvals_init, List.map_nil, hD0, Nat.cast_zero, ENNReal.zero_div, zero_add] at h
  exact (prEvent_mono_of_support _ _ _ fun _ _ h ↦
    let ⟨t, _, ht, hbad⟩ := freshRateBad_imp h; ⟨t, Nat.zero_le _, ht, hbad⟩).trans h

open Classical in
/-- **Fresh rate answers on a budget, in the random-permutation model.** A recorded game of at most `Q` calls of `π`,
`π⁻¹`: at some query of its transcript a message `m` gets its first rate answer in its bad set `Bad H m` of at most
`w H m` rate blocks, `H` the rate evaluations before it, with probability at most `Q · κ / 2^1088 + Q² / 2^508`, when
a potential `D` of the rate evaluations' messages, `0` at none, pays for each first answer's bad set with at most `κ`
(`hfresh`) and rises by at most `κ` when a message is added again (`hany`). -/
theorem freshRate_budget_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : RateBadSet) (w : RateEvals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {a // Bad H m a} ≤ w H m) (hD0 : D [] = 0)
    (hfresh : ∀ (H : RateEvals) m, m ∉ H.map Prod.fst →
      w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshRateBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * κ / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  PcsUse.Pr_recorded_le_of_simRun G hG (FreshRateBad Bad) 1088 fun _ hA ↦
    prEvent_simRun_freshRateBad_budget_le Bad w D κ hb hD0 hfresh hany hA

end PcsUse.Rate

end
