-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Rate.Fresh

/-!
# Fresh rate answers, on a budget

`freshRate_le` bounds each first rate answer's bad set by one `b`. Here the bad set of a message may grow with the
rate evaluations before it, as long as a potential on their messages pays for it: a first answer's bad set of at most
`w H m` rate blocks, the potential `D` of the messages after it, is at most the potential before plus `κ`; any other
message added raises the potential by at most `κ`.

**`freshRate_budget_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, from `D [] = 0`, a message gets its
first rate answer in its bad set with probability at most `Q · κ / 2^1088 + Q² / 2^508`. Its parts:

* `prEvent_simRun_budget_le`: `PcsUse.prEvent_simRun_step_le` with a potential `Φ` on the simulator's states: a step's
  event bound and the potential after it at most the potential before plus `κ` give `Φ s + Q · κ`;
* `stepRateBad_budget`: the step of `StepRateBad` with the potential `ratePotential D`;
* `prEvent_detRun_le_of_simRun`, `Pr_recorded_le_of_simRun`: the layers of `freshRate_le`, for any event of the
  simulator's log.
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace Pi1.Sound.Rate

open LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.LeanIsa LeanPcs.Protocol
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile
open PcsUse (SimSt SpSt SpQuery SimLog Hfs simRun SimInv simInv_step exists_step_after log_prefix_simRun
  simRun_query_bind add_mul_pred_eq)

/-! ## The run, on a budget -/

open Classical in
/-- **The run brings a step event with probability at most `Φ s + Q · κ`**, for an adversary of at most `Q` queries,
from a state `s` with the invariant, when one simulated step from a state with the invariant has the event with
probability at most some finite `ε` whose sum with the potential after the step is at most `Φ` before plus `κ`. -/
theorem prEvent_simRun_budget_le (Step : SimSt → SpQuery × SpSt → Prop) (Φ : SimSt → ℝ≥0∞) {κ : ℝ≥0∞}
    (hone : ∀ (q : SpQuery) (s : (SimSt × SimLog) × Hfs.QueryCache), SimInv s →
      ∃ ε, ε ≠ ∞ ∧ ε ≤ Φ s.1.1 + κ ∧
        Pr{let v ← (simulateQ Hfs.romImpl
          ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run s.1.1)).run s.2}[Step s.1.1 (q, v.1.1)] ≤ ε ∧
        ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run s.1.1)).run
          s.2), ε + Φ v.1.2 ≤ Φ s.1.1 + κ)
    {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        Step (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤ Φ s.1.1 + Q * κ := by
  induction A using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ⟨t, ht, h, _⟩ ↦ ?_)
      zero_le
    simp only [simRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact absurd h (by simp; omega)
  | query_bind q k ih =>
    intro Q hA s hs
    rw [isTotalQueryBound_query_bind_iff] at hA
    obtain ⟨hQ, hk⟩ := hA
    obtain ⟨ε, hfin, hεle, hstep, hnext⟩ := hone (mapQ pcsKit.state q) s hs
    rw [simRun_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun v ↦ Step s.1.1 (mapQ pcsKit.state q, v.1.1)) _
      (ε := (Φ s.1.1 + κ - ε) + ((Q - 1 : ℕ) : ℝ≥0∞) * κ) fun v hv hnot ↦ ?_).trans ?_
    · have hs' := simInv_step hs _ hv
      refine (prEvent_mono_of_support _ _ _ fun w hw hbad ↦ ?_).trans
        ((ih _ (Q - 1) (hk _) _ hs').trans
          (add_le_add (ENNReal.le_sub_of_add_le_left hfin (hnext v hv)) le_rfl))
      obtain ⟨t, ht, h, hbad⟩ := exists_step_after _ hs.1 hnot
        (by obtain ⟨L, hL⟩ := log_prefix_simRun _ _ w hw; exact ⟨L, by rw [← hL]; simp⟩) hbad
      exact ⟨t, by simpa using ht, h, hbad⟩
    · calc _ ≤ ε + ((Φ s.1.1 + κ - ε) + ((Q - 1 : ℕ) : ℝ≥0∞) * κ) := add_le_add hstep le_rfl
        _ = Φ s.1.1 + (κ + ((Q - 1 : ℕ) : ℝ≥0∞) * κ) := by
          rw [← add_assoc, add_tsub_cancel_of_le hεle, add_assoc]
        _ = _ := by rw [add_mul_pred_eq hQ]

/-! ## A step's rate evaluations -/

/-- A step completing a rooted path whose blocks pad no message adds no rate evaluation. -/
theorem simRateEvals_replayStep_none {σ : SimSt} {x s y : SpSt}
    {β : List (Common.DigestBytes320 × Common.KRest320)}
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = none) :
    simRateEvals (Common.replayStep σ (.forward x, y)) = simRateEvals σ := by
  rw [PcsUse.replayStep_forward_rooted y hx hch]
  simp only [simRateEvals, List.filterMap_cons, hm, Option.map_none]

/-- **A step completing a rooted path of a message adds the message with the rate block of its answer.** -/
theorem simRateEvals_replayStep_some {σ : SimSt} {x s y : SpSt}
    {β : List (Common.DigestBytes320 × Common.KRest320)} {m : Bytes}
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m) :
    simRateEvals (Common.replayStep σ (.forward x, y)) = (m, y.1) :: simRateEvals σ := by
  rw [PcsUse.replayStep_forward_rooted y hx hch]
  simp only [simRateEvals, List.filterMap_cons, hm, Option.map_some]

/-- A message with no rate answer is not among the rate evaluations' messages. -/
theorem not_mem_keys_of_simRates_eq_none {σ : SimSt} {m : Bytes} (h : simRates σ m = none) :
    m ∉ (simRateEvals σ).map Prod.fst := by
  simp only [simRates, lookupEval, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at h
  simp only [List.mem_map, not_exists, not_and]
  exact fun e he hm ↦ h e he hm

/-- A message with a rate answer is among the rate evaluations' messages. -/
theorem mem_keys_of_simRates_ne_none {σ : SimSt} {m : Bytes} (h : simRates σ m ≠ none) :
    m ∈ (simRateEvals σ).map Prod.fst := by
  by_contra hm
  simp only [List.mem_map, not_exists, not_and] at hm
  refine h ?_
  simp only [simRates, lookupEval, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  exact fun e he he' ↦ hm e he he'

/-- **A step that brings no message its first rate answer keeps the rate evaluations' messages, or adds one of
them again.** -/
theorem keys_replayStep_of_not_fresh {σ : SimSt} {q : SpQuery} (y : SpSt)
    (hP : ¬∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simRates σ m = none) :
    (simRateEvals (Common.replayStep σ (q, y))).map Prod.fst = (simRateEvals σ).map Prod.fst ∨
      ∃ m ∈ (simRateEvals σ).map Prod.fst,
        (simRateEvals (Common.replayStep σ (q, y))).map Prod.fst = m :: (simRateEvals σ).map Prod.fst := by
  have hsame : ∀ σ' : SimSt, σ'.chains = σ.chains → simRateEvals σ' = simRateEvals σ := fun σ' h ↦ by
    unfold simRateEvals
    rw [h]
  cases q with
  | inverse y' => exact .inl (by rw [hsame _ (PcsUse.replayStep_inverse_chains σ y' y)])
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact .inl (by rw [hsame _ (PcsUse.replayStep_forward_unrooted y hx hch)])
      · rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
        · exact .inl (by rw [simRateEvals_replayStep_none hx hch hm])
        · refine .inr ⟨m, mem_keys_of_simRates_ne_none fun hn ↦ hP ⟨x, s, β, m, rfl, hx, hch, hm, hn⟩, ?_⟩
          rw [simRateEvals_replayStep_some hx hch hm, List.map_cons]
    · exact .inl (by rw [PcsUse.replayStep_forward_some y hx])

/-! ## A step, on a budget -/

/-- **The rate potential**: `D` of the rate evaluations' messages, over `2^1088`. -/
noncomputable def ratePotential (D : List Bytes → ℕ) (σ : SimSt) : ℝ≥0∞ :=
  (D ((simRateEvals σ).map Prod.fst) : ℝ≥0∞) / 2 ^ 1088

/-- The initial state has no rate evaluation. -/
theorem simRateEvals_init : simRateEvals (Common.SimState.init pcsKit.iv) = [] := by
  rw [← List.length_eq_zero_iff, length_simRateEvals]
  exact PcsUse.length_simPaths_init

/-- `a + b ≤ c + d` in `ℕ`, read over `2^1088`. -/
theorem div_add_div_le {a b c d : ℕ} (h : a + b ≤ c + d) :
    (a : ℝ≥0∞) / 2 ^ 1088 + b / 2 ^ 1088 ≤ c / 2 ^ 1088 + d / 2 ^ 1088 := by
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

/-- `a ≤ c + d` in `ℕ`, read over `2^1088`. -/
theorem div_le_div_add {a c d : ℕ} (h : a ≤ c + d) :
    (a : ℝ≥0∞) / 2 ^ 1088 ≤ c / 2 ^ 1088 + d / 2 ^ 1088 := by
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

open Classical in
/-- **A step brings a message its first rate answer in its bad set with probability at most some `ε`, whose sum
with the rate potential after the step is at most the potential before plus `κ / 2^1088`**: `ε = w H m / 2^1088` at
a query completing the path of a message `m` with no answer, `0` otherwise. -/
theorem stepRateBad_budget (Bad : RateBadSet) (w : RateEvals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {a // Bad H m a} ≤ w H m)
    (hfresh : ∀ (H : RateEvals) m, m ∉ H.map Prod.fst →
      w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache) (hc : pcsKit.CacheInv σ c) :
    ∃ ε, ε ≠ ∞ ∧ ε ≤ ratePotential D σ + (κ : ℝ≥0∞) / 2 ^ 1088 ∧
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        StepRateBad Bad σ (q, v.1.1)] ≤ ε ∧
      ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c),
        ε + ratePotential D v.1.2 ≤ ratePotential D σ + (κ : ℝ≥0∞) / 2 ^ 1088 := by
  have hrep : ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
      σ)).run c), v.1.2 = Common.replayStep σ (q, v.1.1) := fun v hv ↦
    Common.simulator2_step_replay pcsKit.pad q σ (Common.fst_mem_support_of_mem_support_rom hv)
  by_cases hP : ∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simRates σ m = none
  · -- the message's first answer: fresh, paid by the potential
    obtain ⟨x, s, β, m, rfl, hx, hch, hm, hans⟩ := hP
    have hkey := not_mem_keys_of_simRates_eq_none hans
    have hpay := hfresh _ m hkey
    refine ⟨(w (simRateEvals σ) m : ℝ≥0∞) / 2 ^ 1088, ENNReal.div_ne_top (by simp) (by simp), ?_, ?_,
      fun v hv ↦ ?_⟩
    · exact div_le_div_add (by omega)
    · have hcm := PcsUse.cache_none_of_simAnswers hc ((simRates_eq_none_iff σ m).mp hans)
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
    · rw [ratePotential, ratePotential, hrep v hv, simRateEvals_replayStep_some hx hch hm, List.map_cons]
      exact div_add_div_le hpay
  · -- no first answer: the event is empty, and the potential rises by at most `κ / 2^1088`
    refine ⟨0, ENNReal.zero_ne_top, zero_le, le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ ?_),
      fun v hv ↦ ?_⟩
    · obtain ⟨x, s, β, m, hq, hx, hch, hm, hn, -⟩ := stepRateBad_imp hv
      exact hP ⟨x, s, β, m, hq, hx, hch, hm, hn⟩
    · rw [zero_add, ratePotential, ratePotential, hrep v hv]
      have hle : D ((simRateEvals (Common.replayStep σ (q, v.1.1))).map Prod.fst) ≤
          D ((simRateEvals σ).map Prod.fst) + κ := by
        rcases keys_replayStep_of_not_fresh v.1.1 hP with h | ⟨m, hm, h⟩
        · rw [h]
          omega
        · rw [h]
          exact hany _ m hm
      exact div_le_div_add hle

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
  have h := prEvent_simRun_budget_le (StepRateBad Bad) (ratePotential D)
    (fun q s hs ↦ stepRateBad_budget Bad w D κ hb hfresh hany q s.1.1 s.2 hs.2.1) A Q hA
    ((Common.SimState.init pcsKit.iv, []), ∅)
    ⟨rfl, fun m d hd ↦ by simp at hd, PcsUse.simPaths_init, PcsUse.length_simPaths_init.le⟩
  rw [ratePotential, simRateEvals_init, List.map_nil, hD0, Nat.cast_zero, ENNReal.zero_div, zero_add] at h
  exact (prEvent_mono_of_support _ _ _ fun _ _ h ↦
    let ⟨t, _, ht, hbad⟩ := freshRateBad_imp h; ⟨t, Nat.zero_le _, ht, hbad⟩).trans h

open Classical in
/-- **An event of the simulator's log, for a deterministic adversary**: bounded by `β` on the simulated run of every
adversary of at most `Q` queries, it has probability at most `β + rpmError Q` on the adversary's logged run, in the
random-permutation model (the layers of `prEvent_detRun_freshRateBad_le`). -/
theorem prEvent_detRun_le_of_simRun (P : PermutationTranscript → Prop) {β : ℝ≥0∞} {Q : ℕ} {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} (hA : A.IsTotalQueryBound Q)
    (h : Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[P (w.2.1.2.map pcsKit.entryOf)] ≤ β) :
    Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[P p.2.2] ≤ β + rpmError Q := by
  have hA' : ((simulateQ recordPerm A).run []).IsTotalQueryBound Q := by
    have h := isTotalQueryBound_recordPerm (fun a ↦ (pure a : OracleComp PermSpec α)) A [] Q
      (by simpa using hA)
    rw [← isTotalQueryBound_map_iff _ Prod.fst]
    simpa [map_eq_bind_pure_comp] using h
  have e : pcsDetRun ((simulateQ recordPerm A).run []) PcsUse.noPost =
      (fun p ↦ ((p.1, p.2.2), ())) <$> (simulateQ loggedPermDet A).run ([], []) := by
    rw [pcsDetRun, loggedPermDet_recordPerm A [] []]
    simp [PcsUse.noPost]
  have h1 : Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[P p.2.2] =
      Pr{let z ← pcsDetRun ((simulateQ recordPerm A).run []) PcsUse.noPost}[P z.1.2] := by
    rw [e, prEvent_map]
  have h2 := pcsKit.detRun_le_romGame pcsKit_laws ((simulateQ recordPerm A).run []) PcsUse.noPost
    (fun _ ↦ trivial) hA' (fun _ ↦ Common.isWeightBound_pure _ _ 0) (fun z ↦ P z.1.2)
  rw [PcsUse.romGame_recordPerm, prEvent_map, ← pcsDetRun_eq, Nat.add_zero] at h2
  rw [h1]
  exact h2.trans (add_le_add h le_rfl)

open Classical in
/-- **An event of the simulator's log, in a recorded game**: bounded by `Q · b / 2^1088` on the simulated run of
every adversary of at most `Q` queries, it holds of a recorded game's transcript of at most `Q` calls with
probability at most `Q · b / 2^1088 + Q² / 2^508` (the layers of `freshRate_le`). -/
theorem Pr_recorded_le_of_simRun {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) (P : PermutationTranscript → Prop) {b : ℕ}
    (h : ∀ A : OracleComp (Common.permutationOracleSpec KeccakState) α, A.IsTotalQueryBound Q →
      Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[P (w.2.1.2.map pcsKit.entryOf)] ≤
        Q * ((b : ℝ≥0∞) / 2 ^ 1088)) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ P (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ofReal_freshRateBound]
  have h1 : Rpm.toOracleComp (Security.Frame.recorded G) =
      (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
        (simulateQ Common.loggedOracles (Rpm.toOracleComp G)).run [] :=
    toOracleComp_run_interp_recordQuery G [] [] rfl
  have hl := congrArg (fun X ↦ Pr{let w ← X}[P w.2.2]) (logged_run (Rpm.toOracleComp G) [] [])
  simp only [prEvent_map, permutationQueriesVcv_nil] at hl
  rw [h1, Common.runWithRandomPermutation_map, prEvent_map, Common.runWithRandomPermutation,
    StateT.run'_eq, prEvent_map]
  simp only [commitQueries_transcriptOfVcv]
  rw [hl]
  obtain ⟨A, hA, hle⟩ := exists_det_rpm (fun p ↦ pure p) (fun y ↦ P y.2.2)
    ((Rpm.queryCostAtMost_permutationCallCost_iff G Q).1 hG)
  simp only [bind_pure] at hle
  exact hle.trans (prEvent_detRun_le_of_simRun P hA (h A hA))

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
  Pr_recorded_le_of_simRun G hG (FreshRateBad Bad) fun _ hA ↦
    prEvent_simRun_freshRateBad_budget_le Bad w D κ hb hD0 hfresh hany hA

end Pi1.Sound.Rate

end
