-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Shared with π1's rate answers
-- (`Pi1/Sound/Rate/Budget.lean`: `prEvent_simRun_budget_le`, `step_budget`).
module

public import PcsUse.Fs

/-!
# Fresh answers, on a budget

`PcsUse.fresh_le` bounds each first answer's bad set by one `b`. Here the bad set of a message may grow with the
evaluations before it, as long as a potential on their messages pays for it: a first answer's bad set of at most
`w H m` digests, the potential `D` of the messages after it, is at most the potential before plus `κ`; any message
added again raises the potential by at most `κ`.

**`fresh_budget_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, from `D [] = 0`, a message gets its
first answer in its bad set, or an answer changes, with probability at most `Q · κ / 2^320 + Q² / 2^508`. Its parts:
`prEvent_simRun_budget_le` (`prEvent_simRun_step_le` with a potential `Φ` on the simulator's states) and
`stepBad_budget` (the step of `StepBad` with the potential `evalPotential (2^320) D`, by `step_budget`: a step's event
and potential for answers in a space of any size `N`, π1's rate blocks too).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs Spec.LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.LeanIsa LeanPcs.Protocol
open LeanPcs.Protocol.Compile Spec.Verifier.Compile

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

/-! ## A step's evaluations -/

/-- A step completing a rooted path whose blocks pad no message adds no evaluation. -/
theorem keys_replayStep_none {σ : SimSt} {x s y : SpSt} {β : List (Common.DigestBytes320 × Common.KRest320)}
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = none) :
    (simEvals (Common.replayStep σ (.forward x, y))).map Prod.fst = (simEvals σ).map Prod.fst := by
  rw [replayStep_forward_rooted y hx hch]
  simp only [simEvals, Common.simPaths, List.filterMap_cons, hm, Option.map_none]

/-- **A step completing a rooted path of a message adds the message.** -/
theorem keys_replayStep_some {σ : SimSt} {x s y : SpSt} {β : List (Common.DigestBytes320 × Common.KRest320)}
    {m : Bytes} (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m) :
    (simEvals (Common.replayStep σ (.forward x, y))).map Prod.fst = m :: (simEvals σ).map Prod.fst := by
  rw [replayStep_forward_rooted y hx hch]
  simp only [simEvals, Common.simPaths, List.filterMap_cons, hm, Option.map_some, List.map_cons, List.map_map]

/-- A message with no answer is not among the evaluations' messages. -/
theorem not_mem_keys_of_simAnswers_eq_none {σ : SimSt} {m : Bytes} (h : simAnswers σ m = none) :
    m ∉ (simEvals σ).map Prod.fst := by
  simp only [simAnswers, lookupEval, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at h
  simp only [List.mem_map, not_exists, not_and]
  exact fun e he hm ↦ h e he hm

/-- A message with an answer is among the evaluations' messages. -/
theorem mem_keys_of_simAnswers_ne_none {σ : SimSt} {m : Bytes} (h : simAnswers σ m ≠ none) :
    m ∈ (simEvals σ).map Prod.fst := by
  by_contra hm
  simp only [List.mem_map, not_exists, not_and] at hm
  refine h ?_
  simp only [simAnswers, lookupEval, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  exact fun e he he' ↦ hm e he he'

/-- **A step that brings no message its first answer keeps the evaluations' messages, or adds one of them
again.** -/
theorem keys_replayStep_of_not_fresh {σ : SimSt} {q : SpQuery} (y : SpSt)
    (hP : ¬∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simAnswers σ m = none) :
    (simEvals (Common.replayStep σ (q, y))).map Prod.fst = (simEvals σ).map Prod.fst ∨
      ∃ m ∈ (simEvals σ).map Prod.fst,
        (simEvals (Common.replayStep σ (q, y))).map Prod.fst = m :: (simEvals σ).map Prod.fst := by
  have hsame : ∀ σ' : SimSt, σ'.chains = σ.chains → simEvals σ' = simEvals σ := fun σ' h ↦ by
    unfold simEvals Common.simPaths
    rw [h]
  cases q with
  | inverse y' => exact .inl (by rw [hsame _ (replayStep_inverse_chains σ y' y)])
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact .inl (by rw [hsame _ (replayStep_forward_unrooted y hx hch)])
      · rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
        · exact .inl (keys_replayStep_none hx hch hm)
        · exact .inr ⟨m, mem_keys_of_simAnswers_ne_none fun hn ↦ hP ⟨x, s, β, m, rfl, hx, hch, hm, hn⟩,
            keys_replayStep_some hx hch hm⟩
    · exact .inl (by rw [replayStep_forward_some y hx])

/-! ## A step, on a budget -/

/-- **The potential**: `D` of the evaluations' messages, over `N`. -/
noncomputable def evalPotential (N : ℝ≥0∞) (D : List Bytes → ℕ) (σ : SimSt) : ℝ≥0∞ :=
  (D ((simEvals σ).map Prod.fst) : ℝ≥0∞) / N

/-- The initial state has no evaluation. -/
theorem simEvals_init : simEvals (Common.SimState.init pcsKit.iv) = [] := by
  rw [← List.length_eq_zero_iff, simEvals, List.length_map]
  exact length_simPaths_init

/-- `a + b ≤ c + d` in `ℕ`, read over `N`. -/
theorem div_add_div_le' {N : ℝ≥0∞} {a b c d : ℕ} (h : a + b ≤ c + d) :
    (a : ℝ≥0∞) / N + b / N ≤ c / N + d / N := by
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

/-- `a ≤ c + d` in `ℕ`, read over `N`. -/
theorem div_le_div_add' {N : ℝ≥0∞} {a c d : ℕ} (h : a ≤ c + d) : (a : ℝ≥0∞) / N ≤ c / N + d / N := by
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

open Classical in
/-- **A step brings its event with probability at most some `ε`, whose sum with the potential after the step is at
most the potential before plus `κ / N`**, for answers in a space of `N` (`2^320` digests, π1's `2^1088` rate blocks):
`ε = w m / N` at a query completing the path of a message `m` with no answer, where the event has probability at most
that (`hpr`) and the potential pays for it (`hfresh`), `0` otherwise, where the event has probability `0` (`hzero`).
-/
theorem step_budget {N : ℝ≥0∞} (hN : N ≠ 0) (Step : SimSt → SpQuery × SpSt → Prop) (w : Bytes → ℕ)
    (D : List Bytes → ℕ) (κ : ℕ) (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache)
    (hfresh : ∀ m, m ∉ (simEvals σ).map Prod.fst →
      w m + D (m :: (simEvals σ).map Prod.fst) ≤ D ((simEvals σ).map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    (hpr : ∀ x s β m, q = .forward x → Common.forwardLookup σ.edges x = none →
      Common.chainOf σ.chains x = some (s, β) → pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m →
      simAnswers σ m = none →
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        Step σ (q, v.1.1)] ≤ (w m : ℝ≥0∞) / N)
    (hzero : (¬ ∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simAnswers σ m = none) →
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        Step σ (q, v.1.1)] = 0) :
    ∃ ε, ε ≠ ∞ ∧ ε ≤ evalPotential N D σ + (κ : ℝ≥0∞) / N ∧
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        Step σ (q, v.1.1)] ≤ ε ∧
      ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c),
        ε + evalPotential N D v.1.2 ≤ evalPotential N D σ + (κ : ℝ≥0∞) / N := by
  have hrep : ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
      σ)).run c), v.1.2 = Common.replayStep σ (q, v.1.1) := fun v hv ↦
    Common.simulator2_step_replay pcsKit.pad q σ (Common.fst_mem_support_of_mem_support_rom hv)
  by_cases hP : ∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simAnswers σ m = none
  · -- the message's first answer: fresh, paid by the potential
    obtain ⟨x, s, β, m, rfl, hx, hch, hm, hans⟩ := hP
    have hpay := hfresh m (not_mem_keys_of_simAnswers_eq_none hans)
    refine ⟨(w m : ℝ≥0∞) / N, ENNReal.div_ne_top (by simp) hN, div_le_div_add' (by omega),
      hpr x s β m rfl hx hch hm hans, fun v hv ↦ ?_⟩
    rw [evalPotential, evalPotential, hrep v hv, keys_replayStep_some hx hch hm]
    exact div_add_div_le' hpay
  · -- no first answer: the event's probability is `0`, and the potential rises by at most `κ / N`
    refine ⟨0, ENNReal.zero_ne_top, zero_le, le_of_eq (hzero hP), fun v hv ↦ ?_⟩
    rw [zero_add, evalPotential, evalPotential, hrep v hv]
    have hle : D ((simEvals (Common.replayStep σ (q, v.1.1))).map Prod.fst) ≤ D ((simEvals σ).map Prod.fst) + κ := by
      rcases keys_replayStep_of_not_fresh v.1.1 hP with h | ⟨m, hm, h⟩
      · rw [h]
        omega
      · rw [h]
        exact hany _ m hm
    exact div_le_div_add' hle

open Classical in
/-- **A step brings a message its first answer in its bad set, or changes an answer, with probability at most some
`ε`, whose sum with the potential after the step is at most the potential before plus `κ / 2^320`**
(`step_budget`). -/
theorem stepBad_budget (Bad : BadSet) (w : Evals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {d // Bad H m d} ≤ w H m)
    (hfresh : ∀ (H : Evals) m, m ∉ H.map Prod.fst → w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    (q : SpQuery) (σ : SimSt) (c : Hfs.QueryCache) (hc : pcsKit.CacheInv σ c) (hg : Good σ c) :
    ∃ ε, ε ≠ ∞ ∧ ε ≤ evalPotential (2 ^ 320) D σ + (κ : ℝ≥0∞) / 2 ^ 320 ∧
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        StepBad Bad σ (q, v.1.1)] ≤ ε ∧
      ∀ v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c),
        ε + evalPotential (2 ^ 320) D v.1.2 ≤ evalPotential (2 ^ 320) D σ + (κ : ℝ≥0∞) / 2 ^ 320 := by
  refine step_budget (by simp) (StepBad Bad) (w (simEvals σ)) D κ q σ c (hfresh _) hany
    (fun x s β m hq hx hch hm hans ↦ ?_) fun hP ↦ ?_
  · -- `prEvent_stepBad_fresh_le` at the one message the step answers
    subst hq
    have hcm := cache_none_of_simAnswers hc hans
    simp only [Common.simulator2, StateT.run_mk, hx, hch]
    rw [simulateQ_bind, StateT.run_bind, Common.rootedAnswer2_run_some _ hm,
      Common.roStep_of_none hcm]
    simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    refine (prEvent_bind_le_prEvent_of_support _ _
      (fun u ↦ Bad (simEvals σ) m (pcsKit.digest.symm u)) _ fun u _ hu ↦ ?_).trans
      (prEvent_digest_bad_le Bad _ m (hb _ m))
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun v hv hbad ↦ hu ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨ec, -, rfl⟩ := hv
    obtain ⟨x', s', β', m', hq, -, hch', hm', hcase⟩ := stepBad_imp hbad
    cases hq
    rw [hch] at hch'
    cases hch'
    rw [hm] at hm'
    cases hm'
    rcases hcase with ⟨-, hbad'⟩ | ⟨d₀, hd₀, -⟩
    · exact hbad'
    · rw [hans] at hd₀
      cases hd₀
  · by_cases hc' : ∃ x s β m d₀, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
        Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
        simAnswers σ m = some d₀
    · obtain ⟨x, s, β, m, d₀, rfl, hx, hch, hm, hans⟩ := hc'
      exact prEvent_stepBad_cached_eq_zero Bad σ c hg hx hch hm hans
    · refine prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ ?_
      obtain ⟨x, s, β, m, hq, hx, hch, hm, hcase⟩ := stepBad_imp hv
      rcases hans : simAnswers σ m with _ | d₀
      · exact hP ⟨x, s, β, m, hq, hx, hch, hm, hans⟩
      · exact hc' ⟨x, s, β, m, d₀, hq, hx, hch, hm, hans⟩

/-! ## The game -/

open Classical in
/-- **The simulated run of an adversary of at most `Q` queries brings a first answer in its bad set, or a changed
answer, with probability at most `Q · κ / 2^320`**, on the budget of `stepBad_budget` from `D [] = 0`. -/
theorem prEvent_simRun_freshBad_budget_le (Bad : BadSet) (w : Evals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {d // Bad H m d} ≤ w H m) (hD0 : D [] = 0)
    (hfresh : ∀ (H : Evals) m, m ∉ H.map Prod.fst → w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ)
    {Q : ℕ} {α : Type} {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        FreshBad Bad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * ((κ : ℝ≥0∞) / 2 ^ 320) := by
  have h := prEvent_simRun_budget_le (StepBad Bad) (evalPotential (2 ^ 320) D)
    (fun q s hs ↦ stepBad_budget Bad w D κ hb hfresh hany q s.1.1 s.2 hs.2.1 hs.2.2.1) A Q hA
    ((Common.SimState.init pcsKit.iv, []), ∅)
    ⟨rfl, fun m d hd ↦ by simp at hd, simPaths_init, length_simPaths_init.le⟩
  rw [evalPotential, simEvals_init, List.map_nil, hD0, Nat.cast_zero, ENNReal.zero_div, zero_add] at h
  exact (prEvent_mono_of_support _ _ _ fun _ _ h ↦
    let ⟨t, _, ht, hbad⟩ := freshBad_imp h; ⟨t, Nat.zero_le _, ht, hbad⟩).trans h

open Classical in
/-- **Fresh answers on a budget, in the random-permutation model.** A recorded game of at most `Q` calls of `π`,
`π⁻¹`: at some query of its transcript a message `m` gets its first answer in its bad set `Bad H m` of at most
`w H m` digests, `H` the evaluations before it, or an answer changes, with probability at most
`Q · κ / 2^320 + Q² / 2^508`, when a potential `D` of the evaluations' messages, `0` at none, pays for each first
answer's bad set with at most `κ` (`hfresh`) and rises by at most `κ` when a message is added again (`hany`). -/
theorem fresh_budget_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : BadSet) (w : Evals → Bytes → ℕ) (D : List Bytes → ℕ) (κ : ℕ)
    (hb : ∀ H m, Fintype.card {d // Bad H m d} ≤ w H m) (hD0 : D [] = 0)
    (hfresh : ∀ (H : Evals) m, m ∉ H.map Prod.fst → w H m + D (m :: H.map Prod.fst) ≤ D (H.map Prod.fst) + κ)
    (hany : ∀ (ks : List Bytes) m, m ∈ ks → D (m :: ks) ≤ D ks + κ) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * κ / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  Pr_recorded_le_of_simRun G hG (FreshBad Bad) 320 fun _ hA ↦
    prEvent_simRun_freshBad_budget_le Bad w D κ hb hD0 hfresh hany hA

end PcsUse

end
