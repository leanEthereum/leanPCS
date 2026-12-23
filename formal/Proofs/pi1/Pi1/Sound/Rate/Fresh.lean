-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from `Proofs/pcs/PcsUse/Fs.lean`
-- (`StepBad`, `prEvent_stepBad_le`, `prEvent_simRun_le`, `freshBad_imp`, `prEvent_detRun_freshBad_le`, `fresh_le`),
-- with the whole rate of a path's end in place of its 320-bit digest.
module

public import Pi1.Sound.Rate.Unique

/-!
# Fresh rate answers

A message gets its first rate answer at some query of a transcript; in the random-permutation model the answer is
then fresh as a whole: the two-oracle simulator answers the query completing the message's path with the random
oracle's digest of the message, which no one asked before, and uniform bits for the rest of the state
(`Common.rootedAnswer2`). So whatever was known before, the rate answer falls in a set of at most `b` rate blocks
with probability at most `b / 2^1088`.

**`freshRate_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, a message gets its first rate answer in a
bad set `Bad H m` of at most `b` rate blocks, `H` the rate evaluations before it and `m` its message, with
probability at most `Q · b / 2^1088 + Q² / 2^508`. Unlike `PcsUse.fresh_le`, no event of a changed answer is
needed: a rate answer is never changed (`rateAnswersOf_take_le`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Pi1.Sound.Rate

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs
open PcsUse (SimSt SpSt SpQuery SimLog Hfs simRun SimInv)

/-- **A bad set of rate answers**, of the rate evaluations before and the message. -/
abbrev RateBadSet : Type := RateEvals → Bytes → RateAns → Prop

/-- **A new rate answer in the bad set**: at some query of the transcript, a message with no rate answer before
gets the answer `a`, in the bad set `Bad H m a` of the rate evaluations before it and the message. -/
def FreshRateBad (Bad : RateBadSet) (T : PermutationTranscript) : Prop :=
  ∃ t < T.length, ∃ m a, rateAnswersOf (T.take (t + 1)) m = some a ∧ rateAnswersOf (T.take t) m = none ∧
    Bad (rateEvals (T.take t)) m a

/-- **A step brings a message its first rate answer, in the bad set.** -/
def StepRateBad (Bad : RateBadSet) (σ : SimSt) (e : SpQuery × SpSt) : Prop :=
  ∃ m a, simRates (Common.replayStep σ e) m = some a ∧ simRates σ m = none ∧ Bad (simRateEvals σ) m a

theorem simRates_of_chains {σ σ' : SimSt} (h : σ'.chains = σ.chains) : simRates σ' = simRates σ := by
  unfold simRates simRateEvals
  rw [h]

/-- **Only a fresh forward query that completes a rooted path of a message with no answer brings a rate answer**:
the rate block of the query's answer. -/
theorem stepRateBad_imp {Bad : RateBadSet} {σ : SimSt} {q : SpQuery} {y : SpSt}
    (h : StepRateBad Bad σ (q, y)) :
    ∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧ pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      simRates σ m = none ∧ Bad (simRateEvals σ) m y.1 := by
  obtain ⟨m, a, hsome, hnone, hbad⟩ := h
  have hkeep : (Common.replayStep σ (q, y)).chains = σ.chains → False := fun hc ↦ by
    rw [simRates_of_chains hc, hnone] at hsome
    cases hsome
  cases q with
  | inverse y' => exact (hkeep (PcsUse.replayStep_inverse_chains σ y' y)).elim
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact (hkeep (PcsUse.replayStep_forward_unrooted y hx hch)).elim
      · rw [PcsUse.replayStep_forward_rooted y hx hch] at hsome
        simp only [simRates, simRateEvals, List.filterMap_cons] at hsome
        rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m'
        · rw [hm] at hsome
          simp only [Option.map_none] at hsome
          change simRates σ m = some a at hsome
          rw [hnone] at hsome
          cases hsome
        · rw [hm] at hsome
          simp only [Option.map_some, lookupEval, List.find?_cons] at hsome
          by_cases hmm : m' = m
          · subst hmm
            simp only [decide_true, Option.map_some, Option.some.injEq] at hsome
            subst hsome
            exact ⟨x, s, β, m', rfl, hx, hch, hm, hnone, hbad⟩
          · simp only [hmm, decide_false] at hsome
            change simRates σ m = some a at hsome
            rw [hnone] at hsome
            cases hsome
    · exact (hkeep (by rw [PcsUse.replayStep_forward_some y hx])).elim

/-- There are `2^768` rests of 96 bytes. -/
theorem card_kRest320 : Fintype.card Common.KRest320 = 2 ^ 768 := by
  rw [Common.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

/-- There are `2^1088` rate blocks. -/
theorem card_rateAns : Fintype.card RateAns = 2 ^ 1088 := by
  rw [Fintype.card_prod, PcsUse.card_digestBytes320, card_kRest320, ← pow_add]

open Classical in
/-- **A uniform digest and uniform rest and capacity fall in a set of at most `b` rate blocks with probability at
most `b / 2^1088`.** -/
theorem prEvent_rate_le (P : RateAns → Prop) {b : ℕ} (hb : Fintype.card {a // P a} ≤ b) :
    Pr{let u ← $ᵗ Common.DigestBytes320; let ec ← $ᵗ (Common.KRest320 × Common.KCap)}[P (u, ec.1)] ≤
      (b : ℝ≥0∞) / 2 ^ 1088 := by
  have hbij : Function.Bijective (Function.uncurry fun (u : Common.DigestBytes320)
      (ec : Common.KRest320 × Common.KCap) ↦ ((u, ec.1), ec.2)) :=
    (Equiv.prodAssoc Common.DigestBytes320 Common.KRest320 Common.KCap).symm.bijective
  have h := SampleableType.prEvent_uniformSample_pair_of_bijective hbij (fun z ↦ P z.1)
  simp only at h
  rw [h, SampleableType.prEvent_uniformSample_fst, SampleableType.prEvent_uniformSample, card_rateAns]
  have hcard : (Finset.univ.filter P).card ≤ b := by
    rw [← Fintype.card_subtype]
    exact hb
  exact ENNReal.div_le_div (by exact_mod_cast hcard) (le_of_eq (by rw [Nat.cast_pow, Nat.cast_ofNat]))

open Classical in
/-- **A step brings a message its first rate answer in the bad set with probability at most `b / 2^1088`**, from a
state whose cache holds exactly its paths' answers. -/
theorem prEvent_stepRateBad_le (Bad : RateBadSet) {b : ℕ} (q : SpQuery) (σ : SimSt)
    (hb : ∀ m, Fintype.card {a // Bad (simRateEvals σ) m a} ≤ b) (c : Hfs.QueryCache)
    (hc : pcsKit.CacheInv σ c) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        StepRateBad Bad σ (q, v.1.1)] ≤ (b : ℝ≥0∞) / 2 ^ 1088 := by
  have hzero : (∀ x s β m, q = .forward x → Common.forwardLookup σ.edges x = none →
      Common.chainOf σ.chains x = some (s, β) →
      pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m → simRates σ m = none → False) →
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
        σ)).run c}[StepRateBad Bad σ (q, v.1.1)] ≤ (b : ℝ≥0∞) / 2 ^ 1088 := fun hP ↦
    le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ by
      obtain ⟨x, s, β, m, hq, hx, hch, hm, hn, -⟩ := stepRateBad_imp hv
      exact hP x s β m hq hx hch hm hn) zero_le
  rcases q with x | y
  · rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · refine hzero fun x' s' β' m' hq hx' hch' _ _ ↦ ?_
        cases hq
        rw [hch] at hch'
        cases hch'
      · rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
        · refine hzero fun x' s' β' m' hq _ hch' hm' _ ↦ ?_
          cases hq
          rw [hch] at hch'
          cases hch'
          rw [hm] at hm'
          cases hm'
        · rcases hans : simRates σ m with _ | a₀
          · -- the message's first answer: fresh
            have hcm := PcsUse.cache_none_of_simAnswers hc ((simRates_eq_none_iff σ m).mp hans)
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
            exact prEvent_rate_le _ (hb m)
          · -- the message had an answer: no first answer
            refine hzero fun x' s' β' m' hq _ hch' hm' hn ↦ ?_
            cases hq
            rw [hch] at hch'
            cases hch'
            rw [hm] at hm'
            cases hm'
            rw [hans] at hn
            cases hn
    · refine hzero fun x' _ _ _ hq hx' _ _ _ ↦ ?_
      cases hq
      rw [hx] at hx'
      cases hx'
  · exact hzero fun _ _ _ _ hq _ _ _ _ ↦ by cases hq

/-- The simulator's rate evaluations are as many as its paths. -/
theorem length_simRateEvals (σ : SimSt) :
    (simRateEvals σ).length = (Common.simPaths pcsKit.pad σ).length := by
  have h := congrArg List.length (simEvals_eq_map σ)
  simp only [PcsUse.simEvals, List.length_map] at h
  exact h.symm

open Classical in
/-- **The run brings a first rate answer in the bad set with probability at most `Q · b / 2^1088`**, for an
adversary of at most `Q` queries, from a state with the invariant. -/
theorem prEvent_simRun_rate_le (Bad : RateBadSet) {b N : ℕ}
    (hb : ∀ L m, L.length < N → Fintype.card {a // Bad L m a} ≤ b) {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s → s.1.2.length + Q ≤ N →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        StepRateBad Bad (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤
        Q * ((b : ℝ≥0∞) / 2 ^ 1088) := by
  induction A using OracleComp.inductionOn with
  | pure a =>
    intro Q _ s _ _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ⟨t, ht, h, _⟩ ↦ ?_)
      zero_le
    simp only [simRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact absurd h (by simp; omega)
  | query_bind q k ih =>
    intro Q hA s hs hN
    rw [isTotalQueryBound_query_bind_iff] at hA
    obtain ⟨hQ, hk⟩ := hA
    rw [PcsUse.simRun_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun v ↦ StepRateBad Bad s.1.1 (mapQ pcsKit.state q, v.1.1)) _ (ε := ((Q - 1 : ℕ) : ℝ≥0∞) *
        ((b : ℝ≥0∞) / 2 ^ 1088)) fun v hv hnot ↦ ?_).trans ?_
    · have hs' := PcsUse.simInv_step hs _ hv
      refine (prEvent_mono_of_support _ _ _ fun w hw ⟨t, ht, h, hbad⟩ ↦ ?_).trans
        (ih _ (Q - 1) (hk _) _ hs' (by simp; omega))
      obtain ⟨L, hL⟩ := PcsUse.log_prefix_simRun _ _ w hw
      rcases Nat.lt_or_ge t (s.1.2.length + 1) with hlt | hge
      · exfalso
        have ht' : t = s.1.2.length := by omega
        subst ht'
        refine hnot ?_
        have hw' : w.2.1.2 = s.1.2 ++ (mapQ pcsKit.state q, v.1.1) :: L := by
          rw [← hL]
          simp
        simp only [hw', List.take_left', List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hbad
        rwa [← hs.1] at hbad
      · exact ⟨t, by simpa using hge, h, hbad⟩
    · have hlen : (simRateEvals s.1.1).length < N := by
        rw [length_simRateEvals]
        have := hs.2.2.2
        omega
      have h1 := prEvent_stepRateBad_le Bad (mapQ pcsKit.state q) s.1.1 (fun m ↦ hb _ m hlen) s.2 hs.2.1
      calc _ ≤ (b : ℝ≥0∞) / 2 ^ 1088 + ((Q - 1 : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 1088) :=
            add_le_add h1 le_rfl
        _ = _ := PcsUse.add_mul_pred_eq hQ _

/-- The simulator's log read on lanes, its rate answers replayed. -/
theorem rateAnswersOf_map_entryOf (L : SimLog) :
    rateAnswersOf (L.map pcsKit.entryOf) = simRates (Common.replay pcsKit.iv L) := by
  unfold rateAnswersOf rateEvals simRates
  rw [List.map_map]
  congr 3
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e

/-- The simulator's log read on lanes, its rate evaluations replayed. -/
theorem rateEvals_map_entryOf (L : SimLog) :
    rateEvals (L.map pcsKit.entryOf) = simRateEvals (Common.replay pcsKit.iv L) := by
  unfold rateEvals
  rw [List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e

/-- **A first rate answer in the bad set, on the simulator's log, is a bad step.** -/
theorem freshRateBad_imp {Bad : RateBadSet} {L : SimLog}
    (h : FreshRateBad Bad (L.map pcsKit.entryOf)) :
    ∃ t, 0 ≤ t ∧ ∃ h : t < L.length, StepRateBad Bad (Common.replay pcsKit.iv (L.take t)) L[t] := by
  obtain ⟨t, ht, m, a, hsome, hnone, hbad⟩ := h
  rw [List.length_map] at ht
  refine ⟨t, Nat.zero_le _, ht, m, a, ?_, ?_, ?_⟩
  · rwa [← List.map_take, rateAnswersOf_map_entryOf, List.take_add_one, List.getElem?_eq_getElem ht,
      Option.toList_some, PcsUse.replay_append] at hsome
  · rwa [← List.map_take, rateAnswersOf_map_entryOf] at hnone
  · rwa [← List.map_take, rateEvals_map_entryOf] at hbad

open Classical in
/-- **The simulated run of an adversary of at most `Q` queries brings a first rate answer in the bad set with
probability at most `Q · b / 2^1088`.** -/
theorem prEvent_simRun_freshRateBad_le (Bad : RateBadSet)
    {b Q : ℕ} (hb : ∀ L m, L.length < Q → Fintype.card {a // Bad L m a} ≤ b) {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        FreshRateBad Bad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * ((b : ℝ≥0∞) / 2 ^ 1088) :=
  (prEvent_mono_of_support _ _ _ fun _ _ h ↦
    let ⟨t, _, ht, hbad⟩ := freshRateBad_imp h; ⟨t, Nat.zero_le _, ht, hbad⟩).trans
    (prEvent_simRun_rate_le Bad hb A Q hA ((Common.SimState.init pcsKit.iv, []), ∅)
      ⟨rfl, fun m d hd ↦ by simp at hd, PcsUse.simPaths_init, PcsUse.length_simPaths_init.le⟩ (by simp))

open Classical in
/-- **A deterministic adversary of at most `Q` queries brings a first rate answer in the bad set with probability
at most `Q · b / 2^1088 + rpmError Q`**, in the random-permutation model. -/
theorem prEvent_detRun_freshRateBad_le (Bad : RateBadSet)
    {b Q : ℕ} (hb : ∀ L m, L.length < Q → Fintype.card {a // Bad L m a} ≤ b) {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[FreshRateBad Bad p.2.2] ≤
      Q * ((b : ℝ≥0∞) / 2 ^ 1088) + rpmError Q := by
  have hA' : ((simulateQ recordPerm A).run []).IsTotalQueryBound Q := by
    have h := isTotalQueryBound_recordPerm (fun a ↦ (pure a : OracleComp PermSpec α)) A [] Q
      (by simpa using hA)
    rw [← isTotalQueryBound_map_iff _ Prod.fst]
    simpa [map_eq_bind_pure_comp] using h
  have e : pcsDetRun ((simulateQ recordPerm A).run []) PcsUse.noPost =
      (fun p ↦ ((p.1, p.2.2), ())) <$> (simulateQ loggedPermDet A).run ([], []) := by
    rw [pcsDetRun, loggedPermDet_recordPerm A [] []]
    simp [PcsUse.noPost]
  have h1 : Pr{let p ← (simulateQ loggedPermDet A).run ([], [])}[FreshRateBad Bad p.2.2] =
      Pr{let z ← pcsDetRun ((simulateQ recordPerm A).run []) PcsUse.noPost}[FreshRateBad Bad z.1.2] := by
    rw [e, prEvent_map]
  have h2 := pcsKit.detRun_le_romGame pcsKit_laws ((simulateQ recordPerm A).run []) PcsUse.noPost
    (fun _ ↦ trivial) hA' (fun _ ↦ Common.isWeightBound_pure _ _ 0) (fun z ↦ FreshRateBad Bad z.1.2)
  rw [PcsUse.romGame_recordPerm, prEvent_map, ← pcsDetRun_eq, Nat.add_zero] at h2
  rw [h1]
  exact h2.trans (add_le_add (prEvent_simRun_freshRateBad_le Bad hb hA) le_rfl)

/-- The bound `Q · b / 2^1088 + Q² / 2^508` of `Rat`, read in `ℝ≥0∞`. -/
theorem ofReal_freshRateBound (Q b : ℕ) :
    ENNReal.ofReal ((((Q : ℚ) * b / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 : ℚ)) : ℝ) =
      Q * ((b : ℝ≥0∞) / 2 ^ 1088) + rpmError Q := by
  rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_div_two_pow, rpmError]
  have hm : ENNReal.ofReal (((Q : ℚ) * b : ℚ) : ℝ) = (Q : ℝ≥0∞) * b := by
    rw [← Nat.cast_mul, Rpm.ofReal_ratCast_natCast, Nat.cast_mul]
  have hp : ENNReal.ofReal (((Q : ℚ) ^ 2 : ℚ) : ℝ) = (Q : ℝ≥0∞) ^ 2 := by
    rw [← Nat.cast_pow, Rpm.ofReal_ratCast_natCast, Nat.cast_pow]
  rw [hm, hp, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow]
  ring

open Classical in
/-- **Fresh rate answers, in the random-permutation model.** A recorded game of at most `Q` calls of `π`, `π⁻¹`: at
some query of its transcript a message gets its first rate answer, in a bad set of at most `b` rate blocks of the
rate evaluations before it and the message, with probability at most `Q · b / 2^1088 + Q² / 2^508`. -/
theorem freshRate_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : RateBadSet) {b : ℕ}
    (hb : ∀ L m, L.length < Q → Fintype.card {a // Bad L m a} ≤ b) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshRateBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ofReal_freshRateBound]
  have h1 : Rpm.toOracleComp (Security.Frame.recorded G) =
      (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
        (simulateQ Common.loggedOracles (Rpm.toOracleComp G)).run [] :=
    toOracleComp_run_interp_recordQuery G [] [] rfl
  have hl := congrArg (fun X ↦ Pr{let w ← X}[FreshRateBad Bad w.2.2])
    (logged_run (Rpm.toOracleComp G) [] [])
  simp only [prEvent_map, permutationQueriesVcv_nil] at hl
  rw [h1, Common.runWithRandomPermutation_map, prEvent_map, Common.runWithRandomPermutation,
    StateT.run'_eq, prEvent_map]
  simp only [commitQueries_transcriptOfVcv]
  rw [hl]
  obtain ⟨A, hA, hle⟩ := exists_det_rpm (fun p ↦ pure p) (fun y ↦ FreshRateBad Bad y.2.2)
    ((Rpm.queryCostAtMost_permutationCallCost_iff G Q).1 hG)
  simp only [bind_pure] at hle
  exact hle.trans (prEvent_detRun_freshRateBad_le Bad hb hA)

end Pi1.Sound.Rate

/-- info: 'Pi1.Sound.Rate.prEvent_stepRateBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.prEvent_stepRateBad_le

/-- info: 'Pi1.Sound.Rate.freshRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.freshRate_le

end
