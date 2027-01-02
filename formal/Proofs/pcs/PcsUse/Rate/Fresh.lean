-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws). Adapted from `Proofs/pcs/PcsUse/Fs.lean`
-- (`StepBad`, `prEvent_stepBad_le`, `prEvent_simRun_le`, `freshBad_imp`, `fresh_le`),
-- with the whole rate of a path's end in place of its 320-bit digest.
module

public import PcsUse.Rate.Unique

/-!
# Fresh rate answers

A message gets its first rate answer at some query of a transcript; in the random-permutation model the answer is
then fresh as a whole: the two-oracle simulator answers the query completing the message's path with the random
oracle's digest of the message, which no one asked before, and uniform bits for the rest of the state
(`Common.rootedAnswer2`). So whatever was known before, the rate answer falls in a set of at most `b` rate
blocks
with probability at most `b / 2^1088`.

**`freshRate_le`**: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, a message gets its first rate answer in a
bad set `Bad H m` of at most `b` rate blocks, `H` the rate evaluations before it and `m` its message, with
probability at most `Q · b / 2^1088 + Q² / 2^508`. Unlike `PcsUse.fresh_le`, no event of a changed answer is
needed: a rate answer is never changed (`rateAnswersOf_take_le`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse.Rate

open LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol
open PcsUse (SimSt SpSt SpQuery SimLog Hfs simRun SimInv)

/-- **A bad set of rate answers**, of the rate evaluations before and the message. -/
abbrev RateBadSet : Type := RateEvals → Bytes → RateAns → Prop

/-- **A new rate answer in the bad set**: at some query of the transcript, a message with no rate answer before
gets the answer `a`, in the bad set `Bad H m a` of the rate evaluations before it and the message. -/
def FreshRateBad (Bad : RateBadSet) (T : LeanVM.PermutationTranscript) : Prop :=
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

/- The enumeration of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector in
/-- **The rate answers of one digest part**: at most `2^768`, the digest part read by any injection. -/
theorem ncard_fst_eq_le {β : Type} {f : Common.DigestBytes320 → β} (hf : Function.Injective f) (r : β) :
    {a : RateAns | f a.1 = r}.ncard ≤ 2 ^ 768 := by
  have hinj : Set.InjOn (fun a : RateAns ↦ a.2) {a | f a.1 = r} := fun a ha b hb hab ↦
    Prod.ext (hf ((show f a.1 = r from ha).trans (show f b.1 = r from hb).symm)) hab
  refine (Set.ncard_le_ncard_of_injOn _ (Set.mapsTo_univ _ _) hinj (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_kRest320]

/-- **The rate answers of one state**: at most `2^768`, the state being the digest part. -/
theorem ncard_stateOfA_eq_le (st : Spec.Bytes) : {a : RateAns | stateOfA a = st}.ncard ≤ 2 ^ 768 := by
  simpa only [stateOfA_eq] using ncard_fst_eq_le (f := Vector.toList) (fun _ _ h ↦ Vector.toList_inj.mp h) st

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
        Q * ((b : ℝ≥0∞) / 2 ^ 1088) :=
  PcsUse.prEvent_simRun_step_le (StepRateBad Bad) (fun q s hs hlen ↦ prEvent_stepRateBad_le Bad q s.1.1
    (fun m ↦ hb _ m (by rw [length_simRateEvals]; have := hs.2.2.2; omega)) s.2 hs.2.1) A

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
/-- **Fresh rate answers, in the random-permutation model.** A recorded game of at most `Q` calls of `π`, `π⁻¹`: at
some query of its transcript a message gets its first rate answer, in a bad set of at most `b` rate blocks of the
rate evaluations before it and the message, with probability at most `Q · b / 2^1088 + Q² / 2^508`. -/
theorem freshRate_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : RateBadSet) {b : ℕ}
    (hb : ∀ L m, L.length < Q → Fintype.card {a // Bad L m a} ≤ b) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshRateBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  PcsUse.Pr_recorded_le_of_simRun G hG (FreshRateBad Bad) 1088 fun _ hA ↦ prEvent_simRun_freshRateBad_le Bad hb hA

end PcsUse.Rate

end
