module

public import PcsUse.Basic

/-!
# Fresh hash answers

leanPCS's extractor and the protocols' Fiat–Shamir read the hash answers a transcript of permutation
queries holds (`LeanPcs.pcsEvaluations`: the messages whose whole sponge path the transcript holds,
SHAKE256-320's with the suffix byte `0x1F`, the chain's with `0x02`, each with the 320-bit digest of
its path's end). `answersOf T` reads them. A message gets an answer at some query of the
transcript; the answer is then **fresh**: in the random-permutation model, whatever was known before
(`answersOf` of the transcript before that query), it falls in a set of at most `b` digests with
probability about `b / 2^320`.

`fresh_le`: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, a fresh answer falls in a bad
set `Bad H m` of at most `b` digests, `H` the answers before it and `m` its message, with
probability at most `Q · b / 2^320 + Q² / 2^508`.

The proof moves the game to the two random oracles of leanPCS's transfer (`LeanPcs.pcsKit`,
`detRun_le_romGame`, at the cost `LeanVM.rpmError Q = Q² / 2^508`), where the indifferentiability
simulator answers the adversary's calls: a query that completes a sponge path of a message `m` is
answered with `m`'s random-oracle answer, fresh, since the cache holds only the answers of the
paths before (`SpongeKit.CacheInv`). Each of the `Q` steps costs `b / 2^320` (`prEvent_stepBad_le`,
`prEvent_simRun_le`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Protocol

/-! ## The answers of a transcript -/

/-- **The hash answers a transcript of permutation queries holds**: its evaluations
(`LeanPcs.pcsEvaluations`), the newest first. -/
def answersOf (T : LeanVM.PermutationTranscript) : Bytes → Option Digest320 :=
  lookupEval (pcsEvaluations T)

/-- An evaluation list: messages with their digests, the newest first (`LeanPcs.pcsEvaluations`). -/
abbrev Evals : Type := List (Bytes × Digest320)

/-- **A bad set of digests**, of the evaluations before and the message. -/
abbrev BadSet : Type := Evals → Bytes → Digest320 → Prop

/-- **A new answer in a bad set, or a changed answer**: at some query of the transcript, a message
gets the answer `d`, and it had none before and `d` is in the bad set `Bad H m d` of the answers
before it (`LeanPcs.pcsEvaluations`) and the message, or it had another. -/
def FreshBad (Bad : BadSet)
    (T : LeanVM.PermutationTranscript) : Prop :=
  ∃ t < T.length, ∃ m d, answersOf (T.take (t + 1)) m = some d ∧
    ((answersOf (T.take t) m = none ∧ Bad (pcsEvaluations (T.take t)) m d) ∨
      ∃ d₀, answersOf (T.take t) m = some d₀ ∧ d₀ ≠ d)

/-! ## The simulator's answers -/

/-- The simulator's states, on states with a digest part of 40 bytes. -/
abbrev SimSt : Type := Common.SimState Common.DigestBytes320 Common.KRest320 Common.KCap

/-- A state with a digest part of 40 bytes. -/
abbrev SpSt : Type := Common.SpState Common.DigestBytes320 Common.KRest320 Common.KCap

/-- A permutation query on such states. -/
abbrev SpQuery : Type := Common.PermutationQuery SpSt

/-- **The evaluations of the simulator's rooted paths**, read on lanes, the newest first. -/
def simEvals (σ : SimSt) : Evals :=
  (Common.simPaths pcsKit.pad σ).map fun p ↦ (p.1, pcsKit.digest.symm p.2)

/-- **The hash answers of the simulator's rooted paths.** -/
def simAnswers (σ : SimSt) : Bytes → Option Digest320 := lookupEval (simEvals σ)

/-- The answers of a transcript are those of the simulator's state replayed from it. -/
theorem answersOf_eq (T : LeanVM.PermutationTranscript) :
    answersOf T = simAnswers (Common.replay pcsKit.iv (T.map pcsKit.entryTo)) := rfl

/-- The evaluations of a transcript are those of the simulator's state replayed from it. -/
theorem pcsEvaluations_eq (T : LeanVM.PermutationTranscript) :
    pcsEvaluations T = simEvals (Common.replay pcsKit.iv (T.map pcsKit.entryTo)) := rfl

/-- **A step brings a new answer in the bad set, or changes an answer**: replayed from the
simulator's state `σ`, the query and its answer `e` give a message with no answer before an answer
in `Bad`, or another answer than before. -/
def StepBad (Bad : BadSet) (σ : SimSt)
    (e : SpQuery × SpSt) : Prop :=
  ∃ m d, simAnswers (Common.replayStep σ e) m = some d ∧
    ((simAnswers σ m = none ∧ Bad (simEvals σ) m d) ∨ ∃ d₀, simAnswers σ m = some d₀ ∧ d₀ ≠ d)

/-- A state whose chains are those of `σ` has its answers. -/
theorem simAnswers_of_chains {σ σ' : SimSt} (h : σ'.chains = σ.chains) :
    simAnswers σ' = simAnswers σ := by
  unfold simAnswers simEvals Common.simPaths
  rw [h]

/-! ### A step of the replay -/

/-- An inverse query leaves the simulator's chains unchanged. -/
theorem replayStep_inverse_chains (σ : SimSt) (y x : SpSt) :
    (Common.replayStep σ (.inverse y, x)).chains = σ.chains := by
  simp only [Common.replayStep]
  split <;> rfl

/-- A forward query already answered leaves the simulator's state unchanged. -/
theorem replayStep_forward_some {σ : SimSt} {x z : SpSt} (y : SpSt)
    (hx : Common.forwardLookup σ.edges x = some z) : Common.replayStep σ (.forward x, y) = σ := by
  simp only [Common.replayStep, hx]

/-- A new forward query at a state on no chain leaves the chains unchanged. -/
theorem replayStep_forward_unrooted {σ : SimSt} {x : SpSt} (y : SpSt)
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = none) :
    (Common.replayStep σ (.forward x, y)).chains = σ.chains := by
  simp only [Common.replayStep, hx, hch]

/-- A new forward query extending a chain adds its edge and the chain with the block appended. -/
theorem replayStep_forward_rooted {σ : SimSt} {x s : SpSt} {β : List (Common.DigestBytes320 ×
      Common.KRest320)} (y : SpSt)
    (hx : Common.forwardLookup σ.edges x = none) (hch : Common.chainOf σ.chains x = some (s, β)) :
    Common.replayStep σ (.forward x, y) =
      ⟨(x, y) :: σ.edges, (y, β ++ [Common.blockTo s x]) :: σ.chains⟩ := by
  simp only [Common.replayStep, hx, hch]

/-- **Only a fresh forward query that completes a rooted path of a message brings an answer**: the
message's, the digest part of the answer. -/
theorem stepBad_imp {Bad : BadSet} {σ : SimSt}
    {q : SpQuery} {y : SpSt} (h : StepBad Bad σ (q, y)) :
    ∃ x s β m, q = .forward x ∧ Common.forwardLookup σ.edges x = none ∧
      Common.chainOf σ.chains x = some (s, β) ∧
      pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m ∧
      ((simAnswers σ m = none ∧ Bad (simEvals σ) m (pcsKit.digest.symm y.1.1)) ∨
        ∃ d₀, simAnswers σ m = some d₀ ∧ d₀ ≠ pcsKit.digest.symm y.1.1) := by
  obtain ⟨m, d, hsome, hcase⟩ := h
  have hkeep : (Common.replayStep σ (q, y)).chains = σ.chains → False := fun hc ↦ by
    rw [simAnswers_of_chains hc] at hsome
    rcases hcase with ⟨hnone, -⟩ | ⟨d₀, hd₀, hne⟩
    · rw [hnone] at hsome
      cases hsome
    · rw [hd₀] at hsome
      exact hne (Option.some.inj hsome)
  cases q with
  | inverse y' => exact (hkeep (replayStep_inverse_chains σ y' y)).elim
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact (hkeep (replayStep_forward_unrooted y hx hch)).elim
      · rw [replayStep_forward_rooted y hx hch] at hsome
        simp only [simAnswers, simEvals, Common.simPaths, List.filterMap_cons] at hsome
        rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m'
        · rw [hm] at hsome
          exact (hkeep (by
            rw [replayStep_forward_rooted y hx hch]
            exact absurd hsome (by
              rcases hcase with ⟨hnone, -⟩ | ⟨d₀, hd₀, hne⟩
              · exact fun h ↦ by
                  have := hnone.symm.trans h
                  simp at this
              · exact fun h ↦ hne (Option.some.inj (hd₀.symm.trans h))))).elim
        · rw [hm] at hsome
          simp only [Option.map_some, List.map_cons, lookupEval, List.find?_cons] at hsome
          by_cases hmm : m' = m
          · subst hmm
            simp only [decide_true, Option.map_some, Option.some.injEq] at hsome
            subst hsome
            exact ⟨x, s, β, m', rfl, hx, hch, hm, hcase⟩
          · simp only [hmm, decide_false] at hsome
            rcases hcase with ⟨hnone, -⟩ | ⟨d₀, hd₀, hne⟩
            · exact absurd (hnone.symm.trans hsome) (by simp)
            · exact absurd (Option.some.inj (hd₀.symm.trans hsome)) hne
    · exact (hkeep (by rw [replayStep_forward_some y hx])).elim

/-! ## One step of the simulator -/

/-- The two random oracles of the transfer, on states with a digest part of 40 bytes. -/
abbrev Hfs := HFSOf Common.DigestBytes320 Common.KRest320

/-- A message with no answer: none of the evaluations is of it. -/
theorem lookupEval_eq_none {D : Type} {P : List (Bytes × D)} {m : Bytes} (h : lookupEval P m = none)
    {d : D} : (m, d) ∉ P := fun hm ↦ by
  unfold lookupEval at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h _ hm (by simp)

/-- **A message the simulator's paths do not answer has no cached answer.** -/
theorem cache_none_of_simAnswers {σ : SimSt} {c : Hfs.QueryCache} (hc : pcsKit.CacheInv σ c)
    {m : Bytes} (h : simAnswers σ m = none) : c (.inl m) = none := by
  rcases hcm : c (.inl m) with _ | d
  · rfl
  · exact absurd (List.mem_map_of_mem (f := fun p ↦ (p.1, pcsKit.digest.symm p.2)) (hc m d hcm))
      (lookupEval_eq_none (show lookupEval (simEvals σ) m = none from h))

/-- There are `2^320` digests of 40 bytes. -/
theorem card_digestBytes320 : Fintype.card Common.DigestBytes320 = 2 ^ 320 := by
  rw [Common.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

/-- An answer of the simulator's paths is the digest of one of them. -/
theorem simAnswers_some_imp {σ : SimSt} {m : Bytes} {d₀ : Digest320}
    (h : simAnswers σ m = some d₀) :
    ∃ u, (m, u) ∈ Common.simPaths pcsKit.pad σ ∧ pcsKit.digest.symm u = d₀ := by
  unfold simAnswers simEvals lookupEval at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hp
  have hpm := List.find?_some hp
  obtain ⟨md, hmd, rfl⟩ := List.mem_map.mp hmem
  simp only [decide_eq_true_eq] at hpm
  subst hpm
  exact ⟨md.2, hmd, rfl⟩

/-- The simulator's paths' answers are cached. -/
abbrev Good (σ : SimSt) (c : Hfs.QueryCache) : Prop :=
  ∀ md ∈ Common.simPaths pcsKit.pad σ, c (.inl md.1) = some md.2

open Classical in
/-- A uniform digest is in a bad set of at most `b` answers with probability at most
`b / 2^320`. -/
theorem prEvent_digest_bad_le (Bad : BadSet) {b : ℕ} (L : Evals) (m : Bytes)
    (hb : Fintype.card {d // Bad L m d} ≤ b) :
    Pr{let u ← $ᵗ Common.DigestBytes320}[Bad L m (pcsKit.digest.symm u)] ≤
      (b : ℝ≥0∞) / 2 ^ 320 := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun u : Common.DigestBytes320 ↦
      Bad L m (pcsKit.digest.symm u)).card ≤ b := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (pcsKit.digest.symm.subtypeEquiv fun _ ↦ Iff.rfl)).le.trans hb
  refine ENNReal.div_le_div (by exact_mod_cast hcard) (le_of_eq ?_)
  rw [card_digestBytes320, Nat.cast_pow, Nat.cast_ofNat]

open Classical in
/-- **A forward call that gives a message its first answer** brings it in the bad set with
probability at most `b / 2^320`: the answer is a uniform digest. -/
theorem prEvent_stepBad_fresh_le (Bad : BadSet) {b : ℕ} (σ : SimSt)
    (hb : ∀ m, Fintype.card {d // Bad (simEvals σ) m d} ≤ b) (c : Hfs.QueryCache)
    (hc : pcsKit.CacheInv σ c) {x : SpSt} {s : SpSt}
    {β : List (Common.DigestBytes320 × Common.KRest320)}
    {m : Bytes} (hx : Common.forwardLookup σ.edges x = none)
    (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m) (hans : simAnswers σ m = none) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (.forward x)).run σ)).run c}[StepBad Bad σ (.forward x, v.1.1)] ≤
      (b : ℝ≥0∞) / 2 ^ 320 := by
  have hcm := cache_none_of_simAnswers hc hans
  simp only [Common.simulator2, StateT.run_mk, hx, hch]
  rw [simulateQ_bind, StateT.run_bind, Common.rootedAnswer2_run_some _ hm,
    Common.roStep_of_none hcm]
  simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun u ↦ Bad (simEvals σ) m (pcsKit.digest.symm u)) _ fun u _ hu ↦ ?_).trans
    (prEvent_digest_bad_le Bad _ m (hb m))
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

/-- **A forward call at a message that had an answer** changes no answer: the cached one is
given again, from a state whose cache holds its paths' answers. -/
theorem prEvent_stepBad_cached_eq_zero (Bad : BadSet) (σ : SimSt) (c : Hfs.QueryCache)
    (hg : Good σ c) {x : SpSt} {s : SpSt}
    {β : List (Common.DigestBytes320 × Common.KRest320)}
    {m : Bytes} {d₀ : Digest320} (hx : Common.forwardLookup σ.edges x = none)
    (hch : Common.chainOf σ.chains x = some (s, β))
    (hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m)
    (hans : simAnswers σ m = some d₀) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (.forward x)).run σ)).run c}[StepBad Bad σ (.forward x, v.1.1)] = 0 := by
  obtain ⟨u₀, hu₀, hd₀⟩ := simAnswers_some_imp hans
  have hcm : c (.inl m) = some u₀ := hg _ hu₀
  simp only [Common.simulator2, StateT.run_mk, hx, hch]
  rw [simulateQ_bind, StateT.run_bind, Common.rootedAnswer2_run_some _ hm,
    Common.roStep_of_some hcm]
  simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun v hv hbad ↦ ?_
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨ec, -, rfl⟩ := hv
  obtain ⟨x', s', β', m', hq, -, hch', hm', hcase⟩ := stepBad_imp hbad
  cases hq
  rw [hch] at hch'
  cases hch'
  rw [hm] at hm'
  cases hm'
  rcases hcase with ⟨hn, -⟩ | ⟨d₀', hd₀', hne⟩
  · rw [hans] at hn
    cases hn
  · rw [hans] at hd₀'
    cases hd₀'
    exact hne hd₀.symm

open Classical in
/-- **A step brings a new answer in the bad set, or changes an answer, with probability at most
`b / 2^320`**, from a state whose cache holds exactly its paths' answers. -/
theorem prEvent_stepBad_le (Bad : BadSet) {b : ℕ} (q : SpQuery) (σ : SimSt)
    (hb : ∀ m, Fintype.card {d // Bad (simEvals σ) m d} ≤ b) (c : Hfs.QueryCache)
    (hc : pcsKit.CacheInv σ c) (hg : Good σ c) :
    Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run σ)).run c}[
        StepBad Bad σ (q, v.1.1)] ≤ (b : ℝ≥0∞) / 2 ^ 320 := by
  -- the step changes no answer, outside one case
  have hzero : (∀ x s β m, q = .forward x → Common.forwardLookup σ.edges x = none →
      Common.chainOf σ.chains x = some (s, β) →
      pcsKit.pad.unpad (β ++ [Common.blockTo s x]) = some m → False) →
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
        σ)).run c}[StepBad Bad σ (q, v.1.1)] ≤ (b : ℝ≥0∞) / 2 ^ 320 := fun hP ↦
    le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun v hv ↦ by
      obtain ⟨x, s, β, m, hq, hx, hch, hm, -⟩ := stepBad_imp hv
      exact hP x s β m hq hx hch hm) zero_le
  rcases q with x | y
  · rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · refine hzero fun x' s' β' m' hq hx' hch' _ ↦ ?_
        cases hq
        rw [hch] at hch'
        cases hch'
      · rcases hm : pcsKit.pad.unpad (β ++ [Common.blockTo s x]) with _ | m
        · refine hzero fun x' s' β' m' hq _ hch' hm' ↦ ?_
          cases hq
          rw [hch] at hch'
          cases hch'
          rw [hm] at hm'
          cases hm'
        · rcases hans : simAnswers σ m with _ | d₀
          · exact prEvent_stepBad_fresh_le Bad σ hb c hc hx hch hm hans
          · exact (prEvent_stepBad_cached_eq_zero Bad σ c hg hx hch hm hans).le.trans zero_le
    · refine hzero fun x' _ _ _ hq hx' _ _ ↦ ?_
      cases hq
      rw [hx] at hx'
      cases hx'
  · exact hzero fun _ _ _ _ hq _ _ _ ↦ by cases hq

/-! ## The adversary's run with the simulator -/

/-- The simulator's log: its queries on split states and their answers, oldest first. -/
abbrev SimLog : Type := List (SpQuery × SpSt)

/-- The adversary's run with the simulator, folded with the random oracles' cache, from `s`. -/
noncomputable def simRun {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (SimSt × SimLog) × Hfs.QueryCache) : ProbComp (α × (SimSt × SimLog) × Hfs.QueryCache) :=
  (simulateQ (Common.foldRO (Common.advImplLog2 (Msg := Bytes) pcsKit.pad))
    (simulateQ pcsKit.relP A)).run s

/-- The simulator's state is replayed from its log, and its cache holds only its paths' answers. -/
def SimInv (s : (SimSt × SimLog) × Hfs.QueryCache) : Prop :=
  s.1.1 = Common.replay pcsKit.iv s.1.2 ∧ pcsKit.CacheInv s.1.1 s.2 ∧ Good s.1.1 s.2 ∧
    (Common.simPaths pcsKit.pad s.1.1).length ≤ s.1.2.length

/-- Replaying a log with one more entry is one replay step after the log. -/
theorem replay_append (L : SimLog) (e : SpQuery × SpSt) :
    Common.replay pcsKit.iv (L ++ [e]) = Common.replayStep (Common.replay pcsKit.iv L) e := by
  simp [Common.replay, List.foldl_append]

/-- One step of the run: the simulator's step, its query and answer appended to the log. -/
theorem simRun_query_bind {α : Type} (q : Common.PermutationQuery KeccakState)
    (k : KeccakState → OracleComp (Common.permutationOracleSpec KeccakState) α)
    (s : (SimSt × SimLog) × Hfs.QueryCache) :
    simRun (liftM ((Common.permutationOracleSpec KeccakState).query q) >>= k) s =
      (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad
        (LeanVM.RpmVcv.mapQ pcsKit.state q)).run s.1.1)).run s.2 >>= fun v ↦
          simRun (k (pcsKit.state.symm v.1.1)) ((v.1.2, s.1.2 ++ [(LeanVM.RpmVcv.mapQ pcsKit.state q, v.1.1)]),
            v.2) := by
  unfold simRun
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, SpongeKit.relP, bind_map_left, StateT.run_bind]
  rw [Common.foldRO_run]
  have e : (Common.advImplLog2 (Msg := Bytes) pcsKit.pad (.inr (.inr (LeanVM.RpmVcv.mapQ pcsKit.state q)))).run s.1 =
      (fun z ↦ (z.1, (z.2, s.1.2 ++ [(LeanVM.RpmVcv.mapQ pcsKit.state q, z.1)]))) <$>
        (Common.simulator2 (Msg := Bytes) pcsKit.pad (LeanVM.RpmVcv.mapQ pcsKit.state q)).run s.1.1 := rfl
  rw [e, simulateQ_map, StateT.run_map, bind_map_left, bind_map_left]

/-- **A step of the replay adds at most one path.** -/
theorem length_simPaths_replayStep (σ : SimSt) (e : SpQuery × SpSt) :
    (Common.simPaths pcsKit.pad (Common.replayStep σ e)).length ≤
      (Common.simPaths pcsKit.pad σ).length + 1 := by
  have hsame : ∀ σ' : SimSt, σ'.chains = σ.chains →
      (Common.simPaths pcsKit.pad σ').length ≤ (Common.simPaths pcsKit.pad σ).length + 1 :=
    fun σ' h ↦ by
      unfold Common.simPaths
      rw [h]
      omega
  obtain ⟨q, y⟩ := e
  cases q with
  | inverse y' => exact hsame _ (replayStep_inverse_chains σ y' y)
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact hsame _ (replayStep_forward_unrooted y hx hch)
      · rw [replayStep_forward_rooted y hx hch]
        simp only [Common.simPaths, List.filterMap_cons]
        split <;> simp
    · rw [replayStep_forward_some y hx]
      omega

/-- **A step keeps the invariant.** -/
theorem simInv_step {s : (SimSt × SimLog) × Hfs.QueryCache} (hs : SimInv s) (q : SpQuery)
    {v : (SpSt × SimSt) × Hfs.QueryCache}
    (hv : v ∈ support ((simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run
      s.1.1)).run s.2)) :
    SimInv ((v.1.2, s.1.2 ++ [(q, v.1.1)]), v.2) := by
  have hrep : v.1.2 = Common.replayStep s.1.1 (q, v.1.1) :=
    Common.simulator2_step_replay pcsKit.pad q s.1.1 (Common.fst_mem_support_of_mem_support_rom hv)
  refine ⟨?_, pcsKit.cacheInv_step q s.1.1 s.2 hs.2.1 hv,
    Common.simulator2_good pcsKit.pad q s.1.1 s.2 hs.2.2.1 _ hv, ?_⟩
  · rw [replay_append, ← hs.1, hrep]
  · rw [hrep, List.length_append, List.length_singleton]
    exact (length_simPaths_replayStep _ _).trans (Nat.add_le_add_right hs.2.2.2 1)

/-- **The run extends the log.** -/
theorem log_prefix_simRun {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (s : (SimSt × SimLog) × Hfs.QueryCache), ∀ w ∈ support (simRun A s), s.1.2 <+: w.2.1.2 := by
  induction A using OracleComp.inductionOn with
  | pure a =>
    intro s w hw
    simp only [simRun, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact List.prefix_refl _
  | query_bind q k ih =>
    intro s w hw
    rw [simRun_query_bind, mem_support_bind_iff] at hw
    obtain ⟨v, -, hw⟩ := hw
    exact (List.prefix_append _ _).trans (ih _ _ w hw)

/-- **A step event of the log after a first step that is not one**: if the log of `s`, its
simulated state replayed, is extended by a step `e` with no event `Step`, a step of the extended
log at or after the old length with the event is after the new length. -/
theorem exists_step_after (Step : SimSt → SpQuery × SpSt → Prop)
    {s : (SimSt × SimLog) × Hfs.QueryCache} (hs : s.1.1 = Common.replay pcsKit.iv s.1.2)
    {e : SpQuery × SpSt} (hnot : ¬Step s.1.1 e) {log : SimLog} (hlog : ∃ L, log = s.1.2 ++ e :: L)
    (h : ∃ t, s.1.2.length ≤ t ∧ ∃ h : t < log.length,
      Step (Common.replay pcsKit.iv (log.take t)) log[t]) :
    ∃ t, s.1.2.length + 1 ≤ t ∧ ∃ h : t < log.length,
      Step (Common.replay pcsKit.iv (log.take t)) log[t] := by
  obtain ⟨L, hw'⟩ := hlog
  obtain ⟨t, ht, h, hbad⟩ := h
  rcases Nat.lt_or_ge t (s.1.2.length + 1) with hlt | hge
  · exfalso
    obtain rfl : t = s.1.2.length := by omega
    refine hnot ?_
    simp only [hw', List.take_left', List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at hbad
    rwa [← hs] at hbad
  · exact ⟨t, hge, h, hbad⟩

/-- `n · β`, as `β` and `(n - 1) · β` for `n ≥ 1`. -/
theorem add_mul_pred_eq {n : ℕ} (hn : 1 ≤ n) (β : ℝ≥0∞) :
    β + ((n - 1 : ℕ) : ℝ≥0∞) * β = n * β := by
  conv_rhs => rw [show n = (n - 1) + 1 by omega]
  push_cast
  ring

open Classical in
/-- **The run brings a step event with probability at most `Q · ε`**, for an adversary of at most `Q` queries, from a
state with the invariant, when one simulated step from a state with the invariant and a log shorter than `N` has the
event with probability at most `ε`. -/
theorem prEvent_simRun_step_le (Step : SimSt → SpQuery × SpSt → Prop) {ε : ℝ≥0∞} {N : ℕ}
    (hone : ∀ (q : SpQuery) (s : (SimSt × SimLog) × Hfs.QueryCache), SimInv s → s.1.2.length < N →
      Pr{let v ← (simulateQ Hfs.romImpl ((Common.simulator2 (Msg := Bytes) pcsKit.pad q).run s.1.1)).run s.2}[
        Step s.1.1 (q, v.1.1)] ≤ ε)
    {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s → s.1.2.length + Q ≤ N →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        Step (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤ Q * ε := by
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
    rw [simRun_query_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun v ↦ Step s.1.1 (LeanVM.RpmVcv.mapQ pcsKit.state q, v.1.1)) _ (ε := ((Q - 1 : ℕ) : ℝ≥0∞) * ε)
      fun v hv hnot ↦ ?_).trans ?_
    · have hs' := simInv_step hs _ hv
      refine (prEvent_mono_of_support _ _ _ fun w hw hbad ↦ ?_).trans
        (ih _ (Q - 1) (hk _) _ hs' (by simp; omega))
      obtain ⟨t, ht, h, hbad⟩ := exists_step_after _ hs.1 hnot
        (by obtain ⟨L, hL⟩ := log_prefix_simRun _ _ w hw; exact ⟨L, by rw [← hL]; simp⟩) hbad
      exact ⟨t, by simpa using ht, h, hbad⟩
    · calc _ ≤ ε + ((Q - 1 : ℕ) : ℝ≥0∞) * ε := add_le_add (hone _ s hs (by omega)) le_rfl
        _ = _ := add_mul_pred_eq hQ _

open Classical in
/-- **The run brings a fresh answer in the bad set with probability at most `Q · b / 2^320`**,
for an adversary of at most `Q` queries, from a state with the invariant. -/
theorem prEvent_simRun_le (Bad : BadSet) {b N : ℕ}
    (hb : ∀ L m, L.length < N → Fintype.card {d // Bad L m d} ≤ b) {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ∀ (Q : ℕ), A.IsTotalQueryBound Q → ∀ s, SimInv s → s.1.2.length + Q ≤ N →
      Pr{let w ← simRun A s}[∃ t, s.1.2.length ≤ t ∧ ∃ h : t < w.2.1.2.length,
        StepBad Bad (Common.replay pcsKit.iv (w.2.1.2.take t)) w.2.1.2[t]] ≤
        Q * ((b : ℝ≥0∞) / 2 ^ 320) :=
  prEvent_simRun_step_le (StepBad Bad) (fun q s hs hlen ↦ prEvent_stepBad_le Bad q s.1.1
    (fun m ↦ hb _ m (by rw [simEvals, List.length_map]; have := hs.2.2.2; omega)) s.2 hs.2.1 hs.2.2.1) A

/-- The initial state has no path. -/
theorem simPaths_init : Good (Common.SimState.init pcsKit.iv) ∅ := by
  intro md hmd
  simp only [Common.simPaths, Common.SimState.init, List.filterMap_cons, List.filterMap_nil] at hmd
  rcases h : pcsKit.pad.unpad [] with _ | a
  · rw [h] at hmd
    simp at hmd
  · exact absurd ((pcsKit.pad.unpad_eq_some_iff _ _).mp h) (pcsKit.pad.pad_ne_nil a)

/-- The initial state has no path. -/
theorem length_simPaths_init : (Common.simPaths pcsKit.pad (Common.SimState.init pcsKit.iv)).length = 0 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro md hmd
  have := simPaths_init md hmd
  simp at this

/-- The simulator's log read on lanes, its answers replayed. -/
theorem answersOf_map_entryOf (L : SimLog) :
    answersOf (L.map pcsKit.entryOf) = simAnswers (Common.replay pcsKit.iv L) := by
  rw [answersOf_eq, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e

/-- The simulator's log read on lanes, its evaluations replayed. -/
theorem pcsEvaluations_map_entryOf (L : SimLog) :
    pcsEvaluations (L.map pcsKit.entryOf) = simEvals (Common.replay pcsKit.iv L) := by
  rw [pcsEvaluations_eq, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun e _ ↦ pcsKit.entryTo_entryOf e

/-- **A new answer in the bad set, or a changed answer, on the simulator's log, is a bad step.** -/
theorem freshBad_imp {Bad : BadSet} {L : SimLog}
    (h : FreshBad Bad (L.map pcsKit.entryOf)) :
    ∃ t, 0 ≤ t ∧ ∃ h : t < L.length, StepBad Bad (Common.replay pcsKit.iv (L.take t)) L[t] := by
  obtain ⟨t, ht, m, d, hsome, hcase⟩ := h
  rw [List.length_map] at ht
  refine ⟨t, Nat.zero_le _, ht, m, d, ?_, ?_⟩
  · rwa [← List.map_take, answersOf_map_entryOf, List.take_add_one, List.getElem?_eq_getElem ht,
      Option.toList_some, replay_append] at hsome
  · rwa [← List.map_take, answersOf_map_entryOf, pcsEvaluations_map_entryOf] at hcase

open Classical in
/-- **The simulated run of an adversary of at most `Q` queries brings a fresh answer in the bad set
with probability at most `Q · b / 2^320`.** -/
theorem prEvent_simRun_freshBad_le (Bad : BadSet)
    {b Q : ℕ} (hb : ∀ L m, L.length < Q → Fintype.card {d // Bad L m d} ≤ b) {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[
        FreshBad Bad (w.2.1.2.map pcsKit.entryOf)] ≤ Q * ((b : ℝ≥0∞) / 2 ^ 320) :=
  (prEvent_mono_of_support _ _ _ fun _ _ h ↦
    let ⟨t, _, ht, hbad⟩ := freshBad_imp h; ⟨t, Nat.zero_le _, ht, hbad⟩).trans
    (prEvent_simRun_le Bad hb A Q hA ((Common.SimState.init pcsKit.iv, []), ∅)
      ⟨rfl, fun m d hd ↦ by simp at hd, simPaths_init, length_simPaths_init.le⟩ (by simp))

/-! ## The transfer -/

/-- Nothing after the adversary. -/
def noPost {α : Type} : α → OracleComp PcsCalls Unit := fun _ ↦ pure ()

/-- The transfer game of a recorded deterministic adversary, with nothing after it, is the
simulated run, read through its log. -/
theorem romGame_recordPerm {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    ((simulateQ Hfs.romImpl (Common.advS2 pcsKit.pad pcsKit.iv
        (pcsKit.advRG ((simulateQ recordPerm A).run [])))).run ∅ >>= fun p ↦
      (simulateQ Hfs.romImpl (pcsKit.postG noPost p.1)).run' p.2) =
      (fun w ↦ ((w.1, w.2.1.2.map pcsKit.entryOf), ())) <$>
        simRun A ((Common.SimState.init pcsKit.iv, []), ∅) := by
  have h1 : pcsKit.advRG ((simulateQ recordPerm A).run []) =
      (fun p ↦ (p, p.2)) <$> pcsKit.advRG A := logRel_recordPerm A []
  have h2 : Common.advS2 pcsKit.pad pcsKit.iv ((fun p ↦ (p, p.2)) <$> pcsKit.advRG A) =
      (fun p ↦ (p, p.2)) <$> Common.advS2 pcsKit.pad pcsKit.iv (pcsKit.advRG A) := by
    simp only [Common.advS2, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [h1, h2, pcsKit.advS2_advRG, Functor.map_map, simulateQ_map, StateT.run_map,
    Common.run_simulateQ_foldRO, Functor.map_map, bind_map_left, map_eq_bind_pure_comp]
  refine bind_congr fun w ↦ ?_
  simp [SpongeKit.postG, noPost]

open Classical in
/-- **An event of the simulator's log, for a deterministic adversary**: bounded by `β` on the simulated run of every
adversary of at most `Q` queries, it has probability at most `β + LeanVM.rpmError Q` on the adversary's logged run,
in the random-permutation model. -/
theorem prEvent_detRun_le_of_simRun (P : LeanVM.PermutationTranscript → Prop) {β : ℝ≥0∞} {Q : ℕ} {α : Type}
    {A : OracleComp (Common.permutationOracleSpec KeccakState) α} (hA : A.IsTotalQueryBound Q)
    (h : Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[P (w.2.1.2.map pcsKit.entryOf)] ≤ β) :
    Pr{let p ← (simulateQ LeanVM.RpmVcv.loggedPermDet A).run ([], [])}[P p.2.2] ≤ β + LeanVM.rpmError Q := by
  have hA' : ((simulateQ recordPerm A).run []).IsTotalQueryBound Q := by
    have h := isTotalQueryBound_recordPerm (fun a ↦ (pure a : OracleComp PermSpec α)) A [] Q
      (by simpa using hA)
    rw [← isTotalQueryBound_map_iff _ Prod.fst]
    simpa [map_eq_bind_pure_comp] using h
  have e : pcsDetRun ((simulateQ recordPerm A).run []) noPost =
      (fun p ↦ ((p.1, p.2.2), ())) <$> (simulateQ LeanVM.RpmVcv.loggedPermDet A).run ([], []) := by
    rw [pcsDetRun, loggedPermDet_recordPerm A [] []]
    simp [noPost]
  have h1 : Pr{let p ← (simulateQ LeanVM.RpmVcv.loggedPermDet A).run ([], [])}[P p.2.2] =
      Pr{let z ← pcsDetRun ((simulateQ recordPerm A).run []) noPost}[P z.1.2] := by
    rw [e, prEvent_map]
  have h2 := pcsKit.detRun_le_romGame pcsKit_laws ((simulateQ recordPerm A).run []) noPost
    (fun _ ↦ trivial) hA' (fun _ ↦ Common.isWeightBound_pure _ _ 0) (fun z ↦ P z.1.2)
  rw [romGame_recordPerm, prEvent_map, ← pcsDetRun_eq, Nat.add_zero] at h2
  rw [h1]
  exact h2.trans (add_le_add h le_rfl)

/-! ## In the random-permutation model -/

/-- The bound `Q · b / 2^k + Q² / 2^508` of `Rat`, read in `ℝ≥0∞`. -/
theorem ofReal_freshBound (k Q b : ℕ) :
    ENNReal.ofReal ((((Q : ℚ) * b / 2 ^ k + (Q : ℚ) ^ 2 / 2 ^ 508 : ℚ)) : ℝ) =
      Q * ((b : ℝ≥0∞) / 2 ^ k) + LeanVM.rpmError Q := by
  rw [Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_div_two_pow,
    Rpm.ofReal_ratCast_div_two_pow, LeanVM.rpmError]
  have hm : ENNReal.ofReal (((Q : ℚ) * b : ℚ) : ℝ) = (Q : ℝ≥0∞) * b := by
    rw [← Nat.cast_mul, Rpm.ofReal_ratCast_natCast, Nat.cast_mul]
  have hp : ENNReal.ofReal (((Q : ℚ) ^ 2 : ℚ) : ℝ) = (Q : ℝ≥0∞) ^ 2 := by
    rw [← Nat.cast_pow, Rpm.ofReal_ratCast_natCast, Nat.cast_pow]
  rw [hm, hp, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow]
  ring

open Classical in
/-- **An event of the simulator's log, in a recorded game**: bounded by `Q · b / 2^k` on the simulated run of every
adversary of at most `Q` queries, it holds of a recorded game's transcript of at most `Q` calls with probability at
most `Q · b / 2^k + Q² / 2^508`. -/
theorem Pr_recorded_le_of_simRun {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) (P : LeanVM.PermutationTranscript → Prop) (k : ℕ) {b : ℕ}
    (h : ∀ A : OracleComp (Common.permutationOracleSpec KeccakState) α, A.IsTotalQueryBound Q →
      Pr{let w ← simRun A ((Common.SimState.init pcsKit.iv, []), ∅)}[P (w.2.1.2.map pcsKit.entryOf)] ≤
        Q * ((b : ℝ≥0∞) / 2 ^ k)) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ P (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ k + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), ofReal_freshBound]
  have h1 : Rpm.toOracleComp (Security.Frame.recorded G) =
      (fun p ↦ (p.1, LeanVM.transcriptOfVcv p.2)) <$>
        (simulateQ Common.loggedOracles (Rpm.toOracleComp G)).run [] :=
    LeanVM.toOracleComp_run_interp_recordQuery G [] [] rfl
  have hl := congrArg (fun X ↦ Pr{let w ← X}[P w.2.2]) (LeanVM.logged_run (Rpm.toOracleComp G) [] [])
  simp only [prEvent_map, LeanVM.permutationQueriesVcv_nil] at hl
  rw [h1, Common.runWithRandomPermutation_map, prEvent_map, Common.runWithRandomPermutation,
    StateT.run'_eq, prEvent_map]
  simp only [commitQueries_transcriptOfVcv]
  rw [hl]
  obtain ⟨A, hA, hle⟩ := LeanVM.RpmVcv.exists_det_rpm (fun p ↦ pure p) (fun y ↦ P y.2.2)
    ((Rpm.queryCostAtMost_permutationCallCost_iff G Q).1 hG)
  simp only [bind_pure] at hle
  exact hle.trans (prEvent_detRun_le_of_simRun P hA (h A hA))

open Classical in
/-- **Fresh answers, in the random-permutation model.** A recorded game of at most `Q` calls of
`π`, `π⁻¹`: at some query of its transcript a message gets its first answer, in a bad set of at
most `b` digests of the answers before it and the message, with probability at most
`Q · b / 2^320 + Q² / 2^508`. -/
theorem fresh_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (Bad : BadSet) {b : ℕ}
    (hb : ∀ L m, L.length < Q → Fintype.card {d // Bad L m d} ≤ b) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshBad Bad (commitQueries p.2)) ≤
      (Q : ℚ) * b / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  Pr_recorded_le_of_simRun G hG (FreshBad Bad) 320 fun _ hA ↦ prEvent_simRun_freshBad_le Bad hb hA

end PcsUse

end
