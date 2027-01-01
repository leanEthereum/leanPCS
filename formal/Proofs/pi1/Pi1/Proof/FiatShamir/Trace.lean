-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Link/Trace.lean`,
-- `Pi1/Sound/Link/Facts.lean` and `Pi1/Sound/Link/Chunks.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Pi1.Proof.FiatShamir.Read
public import Pi1.Proof.FiatShamir.Chain

/-!
# The trace of a chain program's successful run

A successful run of a laid-out chain program in a recorded game has a trace (`ok_runW`). Round by round, the trace
(`RoundsTrace`) holds the bytes of the round, its message, its zeros, the sponge run of its draw in the calls and its
challenges. Then come the tail, its zeros and the result.

From a trace, `trace_done` reads the transcript off the draws, `trace_links` and `trace_drawn` give the chain of the
draws, `trace_zeros` gives the values required zero, and `trace_chunks` cuts the stream into the chunks of the rounds
(`chunksFrom`). `chainIn_of_trace` makes the draws a chain of a transcript that holds the calls, and `opened_eq` makes
the opened transcript of the chain specification that of the run.
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters Pi2.Rounds PcsUse.Rate Pi2.Chain
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (Always RunIn FwdIn SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

/-! ## Checks and draws -/

/-- The challenge of the first `40` bytes of `out` is the challenge of `out` at `0`. -/
theorem challengeOf_take (out : Bytes) : challengeOf (out.take stateBytes) = challengeAt out 0 := by
  unfold challengeOf challengeAt
  rw [List.drop_take, List.take_take]
  rfl

theorem ok_requireZeros (zs : List E) (c : KeccakChannel) :
    Ok (requireZeros (m := Rpm.Comp) zs) c fun _ c' _ ↦ c' = zs.foldl pushZero c := by
  unfold Ok
  rw [runC_requireZeros, PcsUse.recorded_pure]
  exact always_pure fun _ _ ↦ rfl

/-- **A draw**: a sponge run of the absorbed bytes in the calls, its challenges read off the run's end rate, the state
its first 40 bytes, everything read absorbed. -/
theorem ok_draw (d : Draw) (c : KeccakChannel) :
    Ok (d.run (m := Rpm.Comp)) c fun chs c' Lg ↦
      ∃ t, Drawn Lg c.absorbing t ∧ chs = drawChals d t.1 ∧ c' = afterDraw c ((rateOf t.1).take stateBytes) := by
  unfold Ok
  cases d with
  | plain =>
    rw [runC_drawPlain, Spec.Chain.chainStateWith, Functor.map_map, PcsUse.recorded_map]
    exact always_map ((always_recorded_chainRateWith _).mono fun p ⟨t, ht, he⟩ a ha ↦
      ⟨t, ht, by cases ha; rw [he, challengeOf_take]; rfl, by rw [he]⟩)
  | wide n =>
    rw [runC_drawWide, PcsUse.recorded_map]
    exact always_map ((always_recorded_chainRateWith _).mono fun p ⟨t, ht, he⟩ a ha ↦
      ⟨t, ht, by cases ha; rw [he]; rfl, by rw [he]⟩)

/-! ## The rounds -/

/-- Pushing zeros keeps the cursor, absorbed count, state and stream. -/
theorem foldl_pushZero_cursor (zs : List E) (c : KeccakChannel) :
    (zs.foldl pushZero c).cursor = c.cursor ∧ (zs.foldl pushZero c).absorbed = c.absorbed ∧
      (zs.foldl pushZero c).state = c.state ∧ (zs.foldl pushZero c).stream = c.stream := by
  induction zs generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons z zs ih => exact ih (pushZero c z)

/-- After `n` bytes are read from a channel whose bytes read are all absorbed, a draw absorbs the state and those
bytes. -/
theorem absorbing_advance (zs : List E) (c : KeccakChannel) (n : Nat) (ha : c.absorbed = c.cursor) :
    (zs.foldl pushZero (advance c n)).absorbing = c.state ++ bytesAt c n := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_pushZero_cursor zs (advance c n)
  unfold KeccakChannel.absorbing
  rw [h1, h2, h3, h4]
  simp only [advance, bytesAt, ha, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]

variable {α : Type} (P : ChainProg α) (L : ChainLayout)

/-- **The trace of the rounds `rs`** run from the transcript `done` at the channel `c`, to the transcript `done'` at
the channel `c'`, the draws' messages with their sponge runs `xs`, in the calls `Lg`. -/
def RoundsTrace (Lg : Rpm.Log) :
    List RoundSpec → Done → KeccakChannel → List (Bytes × SpSt) → Done → KeccakChannel → Prop
  | [], done, c, xs, done', c' => xs = [] ∧ done' = done ∧ c' = c
  | s :: rs, done, c, xs, done', c' =>
    ∃ t xs', xs = (c.state ++ bytesAt c (L.roundBytes done.length s), t) :: xs' ∧
      L.roundBytes done.length s ≤ c.stream.size - c.cursor ∧
      Drawn Lg (c.state ++ bytesAt c (L.roundBytes done.length s)) t ∧
      RoundsTrace Lg rs (done ++ [(parseRound L done.length s (bytesAt c (L.roundBytes done.length s)),
          drawChals (L.draw done.length) t.1)])
        (afterDraw ((P.zeros done (parseRound L done.length s (bytesAt c (L.roundBytes done.length s)))).foldl
          pushZero (advance c (L.roundBytes done.length s))) ((rateOf t.1).take stateBytes)) xs' done' c'

theorem RoundsTrace.mono {Lg Lg' : Rpm.Log} (hL : ∀ e ∈ LeanPcs.commitQueries Lg, e ∈ LeanPcs.commitQueries Lg') :
    ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)} {done' : Done}
      {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → RoundsTrace P L Lg' rs done c xs done' c'
  | [], _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, ⟨t, xs', hxs, hle, hd, hr⟩ => ⟨t, xs', hxs, hle, hd.mono hL, RoundsTrace.mono hL hr⟩

/-- **The rounds' successful run is traced**, from a channel whose bytes read are all absorbed, each round fitting
the layout. -/
theorem ok_runRoundsW : ∀ (rs : List RoundSpec) (done : Done) (c : KeccakChannel),
    c.absorbed = c.cursor →
    (∀ k (h : k < rs.length), L.ints (done.length + k) + L.pre (done.length + k) ≤ rs[k].nv) →
    Ok (runRoundsW (m := Rpm.Comp) P L rs done) c fun done' c' Lg ↦ ∃ xs, RoundsTrace P L Lg rs done c xs done' c'
  | [], done, c, _, _ => ok_pure _ _ ⟨[], rfl, rfl, rfl⟩
  | s :: rs, done, c, ha, hfit => by
    unfold runRoundsW
    refine (ok_readRound L done.length s (hfit 0 (by simp)) c).bind
      fun msg c₁ L₁ ⟨hle, hmsg, hc₁⟩ ↦ ?_
    subst hc₁ hmsg
    refine (ok_requireZeros _ _).bind fun _ c₂ L₂ hc₂ ↦ ?_
    subst hc₂
    refine (ok_draw _ _).bind fun chs c₃ L₃ ⟨t, ht, hchs, hc₃⟩ ↦ ?_
    subst hc₃ hchs
    refine (ok_runRoundsW rs _ _ (by simp [afterDraw])
      fun k hk ↦ ?_).mono fun done' c' L₄ ⟨xs, hxs⟩ ↦ ⟨_, t, xs, rfl, hle, ?_, ?_⟩
    · have := hfit (k + 1) (by simp; omega)
      rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
      exact this
    · rw [absorbing_advance _ _ _ ha] at ht
      exact ((ht.append_right L₄).append_left L₂).append_left L₁
    · exact RoundsTrace.mono P L (fun e he ↦ by
        rw [PcsUse.commitQueries_append, PcsUse.commitQueries_append, PcsUse.commitQueries_append]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))) hxs

/-- **A chain program's successful run is traced**: its rounds, then its tail of `P.tail` scalars, their zeros, and
its result `P.out` of the transcript and the tail. -/
theorem ok_runW (c : KeccakChannel) (ha : c.absorbed = c.cursor) (hfit : L.Fits P.rounds) :
    Ok (runW (m := Rpm.Comp) P L) c fun r c' Lg ↦ ∃ xs done c₁, RoundsTrace P L Lg P.rounds [] c xs done c₁ ∧
      24 * P.tail ≤ c₁.stream.size - c₁.cursor ∧
      c' = (P.tailZeros done (scalarsAt (rest c₁) P.tail)).foldl pushZero (advance c₁ (24 * P.tail)) ∧
      r = P.out done (scalarsAt (rest c₁) P.tail) := by
  unfold runW
  refine (ok_runRoundsW P L P.rounds [] c ha fun k hk ↦ by simpa using (hfit k hk).1).bind
    fun done c₁ L₁ ⟨xs, hxs⟩ ↦ ?_
  refine (ok_nextScalars _ _).bind fun tl c₂ L₂ ⟨hle, htl, hc₂⟩ ↦ ?_
  subst hc₂ htl
  refine (ok_requireZeros _ _).bind fun _ c₃ L₃ hc₃ ↦ ok_pure _ _ ?_
  subst hc₃
  refine ⟨xs, done, c₁, ?_, hle, rfl, rfl⟩
  rw [List.append_nil]
  exact RoundsTrace.mono P L (fun e he ↦ by
    rw [PcsUse.commitQueries_append]
    exact List.mem_append_left _ he) hxs

/-! ## What a trace gives -/

/-- Folding `pushZero` over `zs` appends `zs` to the channel's zeros. -/
theorem zeros_foldl_pushZero (zs : List E) (c : KeccakChannel) :
    (zs.foldl pushZero c).zeros.toList = c.zeros.toList ++ zs := by
  induction zs generalizing c with
  | nil => simp
  | cons z zs ih => rw [List.foldl_cons, ih]; simp [pushZero]

/-- The first 40 bytes of a rate answer, its state, have length 40. -/
theorem length_rateOf_take (a : RateAns) : ((rateOf a).take stateBytes).length = stateBytes := by
  simp [length_rateOf, stateBytes]

variable (Lg : Security.Rpm.Log)

/-- The messages of a trace with their positions: round `done.length + k`'s message bytes after the state. -/
def doneOf (done : Done) (rs : List RoundSpec) (xs : List (Bytes × SpSt)) : Done :=
  done ++ ((xs.zip rs).zipIdx.map fun (((x, t), s), k) ↦
    (parseRound L (done.length + k) s (x.drop stateBytes), drawChals (L.draw (done.length + k)) t.1))

/-- A traced run has one draw a round, and its transcript is read off the draws. -/
theorem trace_done : ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = stateBytes →
      xs.length = rs.length ∧ done' = doneOf L done rs xs
  | [], _, _, _, _, _, ⟨rfl, rfl, rfl⟩, _ => ⟨rfl, by simp [doneOf]⟩
  | s :: rs, done, c, _, done', c', ⟨t, xs', rfl, _, _, hr⟩, hs => by
    obtain ⟨hl, he⟩ := trace_done hr (length_rateOf_take _)
    refine ⟨by simp [hl], ?_⟩
    rw [he]
    simp only [doneOf, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.length_append, List.length_singleton,
      List.append_assoc, List.singleton_append, Nat.add_zero]
    have hd : (c.state ++ bytesAt c (L.roundBytes done.length s)).drop stateBytes =
        bytesAt c (L.roundBytes done.length s) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hd, List.zipIdx_succ, List.map_map]
    congr 3
    funext p
    simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1]

/-- Every draw of a traced run has its sponge run in the calls. -/
theorem trace_drawn : ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → ∀ p ∈ xs, Drawn Lg p.1 p.2
  | [], _, _, _, _, _, ⟨rfl, _, _⟩ => by simp
  | _ :: _, _, _, _, _, _, ⟨t, xs', rfl, _, hd, hr⟩ => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hd
    · exact trace_drawn hr p hp

/-- The state each message starts with: the channel's, then each draw's. -/
def statesOf (st : Bytes) (xs : List (Bytes × SpSt)) : List Bytes := st :: xs.map fun p ↦ (rateOf p.2.1).take stateBytes

/-- Each message of a traced run starts with the state the previous draw left. -/
theorem trace_links : ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = stateBytes →
      ∀ k (hk : k < xs.length), xs[k].1.take stateBytes = (statesOf c.state xs)[k]'(by simp [statesOf]; omega)
  | [], _, _, _, _, _, ⟨rfl, _, _⟩, _ => by simp
  | _ :: _, _, c, _, _, _, ⟨t, xs', rfl, _, _, hr⟩, hs => by
    intro k hk
    rcases k with _ | k
    · simp [statesOf, List.take_left' hs]
    · have := trace_links hr (length_rateOf_take _) k (by simpa using hk)
      simpa [statesOf, afterDraw] using this

/-- If a traced run's final zeros vanish, so do its initial ones and those of every round it ran, and its final
  transcript extends the initial one. -/
theorem trace_zeros : ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' →
      (∀ z ∈ c'.zeros.toList, z = 0) → (∀ z ∈ c.zeros.toList, z = 0) ∧ done'.take done.length = done ∧
        ∀ j (hj : j < done'.length), done.length ≤ j → ∀ z ∈ P.zeros (done'.take j) (done'[j]'hj).1, z = 0
  | [], _, _, _, _, _, ⟨rfl, rfl, rfl⟩, hz => ⟨hz, by simp, fun j hj h ↦ absurd hj (by omega)⟩
  | s :: rs, done, c, _, done', c', ⟨t, xs', rfl, _, _, hr⟩, hz => by
    obtain ⟨h1, h2, h3⟩ := trace_zeros hr hz
    simp only [afterDraw, zeros_foldl_pushZero, advance, List.mem_append] at h1
    have hlen : done.length + 1 ≤ done'.length := by
      have := congrArg List.length h2
      simp only [List.length_take, List.length_append, List.length_singleton] at this
      omega
    have h2' : done'.take done.length = done := by
      have := congrArg (List.take done.length) h2
      rwa [List.take_take, Nat.min_eq_left (by simp), List.take_left' (by simp)] at this
    refine ⟨fun z hz' ↦ h1 z (Or.inl hz'), h2', fun j hj hle ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact h3 j hj (by simp; omega)
    · have hget : done'[done.length]'hj = (parseRound L done.length s (bytesAt c (L.roundBytes done.length s)),
          drawChals (L.draw done.length) t.1) := by
        have := congrArg (fun l ↦ l[done.length]?) h2
        simp only [List.getElem?_take, List.length_append, List.length_singleton, show done.length < done.length + 1
          from by omega, ↓reduceIte, List.getElem?_append_right le_rfl, Nat.sub_self] at this
        rw [List.getElem?_eq_getElem hj] at this
        simpa using this
      rw [hget, h2']
      exact fun z hz' ↦ h1 z (Or.inr hz')

/-! ## The chunks and the chain -/

/-- **The rounds' chunks** of `b`, from round `j` on. -/
def chunksFrom (L : ChainLayout) : Nat → List RoundSpec → Bytes → List Bytes
  | _, [], _ => []
  | j, s :: rs, b => b.take (L.roundBytes j s) :: chunksFrom L (j + 1) rs (b.drop (L.roundBytes j s))

theorem rest_after (zs : List E) (c : KeccakChannel) (n : Nat) (st : Bytes) :
    rest (afterDraw (zs.foldl pushZero (advance c n)) st) = (rest c).drop n := by
  obtain ⟨h1, -, -, h4⟩ := foldl_pushZero_cursor zs (advance c n)
  rw [← rest_advance]
  simp only [rest, afterDraw, h1, h4]

/-- A traced run's messages carry the stream cut into the rounds' chunks. -/
theorem trace_chunks : ∀ {rs : List RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = stateBytes →
      xs.map (fun p ↦ p.1.drop stateBytes) = chunksFrom L done.length rs (rest c) ∧
        ∀ k (hk : k < xs.length),
          (xs[k].1.drop stateBytes).length = L.roundBytes (done.length + k) (rs.getD k ⟨false, 0, 0⟩)
  | [], _, _, _, _, _, ⟨rfl, _, _⟩, _ => ⟨rfl, fun k hk ↦ absurd hk (by simp)⟩
  | s :: rs, done, c, _, done', c', ⟨t, xs', rfl, hle, _, hr⟩, hs => by
    obtain ⟨h1, h2⟩ := trace_chunks hr (length_rateOf_take _)
    have hd : (c.state ++ bytesAt c (L.roundBytes done.length s)).drop stateBytes =
        bytesAt c (L.roundBytes done.length s) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [List.map_cons, hd, h1, rest_after, List.length_append, List.length_singleton]
      rfl
    · rcases k with _ | k
      · show ((c.state ++ bytesAt c _).drop stateBytes).length = _
        rw [hd, bytesAt_eq, List.length_take, length_rest]
        simp only [Nat.add_zero, List.getD_cons_zero]
        omega
      · have := h2 k (by simpa using hk)
        simp only [List.length_append, List.length_singleton] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- A sponge run in a log's calls is the rate answer of a transcript holding them, off its capacity-bad steps. -/
theorem rateAnswersOf_of_drawn {T : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T) {L₀ : Rpm.Log}
    (hT : ∀ e ∈ LeanPcs.commitQueries L₀, e ∈ T) {x : Bytes} {t : SpSt} (h : Drawn L₀ x t) :
    rateAnswersOf T (x ++ [LeanPcs.chainTag]) = some t.1 :=
  rateAnswersOf_of_run hc (PcsUse.RunIn.mono (fun _ hp ↦ PcsUse.FwdIn.mono hT hp) h)

/-- **A traced run's draws are a chain** of a transcript holding its calls, from its seed's label, off the
transcript's capacity-bad steps. -/
theorem chainIn_of_trace {T : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T)
    (hT : ∀ e ∈ LeanPcs.commitQueries Lg, e ∈ T) {lab : Bytes} {t₀ : SpSt} (h₀ : Drawn Lg lab t₀)
    {rs : List RoundSpec} {done : Done} {stream : Bytes} {xs : List (Bytes × SpSt)} {done' : Done}
    {c' : KeccakChannel}
    (htr : RoundsTrace P L Lg rs done (KeccakChannel.start ((rateOf t₀.1).take stateBytes) stream) xs done' c') :
    ChainIn T lab (xs.map fun p ↦ (p.1, p.2.1)) := by
  have hlinks := trace_links P L Lg htr (length_rateOf_take _)
  refine ⟨t₀.1, rateAnswersOf_of_drawn hc hT h₀, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [List.length_map] at hk
    simpa using rateAnswersOf_of_drawn hc hT (trace_drawn P L Lg htr xs[k] (List.getElem_mem hk))
  · rw [List.length_map] at hk
    have := hlinks k hk
    simp only [List.getElem_map]
    rw [this]
    rcases k with _ | k
    · rfl
    · simp [statesOf, stateOfA]

/-- **The chain specification's opened transcript of a traced run's messages is the run's.** -/
theorem opened_eq {St : Type} (rounds : List RoundSpec) (shapes : Nat → Option Spec.LeanPcs.Shape)
    (label : Bytes → Option St) (ws : List (Option Words)) (xs : List (Bytes × SpSt))
    (hl : xs.length = rounds.length) :
    (specOf rounds L shapes label).opened ws (xs.map fun p ↦ (p.1, p.2.1)) = openedOf ws (doneOf L [] rounds xs) := by
  refine List.ext_getElem (by simp [ChainSpec.opened, openedOf, doneOf, hl]) fun k h1 h2 ↦ ?_
  have hk : k < xs.length := by simpa [ChainSpec.opened] using h1
  simp [ChainSpec.opened, openedOf, doneOf, specOf, parseRound, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k < rounds.length by omega)]

end Pi1.Proof.FiatShamir

end
