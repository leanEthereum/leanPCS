-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Verifier
public import Pi1.Sound.Chain.Main

/-!
# The chunks of a traced run and its chain

* `chunksFrom L j rs b`: the bytes `b` cut into the rounds' chunks (`Layout.roundBytes`), from round `j` on;
  `trace_chunks`: a traced run's messages are the state and the stream's chunks, each whole;
* `chainIn_of_trace`: a traced run's draws are a chain of a transcript holding its calls (`Chain.ChainIn`), off the
  transcript's capacity-bad steps; `opened_eq`: the chain specification's opened transcript of its messages is the
  run's (`openedOf`).
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Sound.Rate Pi1.Sound.Chain
open PcsUse (SpSt)

/-- **The rounds' chunks** of `b`, from round `j` on. -/
def chunksFrom (L : Layout) : Nat → List Compose.RoundSpec → Bytes → List Bytes
  | _, [], _ => []
  | j, s :: rs, b => b.take (L.roundBytes j s) :: chunksFrom L (j + 1) rs (b.drop (L.roundBytes j s))

theorem length_chunksFrom (L : Layout) : ∀ (j : Nat) (rs : List Compose.RoundSpec) (b : Bytes),
    (chunksFrom L j rs b).length = rs.length
  | _, [], _ => rfl
  | j, _ :: rs, b => by simp [chunksFrom, length_chunksFrom L (j + 1) rs]

theorem rest_after (zs : List E) (c : KeccakChannel) (n : Nat) (st : Bytes) :
    rest (afterDraw (zs.foldl pushZero (advance c n)) st) = (rest c).drop n := by
  obtain ⟨h1, -, -, h4⟩ := foldl_pushZero_cursor zs (advance c n)
  rw [← rest_advance]
  simp only [rest, afterDraw, h1, h4]

variable {α : Type} (P : ChainProg α) (L : Layout) (Lg : Rpm.Log)

theorem trace_chunks : ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = 32 →
      xs.map (fun p ↦ p.1.drop 32) = chunksFrom L done.length rs (rest c) ∧
        ∀ k (hk : k < xs.length),
          (xs[k].1.drop 32).length = L.roundBytes (done.length + k) (rs.getD k ⟨false, 0, 0⟩)
  | [], _, _, _, _, _, ⟨rfl, _, _⟩, _ => ⟨rfl, fun k hk ↦ absurd hk (by simp)⟩
  | s :: rs, done, c, _, done', c', ⟨t, xs', rfl, hle, _, hr⟩, hs => by
    obtain ⟨h1, h2⟩ := trace_chunks hr (length_rateOf_take _)
    have hd : (c.state ++ bytesAt c (L.roundBytes done.length s)).drop 32 = bytesAt c (L.roundBytes done.length s) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [List.map_cons, hd, h1, rest_after, List.length_append, List.length_singleton]
      rfl
    · rcases k with _ | k
      · show ((c.state ++ bytesAt c _).drop 32).length = _
        rw [hd, bytesAt_eq, List.length_take, length_rest]
        simp only [Nat.add_zero, List.getD_cons_zero]
        omega
      · have := h2 k (by simpa using hk)
        simp only [List.length_append, List.length_singleton] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- A sponge run in a log's calls is the rate answer of a transcript holding them, off its capacity-bad steps. -/
theorem rateAnswersOf_of_drawn {T : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T) {L₀ : Rpm.Log}
    (hT : ∀ e ∈ LeanPcs.commitQueries L₀, e ∈ T) {x : Bytes} {t : SpSt} (h : Drawn L₀ x t) :
    rateAnswersOf T (x ++ [LeanPcs.keccakTag]) = some t.1 :=
  rateAnswersOf_of_run hc (PcsUse.RunIn.mono (fun _ hp ↦ PcsUse.FwdIn.mono hT hp) h)

/-- **A traced run's draws are a chain** of a transcript holding its calls, from its seed's label, off the
transcript's capacity-bad steps. -/
theorem chainIn_of_trace {T : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T)
    (hT : ∀ e ∈ LeanPcs.commitQueries Lg, e ∈ T) {lab : Bytes} {t₀ : SpSt} (h₀ : Drawn Lg lab t₀)
    {rs : List Compose.RoundSpec} {done : Done} {stream : Bytes} {xs : List (Bytes × SpSt)} {done' : Done}
    {c' : KeccakChannel}
    (htr : RoundsTrace P L Lg rs done (KeccakChannel.start ((rateOf t₀.1).take 32) stream) xs done' c') :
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
theorem opened_eq {St : Type} (rounds : List Compose.RoundSpec) (shapes : Nat → Option LeanPcs.Shape)
    (label : Bytes → Option St) (ws : List (Option Words)) (xs : List (Bytes × SpSt))
    (hl : xs.length = rounds.length) :
    (specOf rounds L shapes label).opened ws (xs.map fun p ↦ (p.1, p.2.1)) = openedOf ws (doneOf L [] rounds xs) := by
  refine List.ext_getElem (by simp [ChainSpec.opened, openedOf, doneOf, hl]) fun k h1 h2 ↦ ?_
  have hk : k < xs.length := by simpa [ChainSpec.opened] using h1
  simp [ChainSpec.opened, openedOf, doneOf, specOf, parseRound, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k < rounds.length by omega)]

end Pi1.Sound.Link

end
