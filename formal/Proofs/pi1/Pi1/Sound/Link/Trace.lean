-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Ok
public import Pi1.Graph.Reads

/-!
# The trace of a chain program's successful run

A chain program laid out in the stream (`Code.runW P L`), run from a channel whose bytes read are all absorbed, in a
recorded game over the model's permutation: a successful run is traced (`ok_runW`) by its rounds (`RoundsTrace`):
round by round, the round's bytes (`bytesAt`), its message (`parseRound`), its zeros pushed, its draw's sponge run in
the calls (`Drawn`: of the state and the round's bytes) and challenges (`drawChals`); then the tail and its zeros, and
the result `P.out` of the transcript and the tail.

* `ok_requireZeros`, `ok_draw`: a round's checks and its draw.
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Sound.Rate
open PcsUse (Always RunIn FwdIn SpSt always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

/-! ## Checks and draws -/

theorem ok_requireZeros (zs : List E) (c : KeccakChannel) :
    Ok (requireZeros (m := Rpm.Comp) zs) c fun _ c' _ ↦ c' = zs.foldl pushZero c := by
  unfold Ok
  rw [runC_requireZeros, PcsUse.recorded_pure]
  exact always_pure fun _ _ ↦ rfl

/-- Keccak-256 is its rate's first 32 bytes. -/
theorem keccak256With_eq_take {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    (d : Bytes) : keccak256With π d = (fun out ↦ out.take 32) <$> keccak256RateWith π d := by
  simp only [Spec.keccak256With, LeanVM.Protocol.KeccakHash.keccak256With, keccak256RateWith,
    Spec.keccakStateWith, map_bind, Functor.map_map, map_pure]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun s ↦ ?_
  simp only [Function.comp_apply, Pi1.Graph.rateBytes_take]

theorem narrow_eq (x : E) : narrow x = UniStatement.narrowE x := rfl

/-- **A draw**: a sponge run of the absorbed bytes in the calls, its challenges read off the run's end rate, the state
its first 32 bytes, everything read absorbed. -/
theorem ok_draw (d : Draw) (c : KeccakChannel) :
    Ok (d.run (m := Rpm.Comp)) c fun chs c' Lg ↦
      ∃ t, Drawn Lg c.absorbing t ∧ chs = drawChals d t.1 ∧ c' = afterDraw c ((rateOf t.1).take 32) := by
  unfold Ok
  cases d with
  | plain =>
    rw [runC_drawPlain, keccak256With_eq_take, Functor.map_map, PcsUse.recorded_map]
    exact always_map ((always_recorded_keccak256RateWith _).mono fun p ⟨t, ht, he⟩ a ha ↦
      ⟨t, ht, by cases ha; rw [he, Pi1.Graph.challengeOf_take]; rfl, by rw [he]⟩)
  | narrow =>
    rw [runC_drawNarrow, keccak256With_eq_take, Functor.map_map, PcsUse.recorded_map]
    exact always_map ((always_recorded_keccak256RateWith _).mono fun p ⟨t, ht, he⟩ a ha ↦
      ⟨t, ht, by cases ha; rw [he, Pi1.Graph.challengeOf_take]; rfl, by rw [he]⟩)
  | wide n =>
    rw [runC_drawWide, PcsUse.recorded_map]
    exact always_map ((always_recorded_keccak256RateWith _).mono fun p ⟨t, ht, he⟩ a ha ↦
      ⟨t, ht, by cases ha; rw [he]; rfl, by rw [he]⟩)

/-! ## The rounds -/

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

variable {α : Type} (P : ChainProg α) (L : Layout)

/-- **The trace of the rounds `rs`** run from the transcript `done` at the channel `c`, to the transcript `done'` at
the channel `c'`, the draws' messages with their sponge runs `xs`, in the calls `Lg`. -/
def RoundsTrace (Lg : Rpm.Log) :
    List Compose.RoundSpec → Done → KeccakChannel → List (Bytes × SpSt) → Done → KeccakChannel → Prop
  | [], done, c, xs, done', c' => xs = [] ∧ done' = done ∧ c' = c
  | s :: rs, done, c, xs, done', c' =>
    ∃ t xs', xs = (c.state ++ bytesAt c (L.roundBytes done.length s), t) :: xs' ∧
      L.roundBytes done.length s ≤ c.stream.size - c.cursor ∧
      Drawn Lg (c.state ++ bytesAt c (L.roundBytes done.length s)) t ∧
      RoundsTrace Lg rs (done ++ [(parseRound L done.length s (bytesAt c (L.roundBytes done.length s)),
          drawChals (L.draw done.length) t.1)])
        (afterDraw ((P.zeros done (parseRound L done.length s (bytesAt c (L.roundBytes done.length s)))).foldl
          pushZero (advance c (L.roundBytes done.length s))) ((rateOf t.1).take 32)) xs' done' c'

theorem RoundsTrace.mono {Lg Lg' : Rpm.Log} (hL : ∀ e ∈ LeanPcs.commitQueries Lg, e ∈ LeanPcs.commitQueries Lg') :
    ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)} {done' : Done}
      {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → RoundsTrace P L Lg' rs done c xs done' c'
  | [], _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, ⟨t, xs', hxs, hle, hd, hr⟩ => ⟨t, xs', hxs, hle, hd.mono hL, RoundsTrace.mono hL hr⟩

/-- **The rounds' successful run is traced**, from a channel whose bytes read are all absorbed, each round fitting
the layout. -/
theorem ok_runRoundsW : ∀ (rs : List Compose.RoundSpec) (done : Done) (c : KeccakChannel),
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

end Pi1.Sound.Link

end
