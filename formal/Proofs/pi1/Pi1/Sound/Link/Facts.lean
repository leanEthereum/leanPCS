-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Trace

/-!
# What a traced run gives

From the trace of a chain program's rounds (`RoundsTrace`), run from a channel whose state has 32 bytes:

* `trace_done`: the transcript is the one read off the draws' messages (`parseRound` of each message's bytes after
  the state, `drawChals` of its sponge run's end rate);
* `trace_links`, `trace_drawn`: each message starts with the state the previous draw left (the channel's for the
  first), and each draw's sponge run is in the calls;
* `trace_zeros`: the values required zero are the channel's, then each round's (`P.zeros` of the transcript before
  it and its message);
* `trace_fits`: the transcript fits the rounds (`DoneFits`) when the layout does.
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Sound.Rate
open PcsUse (SpSt)

/-- Folding `pushZero` over `zs` appends `zs` to the channel's zeros. -/
theorem zeros_foldl_pushZero (zs : List E) (c : KeccakChannel) :
    (zs.foldl pushZero c).zeros.toList = c.zeros.toList ++ zs := by
  induction zs generalizing c with
  | nil => simp
  | cons z zs ih => rw [List.foldl_cons, ih]; simp [pushZero]

/-- The first 32 bytes of a rate answer have length 32. -/
theorem length_rateOf_take (a : RateAns) : ((rateOf a).take 32).length = 32 := by
  simp [length_rateOf]

variable {α : Type} (P : ChainProg α) (L : Layout) (Lg : Rpm.Log)

/-- The messages of a trace with their positions: round `done.length + k`'s message bytes after the state. -/
def doneOf (done : Done) (rs : List Compose.RoundSpec) (xs : List (Bytes × SpSt)) : Done :=
  done ++ ((xs.zip rs).zipIdx.map fun (((x, t), s), k) ↦
    (parseRound L (done.length + k) s (x.drop 32), drawChals (L.draw (done.length + k)) t.1))

/-- A traced run has one draw a round, and its transcript is read off the draws. -/
theorem trace_done : ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = 32 →
      xs.length = rs.length ∧ done' = doneOf L done rs xs
  | [], _, _, _, _, _, ⟨rfl, rfl, rfl⟩, _ => ⟨rfl, by simp [doneOf]⟩
  | s :: rs, done, c, _, done', c', ⟨t, xs', rfl, _, _, hr⟩, hs => by
    obtain ⟨hl, he⟩ := trace_done hr (length_rateOf_take _)
    refine ⟨by simp [hl], ?_⟩
    rw [he]
    simp only [doneOf, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.length_append, List.length_singleton,
      List.append_assoc, List.singleton_append, Nat.add_zero]
    have hd : (c.state ++ bytesAt c (L.roundBytes done.length s)).drop 32 = bytesAt c (L.roundBytes done.length s) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hd, List.zipIdx_succ, List.map_map]
    congr 3
    funext p
    simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1]

/-- Every draw of a traced run has its sponge run in the calls. -/
theorem trace_drawn : ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → ∀ p ∈ xs, Drawn Lg p.1 p.2
  | [], _, _, _, _, _, ⟨rfl, _, _⟩ => by simp
  | _ :: _, _, _, _, _, _, ⟨t, xs', rfl, _, hd, hr⟩ => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hd
    · exact trace_drawn hr p hp

/-- The state each message starts with: the channel's, then each draw's. -/
def statesOf (st : Bytes) (xs : List (Bytes × SpSt)) : List Bytes := st :: xs.map fun p ↦ (rateOf p.2.1).take 32

/-- Each message of a traced run starts with the state the previous draw left. -/
theorem trace_links : ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
    {done' : Done} {c' : KeccakChannel}, RoundsTrace P L Lg rs done c xs done' c' → c.state.length = 32 →
      ∀ k (hk : k < xs.length), xs[k].1.take 32 = (statesOf c.state xs)[k]'(by simp [statesOf]; omega)
  | [], _, _, _, _, _, ⟨rfl, _, _⟩, _ => by simp
  | _ :: _, _, c, _, _, _, ⟨t, xs', rfl, _, _, hr⟩, hs => by
    intro k hk
    rcases k with _ | k
    · simp [statesOf, List.take_left' hs]
    · have := trace_links hr (length_rateOf_take _) k (by simpa using hk)
      simpa [statesOf, afterDraw] using this

/-- If a traced run's final zeros vanish, so do its initial ones and those of every round it ran, and its final
  transcript extends the initial one. -/
theorem trace_zeros : ∀ {rs : List Compose.RoundSpec} {done : Done} {c : KeccakChannel} {xs : List (Bytes × SpSt)}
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

end Pi1.Sound.Link

end
