-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.ChainRbr
public import Pi1.Hazard.Game

/-!
# The merge hazard's run as a chain

**`always_rels`**: on every path of the verifier's prefix (`relsWith`) over the model's permutation, recorded, a
completed run whose `t` is a root of `Z_bad` has, in any transcript holding its calls, a capacity-bad step or a chain
lost at the start and won at the end for `hazardR` (`LostWonIn`). Through the code link (`nfRels_obsEq`, with
`reduceRels = nfRels` as a hypothesis): the run is a traced run of `preProg` (`Link.ok_runW`), its draws a chain of
the transcript (`Link.chainIn_of_trace`), its opened transcript the trace's (`Link.opened_eq`), and its `t` and
Flock's point are `hazardOut` of the trace (`hitOp_of_done`, `lostWon_of_hitOp`).
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Sound.Link Pi1.Sound.Rate
  Pi1.Sound.Chain
open PcsUse (Always always_bind always_pure always_map always_recorded_bind)
open Security.Frame (recorded)

/-- **A mapped computation's paths**: what holds of the map on every path of `f <$> c` holds of `f` on `c`'s. -/
theorem always_of_map {α β : Type} {P : β → Prop} (f : α → β) :
    ∀ c : Rpm.Comp α, Always (f <$> c) P → Always c fun a ↦ P (f a)
  | .pure _, h => h
  | .query _ k, h => fun r ↦ always_of_map f (k r) (h r)

/-- **An observationally equal run has the same successful results on every path**, recorded. -/
theorem always_ok_of_obsEq {α : Type} {p q : ChannelM Rpm.Comp α} (h : ObsEq p q) (c : KeccakChannel)
    {G : α → Rpm.Log → Prop}
    (hq : Always (recorded (runC q Rpm.queryPermutation c)) fun r ↦ ∀ a, r.1.1 = .ok a → G a r.2) :
    Always (recorded (runC p Rpm.queryPermutation c)) fun r ↦ ∀ a, r.1.1 = .ok a → G a r.2 := by
  have h1 : Always (recorded (obsOf <$> runC q Rpm.queryPermutation c)) fun r ↦ ∀ a, r.1.1 = .ok a → G a r.2 := by
    rw [PcsUse.recorded_map]
    exact always_map hq
  rw [← h Rpm.queryPermutation c, PcsUse.recorded_map] at h1
  exact always_of_map _ _ h1

variable (shape : Shape) (pw : List E)

/-- **The prefix's successful runs are traced runs of `preProg`**, its `t` and Flock's point `hazardOut` of the
trace. -/
theorem always_nf (c : KeccakChannel) (ha : c.absorbed = c.cursor) :
    Always (recorded (runC (nfRels shape pw) Rpm.queryPermutation c)) fun r ↦ ∀ out, r.1.1 = .ok out →
      ∃ xs done c₁, RoundsTrace (preProg shape pw) (layout shape) r.2 (preRounds shape) [] c xs done c₁ ∧
        tf out = hazardOut shape done := by
  have h0 : Ok (runW (preProg shape pw) (layout shape)) c fun a _ L ↦ ∃ xs done c₁,
      RoundsTrace (preProg shape pw) (layout shape) L (preRounds shape) [] c xs done c₁ ∧ a = hazardOut shape done :=
    (ok_runW (preProg shape pw) (layout shape) c ha (layout_fits_pre shape)).mono
      fun a _ L ⟨xs, done, c₁, htr, _, _, he⟩ ↦ ⟨xs, done, c₁, htr, he⟩
  have hok := always_ok_of_obsEq (nfRels_obsEq shape pw) c (G := fun a L ↦ ∃ xs done c₁,
    RoundsTrace (preProg shape pw) (layout shape) L (preRounds shape) [] c xs done c₁ ∧ a = hazardOut shape done)
    (by unfold Ok at h0; exact h0)
  rw [runC_map, PcsUse.recorded_map] at hok
  refine (always_of_map _ _ hok).mono fun r hr out hout ↦ hr (tf out) ?_
  dsimp only
  rw [hout]
  rfl

/-- **On every path of the prefix, a completed run with `Z_bad(t) = 0` has a capacity-bad step or a chain lost at the
start and won at the end**, in any transcript holding its calls. -/
theorem always_rels (hnf : (reduceRels shape pw : ChannelM Rpm.Comp (RelsOut E)) = nfRels shape pw)
    (iv publicInput stream : Bytes) (hpw : pw = publicWords publicInput) :
    Always (recorded (relsWith Rpm.queryPermutation shape iv publicInput stream)) fun r ↦
      ∀ out, r.1.1 = .ok out → zbAt shape out = 0 → ∀ Lg : Rpm.Log,
        PcsUse.CapBad (LeanPcs.commitQueries (Lg ++ r.2)) ∨
          LostWonIn (hazardSpec shape) (hazardR shape) (LeanPcs.commitQueries (Lg ++ r.2)) := by
  subst hpw
  unfold relsWith KeccakChannel.initWith seedWith
  simp only [keccak256With_eq_take, bind_assoc, bind_map_left, pure_bind]
  refine always_recorded_bind (always_recorded_keccak256RateWith _) fun q hq ↦ ?_
  obtain ⟨t₀, ht₀, he⟩ := hq
  change Always (recorded (runC (reduceRels shape (publicWords publicInput)) Rpm.queryPermutation
    (KeccakChannel.start (q.1.take 32) stream))) _
  rw [hnf]
  refine (always_nf shape _ _ rfl).mono fun r hr out hout hz Lg ↦ ?_
  obtain ⟨xs, done, c₁, htr, htf⟩ := hr out hout
  by_cases hcap : PcsUse.CapBad (LeanPcs.commitQueries (Lg ++ (q.2 ++ r.2)))
  · exact Or.inl hcap
  right
  rw [he] at htr
  have hs : (KeccakChannel.start ((rateOf t₀.1).take 32) stream).state.length = 32 := length_rateOf_take _
  obtain ⟨hxl, hdone⟩ := trace_done (preProg shape (publicWords publicInput)) (layout shape) r.2 htr hs
  have hT : ∀ e ∈ LeanPcs.commitQueries (q.2 ++ r.2), e ∈ LeanPcs.commitQueries (Lg ++ (q.2 ++ r.2)) :=
    fun e he ↦ by rw [PcsUse.commitQueries_append]; exact List.mem_append_right _ he
  have htr' := RoundsTrace.mono (preProg shape (publicWords publicInput)) (layout shape) (Lg' := q.2 ++ r.2) (fun e he ↦ by
    rw [PcsUse.commitQueries_append]; exact List.mem_append_right _ he) htr
  have h₀ : Drawn (q.2 ++ r.2) (name ++ iv ++ publicInput) t₀ := Drawn.append_right ht₀ r.2
  refine ⟨name ++ iv ++ publicInput, xs.map fun p ↦ (p.1, p.2.1), (), [], 0, [],
    chainIn_of_trace (preProg shape (publicWords publicInput)) (layout shape) (q.2 ++ r.2) hcap hT h₀ htr',
    by simp [hazardSpec_rounds, hxl], rfl, by rw [List.take_zero]; rfl, Nat.zero_le _, fun k _ ↦ ?_, ?_⟩
  · simp [WordsAt, hazardSpec, specOf]
  · have ho : (hazardSpec shape).opened [] (xs.map fun p ↦ (p.1, p.2.1)) = openedOf [] done := by
      rw [hdone]
      exact opened_eq (layout shape) (preRounds shape) (fun _ ↦ none) (fun _ ↦ some ()) [] xs hxl
    rw [ho]
    refine lostWon_of_hitOp _ (hitOp_of_done shape done ?_ ?_)
    · rw [hdone]; simp [doneOf, hxl, length_preRounds]
    · rw [← htf]
      exact hz

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.always_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.always_rels
