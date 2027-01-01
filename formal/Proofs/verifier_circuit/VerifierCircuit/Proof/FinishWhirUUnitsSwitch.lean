module

public import VerifierCircuit.Proof.FinishWhirUUnitsMux
import all VerifierCircuit.Proof.FinishWhirUClassesReach
import Batteries.Control.Lemmas

/-! # Switched steps keep the unit selectors reaching held words

The selection of two sponges moves each held word of the new sponge to a held word, and lanes 18 and 21 of the output
are selected lanes, lane 18 first (`sponge_units`). A switched step whose step renews lanes 18 and 21 then makes its
selector read twice (`switched_units`): the old lanes are allocated before the step and the new ones are fresh, so the
groups of lanes 18 to 20 and 21 to 23 differ on both sides, and the selection of each reads the selector by a gate of
its own. A step that appends a pending value and does not duplex has no run, since the selection of the sponge guards
equal tags. A switched step whose step keeps the units, at a selector of a unit before it, keeps the selector read
twice (`switched_units_held`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.Field Spec.VerifierCircuit
attribute [local instance] unitsInvariant
variable {W : Word → Prop}

/-- Each run of `readIf` is a run of its step from a transcript with the same sponge and units, and it appends the unit
of the step with the selector. -/
theorem readIf_units {α : Type} {sel : Val} {step : Walk α} {tr u : Transcript} {s t : Builder} {x : α}
    (run : ((Transcript.readIf sel step).run tr).run s = some ((x, u), t)) :
    ∃ tr' u', (step.run tr').run s = some ((x, u'), t) ∧ tr'.sponge = tr.sponge ∧ tr'.units = tr.units ∧
      u.sponge = u'.sponge ∧ u.units = u'.units.push (tr.front.size, u'.front.size, sel) := by
  rw [readIf_run] at run
  obtain ⟨⟨⟨y, v⟩, b⟩, hr, e⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  split at hr
  · exact ⟨tr, v, hr, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨⟨z, w⟩, c⟩, hz, e⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨_, w, hz, rfl, rfl, rfl, rfl⟩

/-- The selection of two sponges with pending values of cells, at a selector that is not a constant, from an allocated
builder where the old lanes 18 and 21 are allocated: the pending values stay cells, one for each pending value of the
first, no challenge is retained where the second has none, each held word of the first reaches a held word of the
output, and lanes 18 and 21 of the output are selected lanes. -/
theorem sponge_units {s t : Builder} {sel : Val} {on keep sp : Sponge} (one : sel ≠ .constant 1)
    (zero : sel ≠ .constant 0) (forest : AllocationForest s) (hon : PendingCells s on.pending)
    (hkeep : PendingCells s keep.pending) (bound : ∀ n ∈ unitLanes, keep.state[n] < s.values.size)
    (run : (Mux.mux on sel keep).run s = some (sp, t)) :
    UnitsGrowth s t ∧ PendingCells t sp.pending ∧ sp.pending.length = on.pending.length ∧
      (keep.ground = none → sp.ground = none) ∧ (∀ j, Held s on j → Reaches t (Held t sp) j) ∧
      SelectedLanes sel s t on.state keep.state sp.state := by
  have g : UnitsGrowth s t := KeepsPorts.eq (inv := unitsInvariant) (Mux.sponge_ports _ _ _) run
  have ground := (Mux.sponge_run run).2.2
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨_, s₁⟩, g₁, r₁⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, s₂⟩, g₂, r₂⟩ := Option.bind_eq_some_iff.mp r₁
  obtain ⟨⟨ps, s₃⟩, hp, r₃⟩ := Option.bind_eq_some_iff.mp r₂
  obtain ⟨⟨state, s₄⟩, hv, r₄⟩ := Option.bind_eq_some_iff.mp r₃
  obtain ⟨e₁, tags⟩ := guard_run g₁
  obtain ⟨e₂, -⟩ := guard_run g₂
  subst s₁ s₂
  have len : on.pending.length = keep.pending.length := by simpa using congrArg List.length tags
  have z₃ : UnitsGrowth s s₃ := KeepsPorts.eq (inv := unitsInvariant)
    (keepPorts_list (m := Build) _ fun _ => KeepsPorts.bind (mux_ports _ _ _) fun _ => KeepsPorts.pure _) hp
  have z₄ : UnitsGrowth s₃ s₄ := KeepsPorts.eq (inv := unitsInvariant) (Mux.vector_ports _ _ _) hv
  have last : sp.pending = ps ∧ sp.state = state ∧ UnitsGrowth s₄ t := by
    split at r₄
    · rename_i a b _ _
      obtain ⟨⟨_, s₅⟩, hm, r₅⟩ := Option.bind_eq_some_iff.mp r₄
      cases r₅
      change StateT.run (some <$> mux sel a b) s₄ = _ at hm
      rw [StateT.run_map] at hm
      cases h : (mux sel a b).run s₄ with
      | none => simp [h] at hm
      | some p =>
        simp only [h, Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]
        exact ⟨rfl, rfl, KeepsPorts.eq (inv := unitsInvariant) (mux_ports _ _ _) h⟩
    · cases r₄
      exact ⟨rfl, rfl, unitsInvariant.refl _⟩
  obtain ⟨hps, hst, z₅⟩ := last
  obtain ⟨-, hz, hl, back⟩ := pending_mux one zero _ _ len hon hkeep hp
  have lanes : SelectedLanes sel s t on.state keep.state sp.state := by
    rw [hst]
    obtain ⟨u, le, gu, lane, lane'⟩ := vector_lanes one zero (z₃.1.allocationForest forest)
      ((bound 18 (by decide)).trans_le z₃.1.size) ((bound 21 (by decide)).trans_le z₃.1.size) hv
    exact SelectedLanes.grow ⟨u, z₃.1.size.trans le, gu, lane.grow z₃.1.size (unitsInvariant.refl _), lane'⟩ z₅
  refine ⟨g, hps ▸ hz.grow (z₄.trans z₅).1.size, by simp [hps, hl], ground, fun j hj => ?_, lanes⟩
  rcases hj with (cover | ⟨d, k, mem, hj⟩) | ⟨n, hn, rfl⟩
  · exact .here (.inl (.inl (g.1.covered cover)))
  · exact (back j ⟨d, k, mem, hj⟩).move (z₄.trans z₅).1.gates fun w ⟨o, k', m', hw⟩ =>
      .here (.inl (.inr ⟨o, k', hps ▸ m', hw⟩))
  · rcases lanes.lane n hn with ⟨same, e⟩ | ⟨-, -, -, reach, -⟩
    · exact .here (.inr ⟨n, hn, by rw [e, same]⟩)
    · exact (reach _ (.inl rfl)).move (fun _ => id) fun _ e => .here (.inr ⟨n, hn, e⟩)

private theorem calm_of {V : Word → Prop} {m : Nat} {s : Builder} {t t' : Transcript} (h : UnitsCalm V m s t)
    (sponge : t'.sponge = t.sponge) (units : t'.units = t.units) : UnitsCalm V m s t' := by
  obtain ⟨⟨⟨forest, queue, pending, lanes, cells, words⟩, above⟩, ground⟩ := h
  exact ⟨⟨⟨forest, sponge ▸ queue, sponge ▸ pending, sponge ▸ lanes, units ▸ sponge ▸ cells,
    sponge ▸ words⟩, sponge ▸ above⟩, sponge ▸ ground⟩

/-- The end of a switched step at a selector that is not a constant: from the end of the step, the selection of the
sponge and the selection of the output, with the new unit, whose selector cells are read twice. -/
private theorem switched_end {α : Type} [Mux α] {m : Nat} {sel : Val} {keep x y : α} {s c d t : Builder}
    {tr v' : Transcript} {sp : Sponge} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (hq : UnitsCalm W m s tr) (hc : UnitsCalm W m c v') (g : UnitsGrowth s c)
    (hs : (Mux.mux v'.sponge sel tr.sponge).run c = some (sp, d)) (ho : (Mux.mux y sel keep).run d = some (x, t))
    (each : ∀ a, @KeepsPorts unitsInvariant _ (Mux.mux a sel keep))
    (selected : (∀ j, ReadTwice c v'.sponge j → ReadTwice d sp j) →
      SelectedLanes sel c d v'.sponge.state tr.sponge.state sp.state → ∀ j, SelectorCell sel j → ReadTwice d sp j)
    (front : Nat) :
    UnitsCalm (fun j => W j ∨ SelectorCell sel j) m t
      {v' with sponge := sp, units := v'.units.push (tr.front.size, front, sel)} := by
  obtain ⟨gs, pending, len, ground, held, lanes⟩ := sponge_units one zero hc.1.1.forest hc.1.1.pending
    (hq.1.1.pending.grow g.1.size) (fun n hn => (hq.1.1.lanes n hn).1.trans_le g.1.size) hs
  have go : UnitsGrowth d t := KeepsPorts.eq (inv := unitsInvariant) (each y) ho
  have moved (j : Word) (r : ReadTwice c v'.sponge j) : ReadTwice t sp j :=
    (r.move gs.1.gates held).move go.1.gates fun _ hk => .here (hk.grow go.1)
  have reach := selected (fun _ r => r.move gs.1.gates held) lanes
  have grd : sp.ground = none := ground hq.2
  have bound (n : Fin 25) (hn : n ∈ unitLanes) :
      (sp.state[n] < t.values.size ∧ Uncached t sp.state[n]) ∧ m ≤ sp.state[n] := by
    rcases lanes.lane n hn with ⟨-, same⟩ | ⟨fresh, lt, un, -⟩
    · rw [same]
      exact ⟨hq.1.1.lanes.grow ((g.trans gs).trans go) n hn, hq.1.2 n hn⟩
    · exact ⟨⟨lt.trans_le go.1.size, un.grow go lt⟩,
        (hq.1.2 n hn).trans ((hq.1.1.lanes n hn).1.le.trans (g.1.size.trans fresh))⟩
  have cell (j : Word) (hj : SelectorCell sel j) : ReadTwice t sp j :=
    (reach j hj).move go.1.gates fun _ hk => .here (hk.grow go.1)
  refine ⟨⟨⟨(gs.trans go).1.allocationForest hc.1.1.forest,
    ⟨by rw [len]; exact hc.1.1.queue.rate, fun h => absurd grd h⟩,
    pending.grow go.1.size, fun n hn => (bound n hn).1, fun u hu c' hc' j hj => ?_, fun j hj => ?_⟩,
    fun n hn => (bound n hn).2⟩, grd⟩
  · rcases Array.mem_push.mp hu with old | rfl
    · exact moved j (hc.1.1.units u old c' hc' j hj)
    · exact cell j ⟨c', hc', hj⟩
  · rcases hj with hj | hj
    · exact moved j (hc.1.1.words j hj)
    · exact cell j hj

/-- A switched step keeps `UnitsCalm` where its step does and renews lanes 18 and 21 from no retained challenge, or
changes the number of pending values. The selections of lanes 18 to 20 and 21 to 23 then read the selector, so its
cells are read twice. -/
theorem switched_units {α : Type} [Mux α] (m : Nat) (sel : Val) (keep : α) {step : Walk α} (grows : PortsKept step)
    (h : ∀ m, WalkPost (UnitsCalm W m) (UnitsCalm W m) step)
    (renew : Renews W step)
    (each : ∀ a, @KeepsPorts unitsInvariant _ (Mux.mux a sel keep)) :
    WalkPost (UnitsCalm W m) (UnitsCalm (fun j => W j ∨ SelectorCell sel j) m)
      (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  have none (c : E) : ∀ j, W j ∨ SelectorCell (.constant c) j → W j :=
    fun _ hj => hj.elim id fun ⟨_, hc, _⟩ => by simp [Val.constant] at hc
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact ((h m).run hq run).weaken (none 1)
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq.weaken (none 0)
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, units, sponge', units'⟩ := readIf_units hr
  have start := calm_of hq sponge units
  have hc := (h m).run start r
  have g : UnitsGrowth s c := KeepsPorts.eq (inv := unitsInvariant) (grows tr') r
  rw [sponge'] at hs
  have fresh : LanesAbove s.values.size v'.sponge := by
    have tags := (Mux.sponge_run hs).1
    rcases (renew s.values.size tr.sponge.pending.length).run
      ⟨⟨⟨⟨start.1.1, fun _ _ => Nat.zero_le _⟩, start.2⟩, le_rfl⟩, by rw [sponge]⟩ r with h | h
    · exact h
    · exact absurd (by simpa using congrArg List.length tags) h
  have renewed {n : Fin 25} (hn : n ∈ unitLanes) {r t' : Builder} {z : Word}
      (lane : SelectedLane sel r t' v'.sponge.state[n] tr.sponge.state[n] z) :
      r.values.size ≤ z ∧ z < t'.values.size ∧ ∀ i, SelectorCell sel i → ∃ g ∈ t'.circuit.gates,
        (i ∈ g.a.toList ∨ i ∈ g.b.toList ∨ i ∈ g.c.toList) ∧ r.values.size ≤ g.d[0] ∧ g.d[0] < z ∧
          Reaches t' (· = z) g.d[0] := by
    rcases lane with ⟨same, -⟩ | ⟨lo, hi, -, -, cells⟩
    · exact absurd (same ▸ fresh n hn) (Nat.not_le.mpr (hq.1.1.lanes n hn).1)
    · exact ⟨lo, hi, cells⟩
  have result := switched_end one zero hq hc g hs ho each (fun _ ⟨u, _, gu, lane, lane'⟩ j hj => by
    obtain ⟨-, hi, cells⟩ := renewed (n := 18) (by decide) lane
    obtain ⟨-, -, cells'⟩ := renewed (n := 21) (by decide) lane'
    obtain ⟨r, hr, read, -, up, out⟩ := cells j hj
    obtain ⟨r', hr', read', low', -, out'⟩ := cells' j hj
    exact ⟨r, gu.1.gates _ hr, r', hr', up.trans (hi.trans_le low'), read, read',
      out.move gu.1.gates fun _ e => .here (.inr ⟨18, by decide, e⟩),
      out'.move (fun _ => id) fun _ e => .here (.inr ⟨21, by decide, e⟩)⟩) v'.front.size
  exact calm_of result rfl (by simp [units'])

/-- A switched step at a selector whose cells are words of `W` keeps `UnitsCalm` where its step does. -/
theorem switched_units_held {α : Type} [Mux α] (m : Nat) (sel : Val) (keep : α) {step : Walk α}
    (known : ∀ j, SelectorCell sel j → W j) (grows : PortsKept step)
    (h : ∀ m, WalkPost (UnitsCalm W m) (UnitsCalm W m) step)
    (each : ∀ a, @KeepsPorts unitsInvariant _ (Mux.mux a sel keep)) :
    WalkPost (UnitsCalm W m) (UnitsCalm W m) (Transcript.switched sel keep step) := by
  constructor; intro s b tr u x hq run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact (h m).run hq run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact hq
  obtain ⟨y, v, c, sp, d, hr, hs, ho, rfl⟩ := switched_run one zero run
  obtain ⟨tr', v', r, sponge, units, sponge', units'⟩ := readIf_units hr
  have start := calm_of hq sponge units
  have hc := (h m).run start r
  have g : UnitsGrowth s c := KeepsPorts.eq (inv := unitsInvariant) (grows tr') r
  rw [sponge'] at hs
  have result := switched_end one zero hq hc g hs ho each
    (fun held _ j hj => held j (hc.1.1.words j (known j hj))) v'.front.size
  exact calm_of (result.weaken fun j hj => .inl hj) rfl (by simp [units'])

end VerifierCircuit.Proof
