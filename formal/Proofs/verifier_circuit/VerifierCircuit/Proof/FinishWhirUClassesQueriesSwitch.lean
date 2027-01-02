module

public import VerifierCircuit.Proof.FinishWhirUClassesLastRound
public import VerifierCircuit.Proof.SwitchClasses
import VerifierCircuit.Proof.FinishComputedRounds
import VerifierCircuit.Proof.FinishComputedTranscript

/-! # Copy classes of the switched steps and the samples of WHIR

A switched step keeps the classes of the input words where its step does (`InputWalk.switched`). `InputWalk.carry`,
`InputWalk.bindWith` and `InputWalk.afterQuietWith` carry a predicate of the builder that the growth keeps. The
selection of two sponges keeps a ready queue with no retained challenge (`mux_queue`). A sample from a ready queue is a
data value with no offset where the retained challenge is one, and so is a switched sample (`sample_classes`,
`switchedSample_classes`). The selection of a value with no offset against zero is a data value with no offset at each
selector that is not the constant one (`computed_muxZero`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- A run of a builder step from `s` extends the recording, keeps the classes of the input words and ends in `P`. -/
structure InputRun {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run {x t} : f.run s = some (x, t) → RecordingGrowth s t ∧ InputClassesKept s t ∧ P x t

namespace InputRun

variable {α β : Type} {s : Builder}

theorem pure {x : α} {P : α → Builder → Prop} (h : P x s) : InputRun s (Pure.pure x) P :=
  ⟨fun r => by cases r; exact ⟨growthInvariant.refl _, fun _ _ => id, h⟩⟩

theorem bind {f : Build α} {g : α → Build β} {P : α → Builder → Prop} {Q : β → Builder → Prop}
    (h : InputRun s f P) (next : ∀ x b, RecordingGrowth s b → P x b → InputRun b (g x) Q) :
    InputRun s (f >>= g) Q := by
  constructor; intro y t run
  rw [StateT.run_bind] at run
  obtain ⟨⟨x, b⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨g₁, k₁, p⟩ := h.run first
  obtain ⟨g₂, k₂, q⟩ := (next x b g₁ p).run rest
  exact ⟨growthInvariant.trans g₁ g₂, k₁.trans g₁ k₂, q⟩

/-- A step that keeps the ports and performs no join keeps the classes. -/
theorem quiet {f : Build α} {P : α → Builder → Prop} (hs : ForestReady s) (keep : KeepsPorts f)
    (q : Pins.Quietly f) (h : ∀ {x t}, f.run s = some (x, t) → P x t) : InputRun s f P :=
  ⟨fun r => let ⟨g, k⟩ := ClassAction.quiet keep q hs r; ⟨g, fun j _ => k j, h r⟩⟩

/-- `mapM` keeps the classes where each step does from each later builder. -/
theorem mapM (xs : List α) (f : α → Build β) (Q : β → Builder → Prop) (hs : ForestReady s)
    (grow : ∀ {y b c}, Q y b → ForestReady b → RecordingGrowth b c → Q y c)
    (step : ∀ x ∈ xs, ∀ b, ForestReady b → RecordingGrowth s b → InputRun b (f x) Q) :
    InputRun s (xs.mapM f) (fun ys b => ∀ y ∈ ys, Q y b) := by
  induction xs generalizing s with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs (growthInvariant.refl s)).bind fun y b g hy => ?_
    refine (ih (g.forest hs) fun z m c hc gc => step z (.tail _ m) c hc (growthInvariant.trans g gc)).bind
      fun ys c gc hys => ?_
    exact .pure (List.forall_mem_cons.mpr ⟨grow hy (g.forest hs) gc, hys⟩)

end InputRun

/-- A builder step in the walk keeps the transcript. -/
theorem InputWalk.ofRun {α : Type} {s : Builder} {tr : Transcript} {f : Build α} {P : α → Builder → Prop}
    (h : InputRun s f P) : InputWalk s tr (liftM f) (fun x u b => u = tr ∧ P x b) := by
  constructor; intro x u b run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨a, v⟩, first, last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  obtain ⟨g, k, p⟩ := h.run first
  exact ⟨g, k, rfl, p⟩

/-- `mapM` keeps the classes where each step does and keeps `I`. Each output has `Q`, and each step carries `Q` of the
earlier outputs to its end. -/
theorem InputWalk.mapM {α β : Type} (xs : List α) (f : α → Walk β) {s : Builder} {tr : Transcript}
    (I : Transcript → Builder → Prop) (Q : β → Transcript → Builder → Prop) (hs : ForestReady s) (start : I tr s)
    (step : ∀ x ∈ xs, ∀ u b, ForestReady b → RecordingGrowth s b → I u b →
      InputWalk b u (f x) (fun y v c => I v c ∧ Q y v c ∧ ∀ z, Q z u b → Q z v c)) :
    InputWalk s tr (xs.mapM f) (fun ys u b => I u b ∧ (∀ y ∈ ys, Q y u b) ∧ ∀ z, Q z tr s → Q z u b) := by
  induction xs generalizing s tr with
  | nil => exact InputWalk.pure ⟨start, by simp, fun _ => id⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) tr s hs (growthInvariant.refl s) start).bind fun y u b g ⟨i, q, tq⟩ => ?_
    refine (ih (g.forest hs) i fun z m v c hc gc => step z (.tail _ m) v c hc (growthInvariant.trans g gc)).bind
      fun ys v c g' ⟨i', hys, tq'⟩ => InputWalk.pure ⟨i', List.forall_mem_cons.mpr ⟨tq' y q, hys⟩,
        fun z h => tq' z (tq z h)⟩

/-- A walk carries `R` of the builder to its end, where the growth keeps `R`. -/
theorem InputWalk.carry {α : Type} {s : Builder} {tr : Transcript} {f : Walk α} {P : α → Transcript → Builder → Prop}
    {R : Builder → Prop} (stable : ∀ {a b}, R a → ForestReady a → RecordingGrowth a b → InputClassesKept a b → R b)
    (hs : ForestReady s) (r : R s) (h : InputWalk s tr f P) : InputWalk s tr f (fun x u b => R b ∧ P x u b) :=
  ⟨fun run => let ⟨g, kept, p⟩ := h.run run; ⟨g, kept, stable r hs g kept, p⟩⟩

/-- A bind that carries `R` of the builder, where the growth keeps `R`. -/
theorem InputWalk.bindWith {α β : Type} {s : Builder} {tr : Transcript} {f : Walk α} {k : α → Walk β}
    {P : α → Transcript → Builder → Prop} {Q : β → Transcript → Builder → Prop} {R : Builder → Prop}
    (stable : ∀ {a b}, R a → ForestReady a → RecordingGrowth a b → InputClassesKept a b → R b) (hs : ForestReady s)
    (r : R s) (h : InputWalk s tr f P) (next : ∀ x u b, RecordingGrowth s b → R b → P x u b → InputWalk b u (k x) Q) :
    InputWalk s tr (f >>= k) Q :=
  (h.carry stable hs r).bind fun x u b g ⟨rb, p⟩ => next x u b g rb p

/-- A quiet builder step that carries `R` of the builder, where the growth keeps `R`. -/
theorem InputWalk.afterQuietWith {α β : Type} {s : Builder} {tr : Transcript} {f : Build α} {k : α → Walk β}
    {P : β → Transcript → Builder → Prop} {R : Builder → Prop}
    (stable : ∀ {a b}, R a → ForestReady a → RecordingGrowth a b → InputClassesKept a b → R b) (hs : ForestReady s)
    (r : R s) (keep : KeepsPorts f) (q : Pins.Quietly f)
    (next : ∀ x b, RecordingGrowth s b → R b → f.run s = some (x, b) → InputWalk b tr (k x) P) :
    InputWalk s tr (liftM f >>= k) P :=
  (InputWalk.quietLift hs keep q (P := fun x u b => u = tr ∧ f.run s = some (x, b)) fun run => ⟨rfl, run⟩).bindWith
    stable hs r fun x _ b g rb ⟨e, run⟩ => e ▸ next x b g rb run

/-- A lift of an option to the walk goes on with its value. -/
theorem InputWalk.option {α β : Type} {s : Builder} {tr : Transcript} {o : Option α} {k : α → Walk β}
    {P : β → Transcript → Builder → Prop} (next : ∀ a, o = some a → InputWalk s tr (k a) P) :
    InputWalk s tr (liftM o >>= k) P := by
  cases o with
  | none => exact ⟨fun run => nomatch run⟩
  | some a => exact next a rfl

/-- A switched step keeps the classes of the input words where its step does at each transcript with its sponge. The
post of the step at the constant one, the kept value at the constant zero, and otherwise the post of the step after
the selection of the output and of the sponge give the post of the switched step. -/
theorem InputWalk.switched {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} {s : Builder}
    {tr : Transcript} {P Q : α → Transcript → Builder → Prop} (hs : ForestReady s)
    (each : ∀ a, ClassAction (Mux.mux a sel keep)) (body : ∀ tr', tr'.sponge = tr.sponge → InputWalk s tr' step P)
    (one : sel = .constant 1 → ∀ x u b, P x u b → Q x u b) (zero : sel = .constant 0 → Q keep tr s)
    (select : sel ≠ .constant 1 → sel ≠ .constant 0 → ∀ x v c sp d y t u, RecordingGrowth s c → P x v c →
      (Mux.mux v.sponge sel tr.sponge).run c = some (sp, d) → (Mux.mux x sel keep).run d = some (y, t) →
      u.sponge = sp → Q y u t) :
    InputWalk s tr (Transcript.switched sel keep step) Q := by
  constructor; intro y u t run
  by_cases h1 : sel = .constant 1
  · subst h1; rw [switched_one] at run
    obtain ⟨g, k, p⟩ := (body tr rfl).run run
    exact ⟨g, k, one rfl _ _ _ p⟩
  by_cases h0 : sel = .constant 0
  · subst h0; rw [switched_zero] at run; cases run
    exact ⟨growthInvariant.refl s, fun _ _ => id, zero rfl⟩
  obtain ⟨x, v, c, sp, d, hr, hsp, ho, rfl⟩ := switched_run h1 h0 run
  obtain ⟨tr', v', r, sponge, -, sponge', -⟩ := readIf_step hr
  obtain ⟨g₁, k₁, p⟩ := (body tr' sponge).run r
  have hc := g₁.forest hs
  rw [sponge'] at hsp
  obtain ⟨g₂, k₂⟩ := ClassAction.quiet (Mux.sponge_ports _ _ _) (Pins.Mux.sponge_quiet _ _ _) hc hsp
  obtain ⟨g₃, k₃⟩ := each x (g₂.forest hc) ho
  exact ⟨growthInvariant.trans g₁ (growthInvariant.trans g₂ g₃), k₁.trans g₁ fun j _ h => k₃ j (k₂ j h),
    select h1 h0 x v' c sp d y t _ g₁ p hsp ho rfl⟩

private theorem mapM_length {α β : Type} (f : α → Build β) :
    ∀ (xs : List α) {s t : Builder} {ys : List β}, (xs.mapM f).run s = some (ys, t) → ys.length = xs.length
  | [], _, _, _, run => by cases run; rfl
  | x :: xs, s, t, ys, run => by
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨y, u⟩, -, rest⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at rest
    obtain ⟨⟨zs, e⟩, tail, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    simp [mapM_length f xs tail]

/-- The selection of two sponges keeps a ready queue of the first and no retained challenge of the second. -/
theorem mux_queue {on keep sp : Sponge} {sel : Val} {s t : Builder} (queue : QueueReady on)
    (clear : keep.ground = none) (run : (Mux.mux on sel keep).run s = some (sp, t)) :
    QueueReady sp ∧ sp.ground = none := by
  have none := (Mux.sponge_run run).2.2 clear
  refine ⟨⟨?_, fun h => absurd none h⟩, none⟩
  simp only [Mux.mux, StateT.run_bind] at run
  obtain ⟨⟨_, s₁⟩, -, r₁⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, s₂⟩, -, r₂⟩ := Option.bind_eq_some_iff.mp r₁
  obtain ⟨⟨ps, s₃⟩, hp, r₃⟩ := Option.bind_eq_some_iff.mp r₂
  obtain ⟨⟨_, s₄⟩, -, r₄⟩ := Option.bind_eq_some_iff.mp r₃
  have len := (mapM_length _ _ hp).trans (List.length_zip ..)
  have pending : sp.pending = ps := by
    split at r₄
    · obtain ⟨⟨_, _⟩, -, r₅⟩ := Option.bind_eq_some_iff.mp r₄; cases r₅; rfl
    · cases r₄; rfl
  rw [pending, len]
  exact (Nat.min_le_left _ _).trans queue.rate

/-- The selection `mux sel on 0` of a value with no offset is a data value with no offset at each selector that is not
the constant one. -/
theorem computed_muxZero {sel on v : Val} {s t : Builder} (one : sel ≠ .constant 1) (zon : on.offset = 0)
    (run : (mux sel on (.constant 0)).run s = some (v, t)) : DataValue t v ∧ v.offset = 0 := by
  unfold mux at run
  by_cases zero : sel = .constant 0
  · simp only [zero, ↓reduceIte] at run; cases run; exact ⟨ComputedVal.none rfl, rfl⟩
  simp only [one, zero, ↓reduceIte, StateT.run_bind] at run
  obtain ⟨⟨d, u⟩, sum, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m, e⟩, product, last⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨rfl, rfl⟩ := Pins.add_none_right sum rfl
  obtain ⟨rfl, rfl⟩ := Pins.add_none_right last rfl
  have zd : on.offset + (Val.constant 0).offset = 0 := by simp [zon, Val.constant]
  refine ⟨?_, by simpa [Val.constant] using (mul_offset_zero sel _ (.inr zd)).run product⟩
  change DataValue t m
  cases hy : on.cells with
  | none =>
    exact computed_mul_right (b := ⟨on.cells, on.offset + (Val.constant 0).offset⟩) zd (ComputedVal.none hy) product
  | some y =>
    cases hx : sel.cells with
    | some x => exact computed_mul_cells (b := ⟨on.cells, on.offset + (Val.constant 0).offset⟩) hx hy product
    | none =>
      rcases Pins.mul_none_left product hx with ⟨absurd, -⟩ | ⟨y', hy', scale⟩
      · simp [hy] at absurd
      obtain ⟨sc, k⟩ := sel
      cases hx
      have k0 : k ≠ 0 := fun h => zero (by rw [h]; rfl)
      have k1 : k ≠ 1 := fun h => one (by rw [h]; rfl)
      simp only [Val.scale, k0, k1, ↓reduceIte, StateT.run_bind] at scale
      obtain ⟨⟨_, _⟩, -, scale⟩ := Option.bind_eq_some_iff.mp scale
      obtain ⟨⟨g, _⟩, gate, done⟩ := Option.bind_eq_some_iff.mp scale
      cases done
      intro z hz; cases hz
      exact fun _ m => ComputedWord.gate gate m

private theorem sampleOffset {s b : Builder} {tr u : Transcript} {v : Val}
    (ground : ∀ c, tr.sponge.ground = some c → c.offset = 0)
    (run : (Transcript.sample.run tr).run s = some ((v, u), b)) : v.offset = 0 := by
  cases h : tr.sponge.ground with
  | none => exact sampleZero h run
  | some c =>
    simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      StateT.run_monadLift, pure_bind, bind_assoc] at run
    obtain ⟨⟨⟨_, _⟩, _⟩, pick, done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    simp only [Sponge.sample, h] at pick
    cases pick
    exact ground c h

/-- A sample from a ready queue whose retained challenge, if any, is a data value with no offset is a data value with
no offset, and it leaves a ready queue with no retained challenge. -/
theorem sample_classes {s : Builder} {tr : Transcript} (hs : ForestReady s) (queue : QueueReady tr.sponge)
    (ground : ∀ c, tr.sponge.ground = some c → DataValue s c ∧ c.offset = 0) :
    InputWalk s tr Transcript.sample
      (fun v u b => DataValue b v ∧ v.offset = 0 ∧ QueueReady u.sponge ∧ u.sponge.ground = none) :=
  InputWalk.quiet hs sample_ports Pins.Transcript.sample_quiet fun run =>
    let ⟨v, clear⟩ := sampled (fun c h => (ground c h).1) run
    ⟨v, sampleOffset (fun c h => (ground c h).2) run, (sample_covers_inputs queue run).1.queue, clear⟩

/-- A switched sample from a ready queue with no retained challenge is a data value with no offset, and it leaves a
ready queue with no retained challenge. -/
theorem switchedSample_classes (sel : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) :
    InputWalk s tr (Transcript.switched sel (Val.constant 0) Transcript.sample)
      (fun v u b => DataValue b v ∧ v.offset = 0 ∧ QueueReady u.sponge ∧ u.sponge.ground = none) := by
  refine InputWalk.switched hs (fun a => Mux.val_classes a sel _)
    (fun tr' e => sample_classes hs (e ▸ queue) fun c h => by rw [e, clear] at h; cases h)
    (fun _ _ _ _ => id) (fun _ => ⟨ComputedVal.none rfl, rfl, queue, clear⟩) ?_
  rintro _ _ x v c sp d y t u g ⟨hx, zx, qv, -⟩ hsp hy e
  have hc := g.forest hs
  have gd := (Mux.sponge_ports _ _ _).eq hsp
  obtain ⟨q, z⟩ := mux_queue qv clear hsp
  exact ⟨(computed_mux (gd.forest hc) (hx.grow hc gd) zx (ComputedVal.none rfl) rfl hy).1,
    (computed_mux (gd.forest hc) (hx.grow hc gd) zx (ComputedVal.none rfl) rfl hy).2, e ▸ q, e ▸ z⟩

end VerifierCircuit.Proof
