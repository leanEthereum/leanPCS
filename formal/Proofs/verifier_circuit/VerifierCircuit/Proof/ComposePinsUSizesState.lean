module

public import VerifierCircuit.Proof.ComposePinsUCore
import Batteries.Control.Lemmas

/-! # Steps of recorder actions and of actions on a state over the recorder

The recorder steps of a phase chain with `BSteps`. `SSteps` is `BSteps` of the run of a state action from one state,
with a property of the output and the end state. The order of the kappas and the placements are such states.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.VerifierCircuit

section
variable {α β : Type} {old : List Word} {s₀ s : Builder} {R : Builder → α → Prop}

/-- A pure step keeps the builder. -/
theorem BSteps.pure {x : α} (h : R s x) : BSteps old s₀ s (Pure.pure x) R := by
  rintro _ _ ⟨⟩ r; exact ⟨r,Nat.le_refl _,h⟩

/-- Steps chain through a bind. -/
theorem BSteps.bind {f : Build α} {g : α → Build β} {Q : Builder → β → Prop} (hf : BSteps old s₀ s f R)
    (hg : ∀ u x, s.parent.size ≤ u.parent.size → R u x → BSteps old s₀ u (g x) Q) : BSteps old s₀ s (f >>= g) Q := by
  intro y t run r
  obtain ⟨x,u,h1,h2⟩ := build_bind run
  obtain ⟨r1,le1,hx⟩ := hf _ _ h1 r
  obtain ⟨r2,le2,hy⟩ := hg u x le1 hx _ _ h2 r1
  exact ⟨r2,Nat.le_trans le1 le2,hy⟩

/-- A step may assume that its start is not older than `s₀`. -/
theorem BSteps.of_size {f : Build α} (h : s₀.parent.size ≤ s.parent.size → BSteps old s₀ s f R) :
    BSteps old s₀ s f R :=
  fun x t run r => h r.size x t run r

/-- A walk step may assume that its start is not older than `s₀`. -/
theorem Steps.of_size {tr : Transcript} {f : Walk α} (h : s₀.parent.size ≤ s.parent.size → Steps old s₀ s tr f R) :
    Steps old s₀ s tr f R :=
  fun x tr' t run r g => h r.size x tr' t run r g

/-- A step ends with each consequence of its end property. -/
theorem BSteps.mono {f : Build α} {R' : Builder → α → Prop} (h : BSteps old s₀ s f R) (imp : ∀ t x, R t x → R' t x) :
    BSteps old s₀ s f R' :=
  fun _ _ run r => let ⟨r',le,hx⟩ := h _ _ run r; ⟨r',le,imp _ _ hx⟩

/-- A map over a list of steps ends with the property of each output. -/
theorem BSteps.list {xs : List β} {f : β → Build α} (Rg : ∀ {u v y}, u.parent.size ≤ v.parent.size → R u y → R v y)
    (step : ∀ u x, x ∈ xs → s.parent.size ≤ u.parent.size → BSteps old s₀ u (f x) R) :
    BSteps old s₀ s (xs.mapM f) fun t ys => ∀ y ∈ ys, R t y := by
  induction xs generalizing s with
  | nil => exact BSteps.pure fun _ h => absurd h List.not_mem_nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine BSteps.bind (step s x (by simp) (Nat.le_refl _)) fun u y le hy => ?_
    refine BSteps.bind (ih fun u' x' m le' => step u' x' (by simp [m]) (Nat.le_trans le le'))
      fun u' ys le' hys => BSteps.pure ?_
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Rg le' hy
    · exact hys z m

/-- A loop over a list keeps an invariant of its state. -/
theorem BSteps.loop {xs : List β} {a : α} {f : β → α → Build (ForInStep α)} (h0 : R s a)
    (step : ∀ u x b, x ∈ xs → s.parent.size ≤ u.parent.size → R u b → BSteps old s₀ u (f x b) fun t r =>
      R t r.value) :
    BSteps old s₀ s (forIn xs a f) R := by
  induction xs generalizing s a with
  | nil => exact BSteps.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine BSteps.bind (step s y a (by simp) (Nat.le_refl _) h0) fun u r le hr => ?_
    cases r with
    | done b => exact BSteps.pure hr
    | yield b => exact ih hr fun u' x b' m le' hb' => step u' x b' (by simp [m]) (Nat.le_trans le le') hb'

end

section
variable {σ α β : Type} {old : List Word} {s₀ s : Builder} {p : σ} {R : Builder → α → σ → Prop}

/-- A state action from the state `p` keeps the reach and ends with `R` of its output and end state. -/
abbrev SSteps (old : List Word) (s₀ s : Builder) (p : σ) (f : StateT σ Build α) (R : Builder → α → σ → Prop) : Prop :=
  BSteps old s₀ s (f.run p) fun t r => R t r.1 r.2

/-- A pure state action keeps the builder and the state. -/
theorem SSteps.pure {x : α} (h : R s x p) : SSteps old s₀ s p (Pure.pure x) R := BSteps.pure h

/-- State steps chain through a bind. -/
theorem SSteps.bind {f : StateT σ Build α} {g : α → StateT σ Build β} {Q : Builder → β → σ → Prop}
    (hf : SSteps old s₀ s p f R)
    (hg : ∀ u x p', s.parent.size ≤ u.parent.size → R u x p' → SSteps old s₀ u p' (g x) Q) :
    SSteps old s₀ s p (f >>= g) Q := by
  show BSteps _ _ _ ((f >>= g).run p) _
  rw [StateT.run_bind]
  exact BSteps.bind hf fun u r le h => hg u r.1 r.2 le h

/-- A lifted recorder step keeps the state. -/
theorem SSteps.lift {f : Build α} (h : BSteps old s₀ s f fun t x => R t x p) :
    SSteps old s₀ s p (StateT.lift f) R := by
  show BSteps _ _ _ ((StateT.lift f).run p) _
  rw [StateT.run_lift]
  exact BSteps.bind h fun _ _ _ hx => BSteps.pure hx

/-- A lifted option keeps the builder and the state. -/
theorem SSteps.option {x : Option α} (h : ∀ a, x = some a → R s a p) :
    SSteps old s₀ s p (StateT.lift (StateT.lift x : Build α)) R :=
  SSteps.lift fun a t run r => by
    obtain ⟨e,rfl⟩ := option_run run
    exact ⟨r,Nat.le_refl _,h a e⟩

/-- A read of the state passes the state on. -/
theorem SSteps.get {g : σ → StateT σ Build β} {Q : Builder → β → σ → Prop} (h : SSteps old s₀ s p (g p) Q) :
    SSteps old s₀ s p (MonadState.get >>= g) Q := h

/-- A change of the state keeps the builder. -/
theorem SSteps.modify {f : σ → σ} {Q : Builder → PUnit → σ → Prop} (h : Q s PUnit.unit (f p)) :
    SSteps old s₀ s p (modify f) Q := BSteps.pure h

/-- A map over a list of state steps keeps an invariant of the state. -/
theorem SSteps.list {xs : List α} {f : α → StateT σ Build β} (P : Builder → σ → Prop) {Q : Builder → β → Prop}
    (Qg : ∀ {u v y}, u.parent.size ≤ v.parent.size → Q u y → Q v y) (h0 : P s p)
    (step : ∀ u x p', x ∈ xs → s.parent.size ≤ u.parent.size → P u p' →
      SSteps old s₀ u p' (f x) fun t y p'' => Q t y ∧ P t p'') :
    SSteps old s₀ s p (xs.mapM f) fun t ys p' => (∀ y ∈ ys, Q t y) ∧ P t p' := by
  induction xs generalizing s p with
  | nil => exact SSteps.pure ⟨fun _ m => absurd m List.not_mem_nil,h0⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine SSteps.bind (step s x p (by simp) (Nat.le_refl _) h0) fun u y p' le ⟨hy,hp⟩ => ?_
    refine SSteps.bind (ih hp fun u' x' p'' m le' h => step u' x' p'' (by simp [m]) (Nat.le_trans le le') h)
      fun u' ys p'' le' ⟨hys,hp'⟩ => SSteps.pure ⟨fun z m => ?_,hp'⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact Qg le' hy
    · exact hys z m

/-- A loop of state steps over a list keeps an invariant. -/
theorem SSteps.loop {xs : List β} {a : α} {f : β → α → StateT σ Build (ForInStep α)} (h0 : R s a p)
    (step : ∀ u x b p', x ∈ xs → s.parent.size ≤ u.parent.size → R u b p' →
      SSteps old s₀ u p' (f x b) fun t r p'' => R t r.value p'') :
    SSteps old s₀ s p (forIn xs a f) R := by
  induction xs generalizing s a p with
  | nil => exact SSteps.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine SSteps.bind (step s y a p (by simp) (Nat.le_refl _) h0) fun u r p' le hr => ?_
    cases r with
    | done b => exact SSteps.pure hr
    | yield b => exact ih hr fun u' x b' p'' m le' hb' => step u' x b' p'' (by simp [m]) (Nat.le_trans le le') hb'

/-- A loop of state steps over a range keeps an invariant. -/
theorem SSteps.range (rg : Std.Legacy.Range) {a : α} {f : Nat → α → StateT σ Build (ForInStep α)} (h0 : R s a p)
    (step : ∀ u x b p', s.parent.size ≤ u.parent.size → R u b p' →
      SSteps old s₀ u p' (f x b) fun t r p'' => R t r.value p'') :
    SSteps old s₀ s p (forIn rg a f) R := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact SSteps.loop h0 fun u x b p' _ le hb => step u x b p' le hb

/-- A fold of state steps over a list keeps an invariant. -/
theorem SSteps.fold {xs : List β} {a : α} {f : α → β → StateT σ Build α} (h0 : R s a p)
    (step : ∀ u b x p', x ∈ xs → s.parent.size ≤ u.parent.size → R u b p' → SSteps old s₀ u p' (f b x) R) :
    SSteps old s₀ s p (xs.foldlM f a) R := by
  induction xs generalizing s a p with
  | nil => exact SSteps.pure h0
  | cons y ys ih =>
    rw [List.foldlM_cons]
    exact SSteps.bind (step s a y p (by simp) (Nat.le_refl _) h0) fun u b p' le hb =>
      ih hb fun u' b' x p'' m le' hb' => step u' b' x p'' (by simp [m]) (Nat.le_trans le le') hb'

/-- A step that performs no join keeps the state. -/
theorem SSteps.late {f : Build α} {Q : Builder → α → Prop} (qf : Quietly f)
    (h : Ends (LateOk s₀.parent.size) s f Q) :
    SSteps old s₀ s p (StateT.lift f) fun t x p' => p' = p ∧ Q t x :=
  SSteps.lift ((BSteps.lateQ qf h).mono fun _ _ h => ⟨rfl,h.2⟩)

/-- A lifted step that performs no join keeps the state and gives the quiet step of the builder. -/
theorem SSteps.quiet {f : Build α} {Q : Builder → α → Prop} (qf : Quietly f)
    (h : ∀ x t, f.run s = some (x,t) → PinState s → Q t x) :
    SSteps old s₀ s p (StateT.lift f) fun t x p' => p' = p ∧ Quiet s t ∧ Q t x :=
  SSteps.lift ((BSteps.lateQ qf fun x t run st _ => h x t run st).mono fun _ _ h => ⟨rfl,h⟩)

/-- A loop whose steps all continue keeps an invariant that counts the steps. -/
theorem SSteps.count {xs : List β} {a : α} {f : β → α → StateT σ Build (ForInStep α)}
    (R : Nat → Builder → α → σ → Prop) (h0 : R 0 s a p)
    (step : ∀ i (hi : i < xs.length) u b p', s.parent.size ≤ u.parent.size → R i u b p' →
      SSteps old s₀ u p' (f xs[i] b) fun t r p'' => (∃ b', r = .yield b') ∧ R (i + 1) t r.value p'') :
    SSteps old s₀ s p (forIn xs a f) (R xs.length) := by
  induction xs generalizing s a p R with
  | nil => exact SSteps.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine SSteps.bind (step 0 (by simp) s a p (Nat.le_refl _) h0) fun u r p' le ⟨⟨b,e⟩,hr⟩ => ?_
    subst e
    exact ih (fun i => R (i + 1)) hr fun i hi u' b' p'' le' h =>
      step (i + 1) (by simp; omega) u' b' p'' (Nat.le_trans le le') h

end

end VerifierCircuit.Proof.Pins.Front
