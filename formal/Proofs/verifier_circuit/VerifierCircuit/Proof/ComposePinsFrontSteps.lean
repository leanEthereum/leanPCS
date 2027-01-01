module

public import VerifierCircuit.Proof.ComposePinsFrontFresh
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A quiet walk that keeps a transcript without a held challenge. -/
structure Calm {α : Type} (f : Walk α) : Prop where
  quiet : WalkQuietly f
  ground : ∀ tr x tr' s t, (f.run tr).run s = some ((x,tr'),t) → s.parent.size = s.values.size →
    tr.sponge.ground = none → tr'.sponge.ground = none

section
variable {α β : Type}

theorem Calm.pure (x : α) : Calm (Pure.pure x : Walk α) :=
  ⟨WalkQuietly.pure x,by rintro _ _ _ _ _ ⟨⟩ _ g; exact g⟩

theorem Calm.bind {f : Walk α} {g : α → Walk β} (hf : Calm f) (hg : ∀ x, Calm (g x)) : Calm (f >>= g) := by
  refine ⟨WalkQuietly.bind hf.quiet fun x => (hg x).quiet,?_⟩
  intro tr y tr2 s t run size g0
  obtain ⟨x,tr1,u,h1,h2⟩ := walk_bind run
  exact (hg x).ground _ _ _ _ _ h2 ((hf.quiet tr h1 size).values size) (hf.ground _ _ _ _ _ h1 size g0)

theorem Calm.lift {f : Build α} (qf : Quietly f) : Calm (liftM f : Walk α) := by
  refine ⟨WalkQuietly.lift qf,?_⟩
  intro tr x tr' s t run _ g
  obtain ⟨_,rfl⟩ := lift_run run; exact g

theorem Calm.loop {xs : List β} {a : α} {f : β → α → Walk (ForInStep α)} (h : ∀ x b, Calm (f x b)) :
    Calm (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact Calm.pure _
  | cons y ys ih =>
    rw [List.forIn_cons]
    exact Calm.bind (h y a) fun r => by cases r <;> first | exact Calm.pure _ | exact ih

theorem Calm.list {xs : List β} {f : β → Walk α} (h : ∀ x, Calm (f x)) : Calm (xs.mapM f) := by
  induction xs with
  | nil => exact Calm.pure _
  | cons x xs ih => rw [List.mapM_cons]; exact Calm.bind (h x) fun _ => Calm.bind ih fun _ => Calm.pure _

theorem Calm.nextScalar : Calm Transcript.nextScalar := by
  refine ⟨Transcript.nextScalar_quiet,?_⟩
  intro tr x tr' s t run size g
  unfold Transcript.nextScalar at run
  obtain ⟨a,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨_,tr2,s2,h2,k2⟩ := walk_bind k1
  cases k2
  unfold Transcript.next at h1
  obtain ⟨_,ta,_,ha,ka⟩ := walk_bind h1
  obtain ⟨_,tb,_,hb,kb⟩ := walk_bind ka
  obtain ⟨_,tc,_,hc,kc⟩ := walk_bind kb
  cases kc
  rw [observe_ground h2,(word_run hc).2.2.2.2,(word_run hb).2.2.2.2,(word_run ha).2.2.2.2]; exact g

theorem Calm.sample : Calm Transcript.sample :=
  ⟨Transcript.sample_quiet,fun _ _ _ _ _ run size g => (sample_run run size g).2.2.2⟩

theorem Calm.nextScalars (n : Nat) : Calm (Transcript.nextScalars n) :=
  Calm.list fun _ => Calm.nextScalar

end

/-- One step of a proof that a walk is calm. -/
syntax "calm_step" : tactic

macro_rules | `(tactic| calm_step) => `(tactic| with_reducible first
  | apply Calm.nextScalars | apply Calm.nextScalar | apply Calm.sample | apply Calm.word | apply Calm.observe
  | apply Calm.pure
  | apply Calm.loop | apply Calm.range | apply Calm.fold | apply Calm.list | apply Calm.bind | apply Calm.lift
  | quiet_step)

/-- Cells of words from `n` on, or word 0, that are allocated. -/
abbrev Late (n : Nat) : Builder → Ext → Prop := fun s x => Newer n s x ∧ Bound s x

abbrev LateOk (n : Nat) : Builder → Prop := fun s => Up (fun w => w = 0 ∨ n ≤ w) s ∧ True

theorem late_mark (n : Nat) : Mark (LateOk n) (Late n) := (off_mark _).and bound_mark

theorem lateOk {n : Nat} {s : Builder} (h : n ≤ s.parent.size) : LateOk n s := ⟨newer_up h,trivial⟩

theorem Marked.grow {n : Nat} {s t : Builder} {v : Val} (h : Marked (Late n) s v) (le : s.parent.size ≤ t.parent.size) :
    Marked (Late n) t v := fun x hx => ⟨(h x hx).1,fun i => Nat.lt_of_lt_of_le ((h x hx).2 i) le⟩

theorem Marks.grow {n : Nat} {s t : Builder} {xs : List Val} (h : Marks (Late n) s xs)
    (le : s.parent.size ≤ t.parent.size) : Marks (Late n) t xs := fun v m => (h v m).grow le

theorem Marked.touched {old : List Word} {s₀ s : Builder} {v : Val} (h : Marked (Late s₀.parent.size) s v) :
    Touched old s₀ s v := fun x hx w m => by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  rcases (h x hx).1 ⟨i,by simpa using hi⟩ with z | big
  · exact .inl (by simpa using z)
  · exact .inr (.inr (.inl (by simpa using big)))

/-- A walk from a builder that `s₀` reaches keeps that, grows, keeps the transcript without a held challenge
    and ends with `R`. -/
def Steps {α : Type} (old : List Word) (s₀ s : Builder) (tr : Transcript) (f : Walk α) (R : Builder → α → Prop) :
    Prop :=
  ∀ x tr' t, (f.run tr).run s = some ((x,tr'),t) → Reach old s₀ s → tr.sponge.ground = none →
    Reach old s₀ t ∧ s.parent.size ≤ t.parent.size ∧ tr'.sponge.ground = none ∧ R t x

/-- A recorder action from a builder that `s₀` reaches keeps that, grows and ends with `R`. -/
def BSteps {α : Type} (old : List Word) (s₀ s : Builder) (f : Build α) (R : Builder → α → Prop) : Prop :=
  ∀ x t, f.run s = some (x,t) → Reach old s₀ s → Reach old s₀ t ∧ s.parent.size ≤ t.parent.size ∧ R t x

section
variable {α β : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript} {R : Builder → α → Prop}

theorem Steps.pure {x : α} (h : R s x) : Steps old s₀ s tr (Pure.pure x) R := by
  rintro _ _ _ ⟨⟩ r g; exact ⟨r,Nat.le_refl _,g,h⟩

theorem Steps.mono {f : Walk α} {R' : Builder → α → Prop} (h : Steps old s₀ s tr f R) (imp : ∀ t x, R t x → R' t x) :
    Steps old s₀ s tr f R' :=
  fun _ _ _ run r g => let ⟨r',le,g',hx⟩ := h _ _ _ run r g; ⟨r',le,g',imp _ _ hx⟩

theorem Steps.bind {f : Walk α} {g : α → Walk β} {Q : Builder → β → Prop} (hf : Steps old s₀ s tr f R)
    (hg : ∀ u tr' x, s.parent.size ≤ u.parent.size → R u x → Steps old s₀ u tr' (g x) Q) :
    Steps old s₀ s tr (f >>= g) Q := by
  intro y tr2 t run r g0
  obtain ⟨x,tr1,u,h1,h2⟩ := walk_bind run
  obtain ⟨r1,le1,g1,hx⟩ := hf _ _ _ h1 r g0
  obtain ⟨r2,le2,g2,hy⟩ := hg u tr1 x le1 hx _ _ _ h2 r1 g1
  exact ⟨r2,Nat.le_trans le1 le2,g2,hy⟩

theorem Steps.quiet {ok : Builder → Prop} {f : Walk α} (qf : WalkQuietly f) (h : WEnds ok s tr f R) (o : ok s) :
    Steps old s₀ s tr f R := by
  intro x tr' t run r g
  have q := qf tr run r.state.size
  obtain ⟨g',hx⟩ := h _ _ _ run r.state o g
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,g',hx⟩

theorem Steps.lift {f : Build α} (h : BSteps old s₀ s f R) : Steps old s₀ s tr (liftM f : Walk α) R := by
  intro x tr' t run r g
  obtain ⟨h1,rfl⟩ := lift_run run
  obtain ⟨r',le,hx⟩ := h _ _ h1 r
  exact ⟨r',le,g,hx⟩

theorem BSteps.quiet {ok : Builder → Prop} {f : Build α} (qf : Quietly f) (h : Ends ok s f R) (o : ok s) :
    BSteps old s₀ s f R := by
  intro x t run r
  have q := qf run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,h _ _ run r.state o⟩

theorem Steps.loop {xs : List β} {a : α} {f : β → α → Walk (ForInStep α)} (h0 : R s a)
    (step : ∀ u tr' x b, x ∈ xs → s.parent.size ≤ u.parent.size → R u b → Steps old s₀ u tr' (f x b) fun t r =>
        R t r.value) :
    Steps old s₀ s tr (forIn xs a f) R := by
  induction xs generalizing s tr a with
  | nil => exact Steps.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine Steps.bind (step s tr y a (by simp) (Nat.le_refl _) h0) fun u tr' r le hr => ?_
    cases r with
    | done b => exact Steps.pure hr
    | yield b => exact ih hr fun u' tr'' x b' m le' hb' => step u' tr'' x b' (by simp [m]) (Nat.le_trans le le') hb'

theorem Steps.fold {xs : List β} {a : α} {f : α → β → Walk α} (h0 : R s a)
    (step : ∀ u tr' b x, x ∈ xs → s.parent.size ≤ u.parent.size → R u b → Steps old s₀ u tr' (f b x) R) :
    Steps old s₀ s tr (xs.foldlM f a) R := by
  induction xs generalizing s tr a with
  | nil => exact Steps.pure h0
  | cons y ys ih =>
    rw [List.foldlM_cons]
    exact Steps.bind (step s tr a y (by simp) (Nat.le_refl _) h0) fun u tr' b le hb =>
      ih hb fun u' tr'' b' x m le' hb' => step u' tr'' b' x (by simp [m]) (Nat.le_trans le le') hb'

theorem Steps.list {xs : List β} {f : β → Walk α} (Rg : ∀ {s t y}, s.parent.size ≤ t.parent.size → R s y → R t y)
    (step : ∀ u tr' x, x ∈ xs → s.parent.size ≤ u.parent.size → Steps old s₀ u tr' (f x) R) :
    Steps old s₀ s tr (xs.mapM f) fun t ys => ∀ y ∈ ys, R t y := by
  induction xs generalizing s tr with
  | nil => exact Steps.pure fun _ h => absurd h List.not_mem_nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine Steps.bind (step s tr x (by simp) (Nat.le_refl _)) fun u tr' y le hy => ?_
    refine Steps.bind (ih fun u' tr'' x' m le' => step u' tr'' x' (by simp [m]) (Nat.le_trans le le'))
      fun u' tr'' ys le' hys => Steps.pure ?_
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Rg le' hy
    · exact hys z m

theorem BSteps.late {f : Build α} (qf : Quietly f) (h : Ends (LateOk s₀.parent.size) s f R) : BSteps old s₀ s f R :=
  fun _ _ run r => BSteps.quiet qf h (lateOk r.size) _ _ run r

theorem Steps.calm {f : Walk α} (h : Calm f) : Steps old s₀ s tr f fun t _ => Quiet s t := by
  intro x tr' t run r g
  have q := h.quiet tr run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,h.ground _ _ _ _ _ run r.state.size g,q⟩

theorem BSteps.calm {f : Build α} (qf : Quietly f) : BSteps old s₀ s f fun t _ => Quiet s t := by
  intro x t run r
  have q := qf run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,q⟩

theorem BSteps.guarded {f : Build α} (h : Guarded old f) : BSteps old s₀ s f fun _ _ => True := by
  intro x t run r
  have r' := h run r.state
  exact ⟨r.trans r',r'.size,trivial⟩

theorem Steps.markQ {ok : Builder → Prop} {f : Walk α} (qf : WalkQuietly f)
    (o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → ok u) (h : WEnds ok s tr f R) :
    Steps old s₀ s tr f fun t x => Quiet s t ∧ R t x := by
  intro x tr' t run r g
  have q := qf tr run r.state.size
  obtain ⟨g',hx⟩ := h _ _ _ run r.state (o s r.size) g
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,g',q,hx⟩

theorem BSteps.markQ {ok : Builder → Prop} {f : Build α} (qf : Quietly f)
    (o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → ok u) (h : Ends ok s f R) :
    BSteps old s₀ s f fun t x => Quiet s t ∧ R t x := by
  intro x t run r
  have q := qf run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,q,h _ _ run r.state (o s r.size)⟩

theorem Steps.okQ {ok : Builder → Prop} {f : Walk α} (qf : WalkQuietly f)
    (o : s₀.parent.size ≤ s.parent.size → ok s) (h : WEnds ok s tr f R) :
    Steps old s₀ s tr f fun t x => Quiet s t ∧ R t x := by
  intro x tr' t run r g
  have q := qf tr run r.state.size
  obtain ⟨g',hx⟩ := h _ _ _ run r.state (o r.size) g
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,g',q,hx⟩

theorem BSteps.okQ {ok : Builder → Prop} {f : Build α} (qf : Quietly f)
    (o : s₀.parent.size ≤ s.parent.size → ok s) (h : Ends ok s f R) :
    BSteps old s₀ s f fun t x => Quiet s t ∧ R t x := by
  intro x t run r
  have q := qf run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,q,h _ _ run r.state (o r.size)⟩

/-- A quiet recorder action with a property of each run from a separate builder. -/
theorem BSteps.runs {f : Build α} (qf : Quietly f)
    (h : ∀ x t, f.run s = some (x,t) → PinState s → s₀.parent.size ≤ s.parent.size → R t x) :
    BSteps old s₀ s f fun t x => Quiet s t ∧ R t x :=
  BSteps.okQ (ok := fun _ => s₀.parent.size ≤ s.parent.size) qf id fun x t run st o => h x t run st o

theorem BSteps.with {f : Build α} {R' : Builder → α → Prop} (h : BSteps old s₀ s f R)
    (h' : ∀ x t, f.run s = some (x,t) → PinState s → R' t x) : BSteps old s₀ s f fun t x => R t x ∧ R' t x :=
  fun _ _ run r => let ⟨r',le,hx⟩ := h _ _ run r; ⟨r',le,hx,h' _ _ run r.state⟩

theorem BSteps.lateQ {f : Build α} (qf : Quietly f) (h : Ends (LateOk s₀.parent.size) s f R) :
    BSteps old s₀ s f fun t x => Quiet s t ∧ R t x := by
  intro x t run r
  have q := qf run r.state.size
  exact ⟨r.trans (Reach.of_quiet q r.state),q.size,q,h _ _ run r.state (lateOk r.size)⟩

theorem WEnds.and {ok : Builder → Prop} {f : Walk α} {R' : Builder → α → Prop} (h : WEnds ok s tr f R)
    (h' : WEnds ok s tr f R') : WEnds ok s tr f fun t x => R t x ∧ R' t x :=
  fun _ _ _ run st o g => ⟨(h _ _ _ run st o g).1,(h _ _ _ run st o g).2,(h' _ _ _ run st o g).2⟩

theorem Ends.and {ok : Builder → Prop} {f : Build α} {R' : Builder → α → Prop} (h : Ends ok s f R)
    (h' : Ends ok s f R') : Ends ok s f fun t x => R t x ∧ R' t x :=
  fun _ _ run st o => ⟨h _ _ run st o,h' _ _ run st o⟩

/-- A safe assertion of touched sides keeps the reach. -/
theorem assert_steps {a b : Val} (safe : AssertSafe s a b) (ha : Touched old s₀ s a) (hb : Touched old s₀ s b) :
    BSteps old s₀ s (a.assertEq b) fun _ _ => True :=
  fun _ _ run r => ⟨assertEq_reach run r safe ha hb,assertEq_size run r.state,trivial⟩

/-- An assertion with an alone side, or with no cells on both sides, keeps the reach. -/
theorem assert_alone {a b : Val} (h : AloneVal s a ∨ AloneVal s b ∨ a.cells = none ∧ b.cells = none)
    (ha : Touched old s₀ s a) (hb : Touched old s₀ s b) : BSteps old s₀ s (a.assertEq b) fun _ _ => True :=
  fun _ _ run r => assert_steps (h.elim (fun h => .inl (AloneVal.fresh h r.state))
    fun h => h.elim (fun h => .inr (.inl (AloneVal.fresh h r.state))) fun h => .inr (.inr (.inl h))) ha hb _ _ run r

theorem Steps.with {f : Walk α} {R' : Builder → α → Prop} (h : Steps old s₀ s tr f R)
    (h' : ∀ x tr' t, (f.run tr).run s = some ((x,tr'),t) → PinState s → tr.sponge.ground = none → R' t x) :
    Steps old s₀ s tr f fun t x => R t x ∧ R' t x :=
  fun _ _ _ run r g => let ⟨r',le,g',hx⟩ := h _ _ _ run r g; ⟨r',le,g',hx,h' _ _ _ run r.state g⟩

theorem walk_mapM_length {f : β → Walk α} {xs : List β} {ys : List α} {tr' : Transcript} {t : Builder}
    (run : ((xs.mapM f).run tr).run s = some ((ys,tr'),t)) : ys.length = xs.length := by
  induction xs generalizing tr s ys with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,tr1,u,_,k⟩ := walk_bind run
    obtain ⟨zs,tr2,u2,h2,k2⟩ := walk_bind k
    cases k2
    simp [ih h2]

end

end VerifierCircuit.Proof.Pins.Front
