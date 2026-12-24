module

public import Pi1.Graph.Basic
public import Mathlib.Data.List.Forall2

/-!
# The paired run and its simulation judgment

* `PM env`: the paired run's monad (the recorder's), its scalars `Nat × E` (a node and its value), its operations the
  recorder's on the nodes with each new node's value attached (`PM.attach`); `same` by value; a read past the stream's
  end rejected, as on `E`.
* `Rel α β`: how a paired value stands for a value of the verifier on `E` at a valuation (a scalar: its value, the
  node's value; data: equal; lists, arrays, options, pairs: componentwise), stable as the valuation grows.
* **`SimAt env w x y`**: from every well-formed recorder whose valuation extends `w`, the paired computation `x` and
  the verifier's `y` from the channel the recorder stands for end in related results, `y`'s channel the one the new
  recorder stands for, the recorder extended and well-formed. `SimAt.bind`, `SimAt.pure`: it composes.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-! ## The paired run -/

/-- Why the paired run stops: the verifier's error, or a **hazard**, where the paired run cannot follow the
verifier (an operation whose recorded node would not have the verifier's value). -/
inductive PError where
  | err (e : Error)
  | hazard
  deriving Inhabited

/-- **The paired run's monad**: the recorder's state, errors or a hazard (`env` is what the attached values are
computed from). -/
def PM (_ : Env) : Type → Type := ExceptT PError (StateM Recorder)

instance (env : Env) : Monad (PM env) := inferInstanceAs (Monad (ExceptT PError (StateM Recorder)))

instance (env : Env) : LawfulMonad (PM env) := inferInstanceAs (LawfulMonad (ExceptT PError (StateM Recorder)))

variable {env : Env}

/-- A paired computation as a state-and-error computation. -/
def PM.toExcept {α : Type} (x : PM env α) : ExceptT PError (StateM Recorder) α := x

theorem PM.toExcept_bind {α β : Type} (x : PM env α) (f : α → PM env β) :
    PM.toExcept (x >>= f) = PM.toExcept x >>= fun a ↦ PM.toExcept (f a) := rfl

/-- A recorder computation in the paired run, its errors the verifier's. -/
def PM.lift {α : Type} (x : RecordM α) : PM env α := ExceptT.mk (Except.mapError PError.err <$> x.run)

/-- The paired run's recorder. -/
def PM.get : PM env Recorder := PM.lift (MonadStateOf.get : RecordM Recorder)

/-- The paired run stops at a hazard. -/
def PM.hazard {α : Type} : PM env α := (throw PError.hazard : ExceptT PError (StateM Recorder) α)

/-- A node with its value in the graph recorded so far. -/
def PM.attach (i : Nat) : PM env (Nat × E) := do
  let r ← PM.get
  pure (i, valE env r i)

/-- A recorder operation's node, with its value. -/
def PM.scalar (x : RecordM Nat) : PM env (Nat × E) := PM.lift x >>= PM.attach

/-- A read of `n` bytes: rejected past the stream's end (as on `E`). -/
def PM.guard (n : Nat) : PM env Unit := PM.lift do
  if (← (MonadStateOf.get : RecordM Recorder)).cursor + n ≤ env.stream.length then pure ()
  else throw Error.streamExhausted

/-- **The paired scalar**: the recorder's operations on the nodes, values attached, compared by value. A ring weight
of a point and `1 + r` of different lengths, an integer read of `16` or `24` bytes, a wide draw of nothing are
hazards: their nodes would not hold the verifier's value (the verifier makes none). -/
instance (env : Env) : Channel (Nat × E) (PM env) where
  const x := PM.scalar (Channel.const (S := Nat) (M := RecordM) x)
  add a b := PM.scalar (Channel.add (S := Nat) (M := RecordM) a.1 b.1)
  mul a b := PM.scalar (Channel.mul (S := Nat) (M := RecordM) a.1 b.1)
  bits v shift width := PM.scalar (Channel.bits (S := Nat) (M := RecordM) v.1 shift width)
  ringWeight point onePlusR map :=
    if onePlusR.length = point.length then
      PM.scalar (Channel.ringWeight (S := Nat) (M := RecordM)
        (point.map (·.1)) (onePlusR.map (·.1)) (map.map (·.1)))
    else PM.hazard
  same a b := a.2 == b.2
  nextScalar := do PM.guard 24; PM.scalar (Channel.nextScalar (S := Nat) (M := RecordM))
  nextRoot := do
    PM.guard 40
    let (a, b) ← PM.lift (Channel.nextRoot (S := Nat) (M := RecordM))
    pure (← PM.attach a, ← PM.attach b)
  nextInteger bytes :=
    if bytes = 16 ∨ bytes = 24 then PM.hazard
    else do PM.guard bytes; PM.scalar (Channel.nextInteger (S := Nat) (M := RecordM) bytes)
  sample := PM.scalar (Channel.sample (S := Nat) (M := RecordM))
  sampleNarrow := PM.scalar (Channel.sampleNarrow (S := Nat) (M := RecordM))
  sampleWide count :=
    if count = 0 then PM.hazard
    else do
      let l ← PM.lift (Channel.sampleWide (S := Nat) (M := RecordM) count)
      l.mapM PM.attach
  requireZero v := PM.lift (Channel.requireZero (S := Nat) (M := RecordM) v.1)
  reject e := PM.lift (Channel.reject (S := Nat) (M := RecordM) e)

/-! ## Runs -/

/-- The paired run from a recorder. -/
def runP {α : Type} (x : PM env α) (r : Recorder) : Except PError α × Recorder :=
  Id.run ((PM.toExcept x).run.run r)

/-- The verifier on `E` from a channel. -/
def runE {β : Type} (env : Env) (y : ChannelM Id β) (c : KeccakChannel) : Except Error β × KeccakChannel :=
  Id.run ((y.run env.π).run.run c)

theorem runP_bind {α β : Type} (x : PM env α) (f : α → PM env β) (r : Recorder) :
    runP (x >>= f) r = match (runP x r).1 with
      | .ok a => runP (f a) (runP x r).2
      | .error e => (.error e, (runP x r).2) := by
  unfold runP
  rw [PM.toExcept_bind, ExceptT.run_bind, StateT.run_bind]
  generalize (ExceptT.run (PM.toExcept x)).run r = p
  obtain ⟨e | a, r'⟩ := p <;> rfl

theorem runP_pure {α : Type} (a : α) (r : Recorder) : runP (pure a : PM env α) r = (.ok a, r) := rfl

theorem runE_bind {α β : Type} (y : ChannelM Id α) (f : α → ChannelM Id β) (c : KeccakChannel) :
    runE env (y >>= f) c = match (runE env y c).1 with
      | .ok a => runE env (f a) (runE env y c).2
      | .error e => (.error e, (runE env y c).2) := by
  simp only [runE, ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, Id.run_bind]
  generalize (ExceptT.run (y.run env.π)).run c = p
  obtain ⟨e | a, c'⟩ := p <;> rfl

theorem runP_hazard {α : Type} (r : Recorder) : runP (PM.hazard : PM env α) r = (.error .hazard, r) := rfl

theorem runE_pure {α : Type} (a : α) (c : KeccakChannel) : runE env (pure a : ChannelM Id α) c = (.ok a, c) := rfl

/-! ## Related values -/

/-- **How a paired value stands for a value of `E`** at a valuation, stably. -/
class Rel (α : Type) (β : Type) where
  R : Val → α → β → Prop
  monoV : ∀ {w w' : Val}, w.LeV w' → ∀ {a : α} {b : β}, R w a b → R w' a b

theorem Rel.mono {α β : Type} [Rel α β] {w w' : Val} (h : w.Le w') {a : α} {b : β} (hab : Rel.R w a b) :
    Rel.R w' a b := Rel.monoV h.toV hab

/-- A scalar: its value is the `E` value, and its node's. -/
instance instRelScalar : Rel (Nat × E) E where
  R w a y := a.2 = y ∧ w.v a.1 = a.2 ∧ a.1 < w.size
  monoV := by
    intro w w' h a b hab
    obtain ⟨h1, h2, h3⟩ := hab
    exact ⟨h1, by rw [← (h.2.1 _ h3).1, h2], Nat.lt_of_lt_of_le h3 h.1⟩

/-- Data: equal. -/
abbrev Rel.eq (α : Type) : Rel α α where
  R _ a b := a = b
  monoV := by intro _ _ _ _ _ h; exact h

instance : Rel Nat Nat := Rel.eq Nat
instance : Rel Bool Bool := Rel.eq Bool
instance : Rel Unit Unit := Rel.eq Unit
instance : Rel E E := Rel.eq E
instance : Rel Error Error := Rel.eq Error
instance : Rel Column Column := Rel.eq Column
instance : Rel Commitment Commitment := Rel.eq Commitment

instance instRelList {α β : Type} [Rel α β] : Rel (List α) (List β) where
  R w l l' := List.Forall₂ (Rel.R w) l l'
  monoV := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.monoV h

instance instRelArray {α β : Type} [Rel α β] : Rel (Array α) (Array β) where
  R w l l' := List.Forall₂ (Rel.R w) l.toList l'.toList
  monoV := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.monoV h

instance instRelOption {α β : Type} [Rel α β] : Rel (Option α) (Option β) where
  R w o o' := match o, o' with
    | none, none => True
    | some a, some b => Rel.R w a b
    | _, _ => False
  monoV := by
    intro _ _ h o o' ho
    cases o <;> cases o' <;> simp_all only
    exact Rel.monoV h ho

instance instRelProd {α β γ δ : Type} [Rel α β] [Rel γ δ] : Rel (α × γ) (β × δ) where
  R w p q := Rel.R w p.1 q.1 ∧ Rel.R w p.2 q.2
  monoV := by intro _ _ h _ _ hp; exact ⟨Rel.monoV h hp.1, Rel.monoV h hp.2⟩

instance instRelMProd {α β γ δ : Type} [Rel α β] [Rel γ δ] : Rel (MProd α γ) (MProd β δ) where
  R w p q := Rel.R w p.1 q.1 ∧ Rel.R w p.2 q.2
  monoV := by intro _ _ h _ _ hp; exact ⟨Rel.monoV h hp.1, Rel.monoV h hp.2⟩

/-- Results: both a value, related, or both the same error. -/
def ResRel {α β : Type} [Rel α β] (w : Val) : Except PError α → Except Error β → Prop
  | .ok a, .ok b => Rel.R w a b
  | .error (.err e), .error e' => e = e'
  | _, _ => False

/-! ## The judgment -/

/-- **The paired computation `x` simulates the verifier's `y`** from every well-formed recorder whose valuation
extends `w` and whose cursor is in the stream: the recorder ends extended and well-formed, its roots related to the
first's by `R`, and unless the paired run stops at a hazard both end in related results, `y` in the channel the new
recorder stands for, the cursor in the stream, the paired result satisfying `Q` at the new valuation. -/
def SimG {α β : Type} [Rel α β] (env : Env) (w : Val) (x : PM env α) (y : ChannelM Id β)
    (R : List Nat → List Nat → Prop) (Q : Val → α → Prop) : Prop :=
  ∀ r, Good r → w.Le (valOf env r) → r.cursor ≤ env.stream.length →
    Good (runP x r).2 ∧ Le r (runP x r).2 ∧ R r.roots.toList (runP x r).2.roots.toList ∧
      ((runP x r).1 = .error .hazard ∨ (runP x r).2.cursor ≤ env.stream.length ∧
        ∃ o, runE env y (chanOf env r) = (o, chanOf env (runP x r).2) ∧
          ResRel (valOf env (runP x r).2) (runP x r).1 o ∧
          ∀ a, (runP x r).1 = .ok a → Q (valOf env (runP x r).2) a)

/-- **The judgment**: `SimG` keeping the roots, no condition on the result. -/
def SimAt {α β : Type} [Rel α β] (env : Env) (w : Val) (x : PM env α) (y : ChannelM Id β) : Prop :=
  SimG env w x y (· = ·) (fun _ _ ↦ True)

variable {α β γ δ : Type} [Rel α β] [Rel γ δ]

theorem SimG.mono_val {w w' : Val} {x : PM env α} {y : ChannelM Id β} {R Q} (h : SimG env w x y R Q)
    (hw : w.Le w') : SimG env w' x y R Q :=
  fun r hg hr hc ↦ h r hg (hw.trans hr) hc

theorem SimG.pure {w : Val} {a : α} {b : β} {R : List Nat → List Nat → Prop} {Q : Val → α → Prop}
    (hR : ∀ l, R l l) (h : Rel.R w a b) (hQ : ∀ w', w.Le w' → Q w' a) :
    SimG env w (Pure.pure a) (Pure.pure b) R Q := by
  intro r hg hr hc
  refine ⟨hg, Le.refl r, hR _, Or.inr ⟨hc, .ok b, ?_, ?_, ?_⟩⟩
  · rw [runE_pure, runP_pure]
  · rw [runP_pure]; exact Rel.mono hr h
  · intro a' ha'
    rw [runP_pure] at ha' ⊢
    cases ha'
    exact hQ _ hr

theorem SimAt.pure {w : Val} {a : α} {b : β} (h : Rel.R w a b) : SimAt env w (Pure.pure a) (Pure.pure b) :=
  SimG.pure (fun _ ↦ rfl) h (fun _ _ ↦ trivial)

theorem SimG.hazard {w : Val} {y : ChannelM Id β} {R : List Nat → List Nat → Prop} {Q : Val → α → Prop}
    (hR : ∀ l, R l l) : SimG env w (PM.hazard : PM env α) y R Q := by
  intro r hg _ _
  rw [runP_hazard]
  exact ⟨hg, Le.refl r, hR _, Or.inl rfl⟩

theorem SimAt.hazard {w : Val} {y : ChannelM Id β} : SimAt env w (PM.hazard : PM env α) y :=
  SimG.hazard (fun _ ↦ rfl)

/-- **Sequencing**: a step keeping the roots, then a continuation. -/
theorem SimG.bind {w : Val} {x : PM env α} {y : ChannelM Id β} {f : α → PM env γ} {g : β → ChannelM Id δ}
    {R : List Nat → List Nat → Prop} {Q : Val → γ → Prop} (hR : ∀ l, R l l)
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimG env w' (f a) (g b) R Q) :
    SimG env w (x >>= f) (y >>= g) R Q := by
  intro r hg hr hc
  obtain ⟨hg1, hle1, hroots1, hx1⟩ := hx r hg hr hc
  rw [runP_bind]
  generalize hp : runP x r = p at hg1 hle1 hroots1 hx1
  obtain ⟨p1, r1⟩ := p
  simp only at hroots1
  rcases hx1 with hz | ⟨hc1, o, ho, hrel, -⟩
  · subst hz
    exact ⟨hg1, hle1, by rw [← hroots1]; exact hR _, Or.inl rfl⟩
  rw [runE_bind, ho]
  cases p1 with
  | error e =>
    cases e with
    | hazard => exact ⟨hg1, hle1, by rw [← hroots1]; exact hR _, Or.inl rfl⟩
    | err e =>
      cases o with
      | ok _ => exact absurd hrel id
      | error e' =>
        subst hrel
        exact ⟨hg1, hle1, by rw [← hroots1]; exact hR _, Or.inr ⟨hc1, .error e, rfl, rfl,
          fun _ h ↦ by cases h⟩⟩
  | ok a =>
    cases o with
    | error _ => exact absurd hrel id
    | ok b =>
      have hroots' : r1.roots = r.roots := by
        apply Array.toList_inj.mp; exact hroots1.symm
      have hw1 : w.Le (valOf env r1) := hr.trans (valOf_le hg hle1 hroots')
      obtain ⟨hg2, hle2, hroots2, hx2⟩ := hf (valOf env r1) a b hw1 hrel r1 hg1 (Val.Le.refl _) hc1
      dsimp only
      exact ⟨hg2, hle1.trans hle2, by rw [hroots1]; exact hroots2, hx2⟩

theorem SimAt.bind {w : Val} {x : PM env α} {y : ChannelM Id β} {f : α → PM env γ} {g : β → ChannelM Id δ}
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimAt env w' (f a) (g b)) :
    SimAt env w (x >>= f) (y >>= g) :=
  SimG.bind (fun _ ↦ rfl) hx hf

end Pi1.Graph

end
