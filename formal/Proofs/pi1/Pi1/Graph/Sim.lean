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

/-- **The paired run's monad**: the recorder's (`env` is what the attached values are computed from). -/
def PM (_ : Env) : Type → Type := RecordM

instance (env : Env) : Monad (PM env) := inferInstanceAs (Monad RecordM)

instance (env : Env) : LawfulMonad (PM env) := inferInstanceAs (LawfulMonad RecordM)

instance (env : Env) : MonadStateOf Recorder (PM env) := inferInstanceAs (MonadStateOf Recorder RecordM)

instance (env : Env) : MonadExceptOf Error (PM env) := inferInstanceAs (MonadExceptOf Error RecordM)

variable {env : Env}

/-- A recorder computation in the paired run. -/
def PM.lift {α : Type} (x : RecordM α) : PM env α := x

/-- A node with its value in the graph recorded so far. -/
def PM.attach (i : Nat) : PM env (Nat × E) := do
  let r ← (get : PM env Recorder)
  pure (i, valE env r i)

/-- A recorder operation's node, with its value. -/
def PM.scalar (x : RecordM Nat) : PM env (Nat × E) := PM.lift x >>= PM.attach

/-- A read of `n` bytes: rejected past the stream's end (as on `E`). -/
def PM.guard (n : Nat) : PM env Unit := do
  if (← (get : PM env Recorder)).cursor + n ≤ env.stream.length then pure () else throw Error.streamExhausted

/-- **The paired scalar**: the recorder's operations on the nodes, values attached, compared by value. -/
instance (env : Env) : Channel (Nat × E) (PM env) where
  const x := PM.scalar (Channel.const (S := Nat) (M := RecordM) x)
  add a b := PM.scalar (Channel.add (S := Nat) (M := RecordM) a.1 b.1)
  mul a b := PM.scalar (Channel.mul (S := Nat) (M := RecordM) a.1 b.1)
  bits v shift width := PM.scalar (Channel.bits (S := Nat) (M := RecordM) v.1 shift width)
  ringWeight point onePlusR map := PM.scalar (Channel.ringWeight (S := Nat) (M := RecordM)
    (point.map (·.1)) (onePlusR.map (·.1)) (map.map (·.1)))
  same a b := a.2 == b.2
  nextScalar := do PM.guard 24; PM.scalar (Channel.nextScalar (S := Nat) (M := RecordM))
  nextRoot := do
    PM.guard 40
    let (a, b) ← PM.lift (Channel.nextRoot (S := Nat) (M := RecordM))
    pure (← PM.attach a, ← PM.attach b)
  nextInteger bytes := do PM.guard bytes; PM.scalar (Channel.nextInteger (S := Nat) (M := RecordM) bytes)
  sample := PM.scalar (Channel.sample (S := Nat) (M := RecordM))
  sampleNarrow := PM.scalar (Channel.sampleNarrow (S := Nat) (M := RecordM))
  sampleWide count := do
    let l ← PM.lift (Channel.sampleWide (S := Nat) (M := RecordM) count)
    l.mapM PM.attach
  requireZero v := PM.lift (Channel.requireZero (S := Nat) (M := RecordM) v.1)
  reject e := PM.lift (Channel.reject (S := Nat) (M := RecordM) e)

/-! ## Runs -/

/-- A paired computation as the recorder's. -/
def PM.toRecord {α : Type} (x : PM env α) : RecordM α := x

theorem PM.toRecord_bind {α β : Type} (x : PM env α) (f : α → PM env β) :
    PM.toRecord (x >>= f) = PM.toRecord x >>= fun a ↦ PM.toRecord (f a) := rfl

/-- The paired run from a recorder. -/
def runP {α : Type} (x : PM env α) (r : Recorder) : Except Error α × Recorder :=
  Id.run ((PM.toRecord x).run.run r)

/-- The verifier on `E` from a channel. -/
def runE {β : Type} (env : Env) (y : ChannelM Id β) (c : KeccakChannel) : Except Error β × KeccakChannel :=
  Id.run ((y.run env.π).run.run c)

theorem runP_bind {α β : Type} (x : PM env α) (f : α → PM env β) (r : Recorder) :
    runP (x >>= f) r = match (runP x r).1 with
      | .ok a => runP (f a) (runP x r).2
      | .error e => (.error e, (runP x r).2) := by
  unfold runP
  rw [PM.toRecord_bind, ExceptT.run_bind, StateT.run_bind]
  generalize (ExceptT.run (PM.toRecord x)).run r = p
  obtain ⟨e | a, r'⟩ := p <;> rfl

theorem runP_pure {α : Type} (a : α) (r : Recorder) : runP (pure a : PM env α) r = (.ok a, r) := rfl

theorem runE_bind {α β : Type} (y : ChannelM Id α) (f : α → ChannelM Id β) (c : KeccakChannel) :
    runE env (y >>= f) c = match (runE env y c).1 with
      | .ok a => runE env (f a) (runE env y c).2
      | .error e => (.error e, (runE env y c).2) := by
  simp only [runE, ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, Id.run_bind]
  generalize (ExceptT.run (y.run env.π)).run c = p
  obtain ⟨e | a, c'⟩ := p <;> rfl

theorem runE_pure {α : Type} (a : α) (c : KeccakChannel) : runE env (pure a : ChannelM Id α) c = (.ok a, c) := rfl

/-! ## Related values -/

/-- **How a paired value stands for a value of `E`** at a valuation, stably. -/
class Rel (α : Type) (β : Type) where
  R : Val → α → β → Prop
  mono : ∀ {w w' : Val}, w.Le w' → ∀ {a : α} {b : β}, R w a b → R w' a b

/-- A scalar: its value is the `E` value, and its node's (node `0` the seed, zero). -/
instance : Rel (Nat × E) E where
  R w a y := a.2 = y ∧ w.v a.1 = a.2 ∧ (a.1 < w.size ∨ a.1 = 0)
  mono := by
    intro w w' h a b hab
    obtain ⟨h1, h2, h3⟩ := hab
    refine ⟨h1, ?_, ?_⟩
    · rcases h3 with h3 | h3
      · rw [← h.2 _ h3, h2]
      · rw [h3] at h2 ⊢; rw [w'.zero, ← h2, w.zero]
    · rcases h3 with h3 | h3
      · exact Or.inl (Nat.lt_of_lt_of_le h3 h.1)
      · exact Or.inr h3

/-- Data: equal. -/
abbrev Rel.eq (α : Type) : Rel α α where
  R _ a b := a = b
  mono := by intro _ _ _ _ _ h; exact h

instance : Rel Nat Nat := Rel.eq Nat
instance : Rel Bool Bool := Rel.eq Bool
instance : Rel Unit Unit := Rel.eq Unit
instance : Rel E E := Rel.eq E
instance : Rel Error Error := Rel.eq Error
instance : Rel Column Column := Rel.eq Column
instance : Rel Commitment Commitment := Rel.eq Commitment

instance {α β : Type} [Rel α β] : Rel (List α) (List β) where
  R w l l' := List.Forall₂ (Rel.R w) l l'
  mono := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.mono h

instance {α β : Type} [Rel α β] : Rel (Array α) (Array β) where
  R w l l' := List.Forall₂ (Rel.R w) l.toList l'.toList
  mono := by intro _ _ h _ _ hl; exact hl.imp fun _ _ ↦ Rel.mono h

instance {α β : Type} [Rel α β] : Rel (Option α) (Option β) where
  R w o o' := match o, o' with
    | none, none => True
    | some a, some b => Rel.R w a b
    | _, _ => False
  mono := by
    intro _ _ h o o' ho
    cases o <;> cases o' <;> simp_all only
    exact Rel.mono h ho

instance {α β γ δ : Type} [Rel α β] [Rel γ δ] : Rel (α × γ) (β × δ) where
  R w p q := Rel.R w p.1 q.1 ∧ Rel.R w p.2 q.2
  mono := by intro _ _ h _ _ hp; exact ⟨Rel.mono h hp.1, Rel.mono h hp.2⟩

instance {α β γ δ : Type} [Rel α β] [Rel γ δ] : Rel (MProd α γ) (MProd β δ) where
  R w p q := Rel.R w p.1 q.1 ∧ Rel.R w p.2 q.2
  mono := by intro _ _ h _ _ hp; exact ⟨Rel.mono h hp.1, Rel.mono h hp.2⟩

/-- Results: both a value, related, or both the same error. -/
def ResRel {α β : Type} [Rel α β] (w : Val) : Except Error α → Except Error β → Prop
  | .ok a, .ok b => Rel.R w a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-! ## The judgment -/

/-- **The paired computation `x` simulates the verifier's `y`** from every well-formed recorder whose valuation
extends `w` and whose cursor is in the stream: both end in related results, `y` in the channel the new recorder
stands for; the recorder is extended, well-formed, its cursor in the stream. -/
def SimAt {α β : Type} [Rel α β] (env : Env) (w : Val) (x : PM env α) (y : ChannelM Id β) : Prop :=
  ∀ r, Good r → w.Le (valOf env r) → r.cursor ≤ env.stream.length →
    Good (runP x r).2 ∧ Le r (runP x r).2 ∧ (runP x r).2.cursor ≤ env.stream.length ∧
      ∃ o, runE env y (chanOf env r) = (o, chanOf env (runP x r).2) ∧ ResRel (valOf env (runP x r).2) (runP x r).1 o

variable {α β γ δ : Type} [Rel α β] [Rel γ δ]

theorem SimAt.mono_val {w w' : Val} {x : PM env α} {y : ChannelM Id β} (h : SimAt env w x y) (hw : w.Le w') :
    SimAt env w' x y :=
  fun r hg hr hc ↦ h r hg (hw.trans hr) hc

theorem SimAt.pure {w : Val} {a : α} {b : β} (h : Rel.R w a b) : SimAt env w (Pure.pure a) (Pure.pure b) := by
  intro r hg hr hc
  refine ⟨hg, Le.refl r, hc, .ok b, ?_, ?_⟩
  · rw [runE_pure, runP_pure]
  · rw [runP_pure]; exact Rel.mono hr h

theorem SimAt.bind {w : Val} {x : PM env α} {y : ChannelM Id β} {f : α → PM env γ} {g : β → ChannelM Id δ}
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimAt env w' (f a) (g b)) :
    SimAt env w (x >>= f) (y >>= g) := by
  intro r hg hr hc
  obtain ⟨hg1, hle1, hc1, o, ho, hrel⟩ := hx r hg hr hc
  rw [runP_bind, runE_bind, ho]
  generalize hp : runP x r = p at hg1 hle1 hc1 hrel ho
  obtain ⟨p1, r1⟩ := p
  cases p1 with
  | error e =>
    cases o with
    | ok _ => exact absurd hrel id
    | error e' =>
      subst hrel
      exact ⟨hg1, hle1, hc1, .error e, rfl, rfl⟩
  | ok a =>
    cases o with
    | error _ => exact absurd hrel id
    | ok b =>
      have hw1 : w.Le (valOf env r1) := hr.trans (valOf_le hg hle1)
      obtain ⟨hg2, hle2, hc2, o2, ho2, hrel2⟩ :=
        hf (valOf env r1) a b hw1 hrel r1 hg1 (Val.Le.refl _) hc1
      exact ⟨hg2, hle1.trans hle2, hc2, o2, ho2, hrel2⟩

end Pi1.Graph

end
