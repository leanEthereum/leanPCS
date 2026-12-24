module

public import Pi1.Graph.Basic
public import Mathlib.Data.List.Forall2

/-!
# The recorder simulates the verifier: the judgment

The recorder runs the verifier's code on nodes (`RecordM`, scalars `Nat`); the verifier runs it on `E`
(`ChannelM Id`). A recorder's value stands for a verifier's value at a valuation of its nodes:

* `Rel α β`: how a value of the recorder stands for a value of the verifier at a valuation (a scalar: a node whose
  value it is; data: equal; lists, arrays, options, pairs: componentwise), stable as the valuation grows.
* **`SimG env w x y R Q`**: from every well-formed recorder whose valuation extends `w`, the recorder's `x` returns a
  value related to some `b`, the recorder extended and well-formed, its cursor moved forward, its roots related by
  `R`, its result satisfying `Q`; and unless the recorder's cursor is past the stream's end (the verifier would have
  stopped, `streamExhausted`, and the recorder never checks), the verifier's `y` from the channel the recorder stood
  for returns that `b` in the channel the new recorder stands for. `SimAt`: the roots kept, no `Q`. It composes
  (`SimG.bind`, `SimG.pure`); the cursor only grows, so a run past the stream's end stays past it.
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

/-! ## The verifier's runs -/

/-- The verifier on `E` from a channel. -/
def runE {β : Type} (env : Env) (y : ChannelM Id β) (c : KeccakChannel) : Except Error β × KeccakChannel :=
  Id.run ((y.run env.π).run.run c)

theorem runE_bind {α β : Type} (y : ChannelM Id α) (f : α → ChannelM Id β) (c : KeccakChannel) :
    runE env (y >>= f) c = match (runE env y c).1 with
      | .ok a => runE env (f a) (runE env y c).2
      | .error e => (.error e, (runE env y c).2) := by
  simp only [runE, ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, Id.run_bind]
  generalize (ExceptT.run (y.run env.π)).run c = p
  obtain ⟨e | a, c'⟩ := p <;> rfl

theorem runE_pure {α : Type} (a : α) (c : KeccakChannel) : runE env (pure a : ChannelM Id α) c = (.ok a, c) := rfl

/-! ## Related values -/

/-- **How a recorder's value stands for a value of `E`** at a valuation, stably. -/
class Rel (α : Type) (β : Type) where
  R : Val → α → β → Prop
  monoV : ∀ {w w' : Val}, w.LeV w' → ∀ {a : α} {b : β}, R w a b → R w' a b

theorem Rel.mono {α β : Type} [Rel α β] {w w' : Val} (h : w.Le w') {a : α} {b : β} (hab : Rel.R w a b) :
    Rel.R w' a b := Rel.monoV h.toV hab

/-- A scalar: a node whose value is the `E` value. -/
instance instRelScalar : Rel Nat E where
  R w a y := a < w.size ∧ w.v a = y
  monoV := by
    intro w w' h a b hab
    obtain ⟨h1, h2⟩ := hab
    exact ⟨Nat.lt_of_lt_of_le h1 h.1, by rw [← (h.2.1 _ h1).1, h2]⟩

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

/-! ## The judgment -/

/-- **The recorder's `x` simulates the verifier's `y`** from every well-formed recorder whose valuation extends `w`:
the recorder returns a value related to some `b`, ends extended and well-formed, its cursor not before the start's,
its roots related to the start's by `R`, its value satisfying `Q`; and its cursor is past the stream's end, or the
verifier returns `b` from the channel the start stood for, in the channel the end stands for. -/
def SimG {α β : Type} [Rel α β] (env : Env) (w : Val) (x : RecordM α) (y : ChannelM Id β)
    (R : List Nat → List Nat → Prop) (Q : Val → α → Prop) : Prop :=
  ∀ r, Good r → w.Le (valOf env r) →
    ∃ a b, (runR x r).1 = .ok a ∧ Good (runR x r).2 ∧ Le r (runR x r).2 ∧ r.cursor ≤ (runR x r).2.cursor ∧
      R r.roots.toList (runR x r).2.roots.toList ∧ Rel.R (valOf env (runR x r).2) a b ∧
      Q (valOf env (runR x r).2) a ∧
      (env.stream.length < (runR x r).2.cursor ∨ runE env y (chanOf env r) = (.ok b, chanOf env (runR x r).2))

/-- **The judgment**: `SimG` keeping the roots, no condition on the result. -/
def SimAt {α β : Type} [Rel α β] (env : Env) (w : Val) (x : RecordM α) (y : ChannelM Id β) : Prop :=
  SimG env w x y (· = ·) (fun _ _ ↦ True)

variable {α β γ δ : Type} [Rel α β] [Rel γ δ]

theorem SimG.mono_val {w w' : Val} {x : RecordM α} {y : ChannelM Id β} {R Q} (h : SimG env w x y R Q)
    (hw : w.Le w') : SimG env w' x y R Q :=
  fun r hg hr ↦ h r hg (hw.trans hr)

theorem SimG.pure {w : Val} {a : α} {b : β} {R : List Nat → List Nat → Prop} {Q : Val → α → Prop}
    (hR : ∀ l, R l l) (h : Rel.R w a b) (hQ : ∀ w', w.Le w' → Q w' a) :
    SimG env w (Pure.pure a) (Pure.pure b) R Q := by
  intro r hg hr
  rw [runR_pure]
  exact ⟨a, b, rfl, hg, Le.refl r, Nat.le_refl _, hR _, Rel.mono hr h, hQ _ hr, Or.inr rfl⟩

theorem SimAt.pure {w : Val} {a : α} {b : β} (h : Rel.R w a b) : SimAt env w (Pure.pure a) (Pure.pure b) :=
  SimG.pure (fun _ ↦ rfl) h (fun _ _ ↦ trivial)

/-- **Sequencing**: a step keeping the roots, its result satisfying `P`, then a continuation. -/
theorem SimG.bindQ {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    {P : Val → α → Prop} {R : List Nat → List Nat → Prop} {Q : Val → γ → Prop}
    (hx : SimG env w x y (· = ·) P)
    (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → P w' a → SimG env w' (f a) (g b) R Q) :
    SimG env w (x >>= f) (y >>= g) R Q := by
  intro r hg hr
  obtain ⟨a, b, hxa, hg1, hle1, hc1, hroots1, hab, hP, hx1⟩ := hx r hg hr
  have hroots' : (runR x r).2.roots = r.roots := Array.toList_inj.mp hroots1.symm
  have hw1 : w.Le (valOf env (runR x r).2) := hr.trans (valOf_le hg hle1 hroots')
  obtain ⟨a', b', hfa, hg2, hle2, hc2, hR2, hab', hQ, hx2⟩ := hf _ a b hw1 hab hP _ hg1 (Val.Le.refl _)
  rw [runR_bind_ok f hxa]
  refine ⟨a', b', hfa, hg2, hle1.trans hle2, Nat.le_trans hc1 hc2, by rw [hroots1]; exact hR2, hab', hQ, ?_⟩
  rcases hx1 with h1 | h1
  · exact Or.inl (Nat.lt_of_lt_of_le h1 hc2)
  rcases hx2 with h2 | h2
  · exact Or.inl h2
  · right
    rw [runE_bind, h1]
    exact h2

/-- **Sequencing**: a step keeping the roots, then a continuation. -/
theorem SimG.bind {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    {R : List Nat → List Nat → Prop} {Q : Val → γ → Prop}
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimG env w' (f a) (g b) R Q) :
    SimG env w (x >>= f) (y >>= g) R Q :=
  SimG.bindQ hx fun w' a b hw hab _ ↦ hf w' a b hw hab

theorem SimAt.bind {w : Val} {x : RecordM α} {y : ChannelM Id β} {f : α → RecordM γ} {g : β → ChannelM Id δ}
    (hx : SimAt env w x y) (hf : ∀ w' a b, w.Le w' → Rel.R w' a b → SimAt env w' (f a) (g b)) :
    SimAt env w (x >>= f) (y >>= g) :=
  SimG.bind hx hf

/-- A `SimG` keeping the roots is a `SimAt`. -/
theorem SimG.toSimAt {w : Val} {x : RecordM α} {y : ChannelM Id β} {Q : Val → α → Prop}
    (h : SimG env w x y (· = ·) Q) : SimAt env w x y := by
  intro r hg hr
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, -, h8⟩ := h r hg hr
  exact ⟨a, b, h1, h2, h3, h4, h5, h6, trivial, h8⟩

end Pi1.Graph

end
