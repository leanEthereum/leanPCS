module

public import VerifierCircuit.Count.ZeroPinsBits
public import VerifierCircuit.Proof.ComposePinsUWalk

/-! # Walks that keep the copy class of word 0

`ZKeeps` is the twin of `Pins.Front.Steps` for `ZeroPins`: a walk from a builder that `s₀` reaches, with `ZeroPins`,
ends with `ZeroPins`. Quiet steps keep it, and the `Steps` facts of the first part of a bind give the reach for the
second part.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Count

open Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Front

/-- A walk from a builder that `s₀` reaches, with `ZeroPins`, ends with `ZeroPins`. -/
def ZKeeps {α : Type} (old : List Word) (s₀ s : Builder) (tr : Transcript) (f : Walk α) : Prop :=
  ∀ x tr' t, (f.run tr).run s = some ((x,tr'),t) → Reach old s₀ s → tr.sponge.ground = none → ZeroPins s →
    ZeroPins t

/-- A recorder action from a builder that `s₀` reaches, with `ZeroPins`, ends with `ZeroPins`. -/
def ZBKeeps {α : Type} (old : List Word) (s₀ s : Builder) (f : Build α) : Prop :=
  ∀ x t, f.run s = some (x,t) → Reach old s₀ s → ZeroPins s → ZeroPins t

section
variable {α β : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript} {R : Builder → α → Prop}

theorem ZKeeps.bind {f : Walk α} {g : α → Walk β} (hf : Steps old s₀ s tr f R) (zf : ZKeeps old s₀ s tr f)
    (zg : ∀ u tr' x, s.parent.size ≤ u.parent.size → R u x → ZKeeps old s₀ u tr' (g x)) :
    ZKeeps old s₀ s tr (f >>= g) := by
  intro y tr2 t run r g0 z
  obtain ⟨x,tr1,u,h1,h2⟩ := walk_bind run
  obtain ⟨r1,le1,g1,hx⟩ := hf _ _ _ h1 r g0
  exact zg u tr1 x le1 hx _ _ _ h2 r1 g1 (zf _ _ _ h1 r g0 z)

theorem ZKeeps.pure (x : α) : ZKeeps old s₀ s tr (Pure.pure x) := by
  rintro _ _ _ ⟨⟩ _ _ z; exact z

theorem ZKeeps.quiet {f : Walk α} (qf : WalkQuietly f) : ZKeeps old s₀ s tr f :=
  fun _ _ _ run r _ z => z.quiet r.state (qf tr run r.state.size)

theorem ZKeeps.calm {f : Walk α} (h : Calm f) : ZKeeps old s₀ s tr f :=
  fun _ _ _ run r _ z => z.quiet r.state (h.quiet tr run r.state.size)

theorem ZKeeps.calm_bind {f : Walk α} {g : α → Walk β} (h : Calm f)
    (zg : ∀ u tr' x, ZKeeps old s₀ u tr' (g x)) : ZKeeps old s₀ s tr (f >>= g) :=
  ZKeeps.bind (Steps.calm h) (ZKeeps.calm h) fun u tr' x _ _ => zg u tr' x

theorem ZKeeps.lift {f : Build α} (h : ZBKeeps old s₀ s f) : ZKeeps old s₀ s tr (liftM f : Walk α) := by
  intro x tr' t run r _ z
  exact h _ _ (lift_run run).1 r z

theorem ZBKeeps.quiet {f : Build α} (qf : Quietly f) : ZBKeeps old s₀ s f :=
  fun _ _ run r z => z.quiet r.state (qf run r.state.size)

end

end VerifierCircuit.Count
