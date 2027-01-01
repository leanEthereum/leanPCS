module

public import VerifierCircuit.Proof.FinishPortActions
public import VerifierCircuit.Proof.MerkleHonestSteps

open LeanPCS

/-! # Runs that keep the values of the builder

The recording of the empty proof does not satisfy its circuit, so the close of the pool reads facts of the recorded
values, not of a satisfying assignment. `valuesKept` is the builder invariant that a step keeps the values of the
cells before it. `KeptRun` states that each successful run keeps them and gives a fact of the end builder.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private theorem keeps_push {s t : Builder} {v : UInt64} (h : t.values = s.values.push v) : Keeps s t :=
  ⟨by simp [h], fun i hi => by simp [h, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_push, hi.ne]⟩

/-- The values of the cells before a step stay. -/
@[instance_reducible] def valuesKept : BuilderInvariant where
  rel := Keeps
  refl := Keeps.refl
  trans := Keeps.trans
  free := by
    rintro s t v i ⟨⟩
    exact keeps_push rfl
  constant := by
    intro s t v i run
    cases h : s.constants[v]? <;> simp [Word.constant, h, Word.free] at run
    · obtain ⟨_, rfl⟩ := run
      exact keeps_push rfl
    · obtain ⟨_, rfl⟩ := run
      exact Keeps.refl s
  join := by
    rintro s t x y ⟨⟩
    exact ⟨le_rfl, fun _ _ => rfl⟩
  gate _ prior _ _ := ⟨prior.size, prior.values⟩

instance : PermutationInvariant valuesKept where
  permutation _ _ _ := ⟨le_rfl, fun _ _ => rfl⟩

instance : ShuffleInvariant valuesKept where
  shuffle _ _ _ := ⟨le_rfl, fun _ _ => rfl⟩

theorem Word.expose_keeps (i : Word) : @KeepsPorts valuesKept _ (Word.expose i) :=
  @KeepsPorts.mk valuesKept _ _ fun {s _ _} run => by
    cases run
    exact ⟨le_rfl, fun _ _ => rfl⟩

/-- Each successful run from `s` keeps the values of `s` and gives `P` at its end. -/
def KeptRun {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ∀ {a t}, f.run s = some (a, t) → Keeps s t ∧ P a t

namespace KeptRun

variable {α β : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}

theorem pure {a : α} (h : P a s) : KeptRun s (Pure.pure a) P := by
  rintro _ _ ⟨⟩
  exact ⟨Keeps.refl s, h⟩

theorem bind {g : α → Build β} {Q : β → Builder → Prop} (hf : KeptRun s f P)
    (hg : ∀ a t, Keeps s t → P a t → KeptRun t (g a) Q) : KeptRun s (f >>= g) Q := by
  intro b u run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨a, t⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨st, pa⟩ := hf first
  obtain ⟨tu, qb⟩ := hg a t st pa rest
  exact ⟨st.trans tu, qb⟩

theorem imp {Q : α → Builder → Prop} (h : KeptRun s f P) (hq : ∀ a t, Keeps s t → P a t → Q a t) :
    KeptRun s f Q :=
  fun run => let ⟨st, pa⟩ := h run; ⟨st, hq _ _ st pa⟩

theorem ofPorts (h : @KeepsPorts valuesKept _ f) : KeptRun s f fun _ _ => True :=
  fun run => ⟨@KeepsPorts.eq valuesKept _ f h _ _ _ run, trivial⟩

theorem ofReplay (h : Replay s f P) : KeptRun s f P := by
  intro a t run
  obtain ⟨x, u, e, -, ext, p⟩ := h
  rw [run] at e
  cases e
  exact ⟨ext.keeps, p⟩

end KeptRun

end VerifierCircuit.Proof
