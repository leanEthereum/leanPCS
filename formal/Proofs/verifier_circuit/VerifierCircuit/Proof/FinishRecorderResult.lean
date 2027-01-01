module

public import VerifierCircuit.Proof.FinishRecording

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Recorder

open Spec.VerifierCircuit

attribute [local instance] growthInvariant

structure Result {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) : Prop where
  check {u b x} : (f.run t).run s = some ((x,u),b) → RecordingGrowth s b ∧ P x b

theorem Result.imp {α : Type} {s t} {f : Walk α} {P Q : α → Builder → Prop}
    (r : Result s t f P) (h : ∀ a b, P a b → Q a b) : Result s t f Q :=
  ⟨fun run => (r.check run).imp_right (h _ _)⟩

theorem pureR {α : Type} {s t} {P : α → Builder → Prop} {x} (h : P x s) : Result s t (pure x) P :=
  ⟨fun r => by cases r; exact ⟨growthInvariant.refl _,h⟩⟩

theorem bindR {α β : Type} {s t} {f : Walk α} {g : α → Walk β} {P : α → Builder → Prop} {Q : β → Builder → Prop}
    (first : Result s t f P) (next : ∀ a u b, RecordingGrowth s b → P a b → Result b u (g a) Q) :
    Result s t (f >>= g) Q := by
  constructor; intro u b x run; change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨a,v⟩,c⟩,read,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨g₁,h⟩ := first.check read
  obtain ⟨g₂,h'⟩ := (next a v c g₁ h).check rest
  exact ⟨growthInvariant.trans g₁ g₂,h'⟩

theorem skipR {α β : Type} {s t} {f : Walk α} {g : α → Walk β} {Q : β → Builder → Prop}
    (keep : PortsKept f) (next : ∀ a u b, RecordingGrowth s b → Result b u (g a) Q) : Result s t (f >>= g) Q :=
  bindR (P := fun _ _ => True) ⟨fun r => ⟨(keep _).eq r,trivial⟩⟩ fun a u b h _ => next a u b h

end VerifierCircuit.Proof.Recorder
