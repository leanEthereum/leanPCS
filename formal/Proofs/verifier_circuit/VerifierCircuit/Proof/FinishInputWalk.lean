module

public import VerifierCircuit.Proof.FinishComputedAssertions
import VerifierCircuit.Proof.FinishFrontCoverage
public import VerifierCircuit.Proof.FinishClassActions

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit
attribute [local instance] growthInvariant

/-- Execution of a walk preserves the classes of old input words and establishes a result at the new transcript. -/
structure InputWalk {α : Type} (s : Builder) (tr : Transcript) (f : Walk α) (P : α → Transcript → Builder →
    Prop) : Prop where
  run {x u b} : (f.run tr).run s = some ((x,u),b) → RecordingGrowth s b ∧ InputClassesKept s b ∧ P x u b

namespace InputWalk
variable {α β : Type} {s : Builder} {tr : Transcript}

theorem pure {x : α} {P : α → Transcript → Builder → Prop} (h : P x tr s) : InputWalk s tr (Pure.pure x) P :=
  ⟨fun r => by cases r; exact ⟨growthInvariant.refl _,fun _ _ => id,h⟩⟩

theorem bind {f : Walk α} {k : α → Walk β} {P : α → Transcript → Builder → Prop} {Q : β → Transcript → Builder → Prop}
    (h : InputWalk s tr f P) (next : ∀ x u b, RecordingGrowth s b → P x u b → InputWalk b u (k x) Q) :
    InputWalk s tr (f >>= k) Q := by
  constructor; intro y v t re
  obtain ⟨x,u,b,head,rest⟩ := seqWalk re
  obtain ⟨g,p,hx⟩ := h.run head
  obtain ⟨g',q,hy⟩ := (next x u b g hx).run rest
  exact ⟨growthInvariant.trans g g',p.trans g q,hy⟩

theorem imp {f : Walk α} {P Q : α → Transcript → Builder → Prop} (h : InputWalk s tr f P)
    (k : ∀ x tr' b, RecordingGrowth s b → P x tr' b → Q x tr' b) : InputWalk s tr f Q :=
  ⟨fun re => let ⟨g,kept,p⟩ := h.run re; ⟨g,kept,k _ _ _ g p⟩⟩

theorem lift {f : Build α} {P : α → Transcript → Builder → Prop} (keep : KeepsPorts f)
    (h : ∀ {x b}, f.run s = some (x,b) → InputClassesKept s b ∧ P x tr b) : InputWalk s tr (liftM f) P := by
  constructor; intro x u b re
  change (f.run s).bind _ = _ at re
  obtain ⟨⟨a,v⟩,first,last⟩ := Option.bind_eq_some_iff.mp re
  cases last
  exact ⟨keep.eq first,h first⟩

theorem quiet {f : Walk α} (hs : ForestReady s) (keep : PortsKept f) (q : Pins.WalkQuietly f)
    {P : α → Transcript → Builder → Prop} (h : ∀ {x u b}, (f.run tr).run s = some ((x,u),b) → P x u b) :
    InputWalk s tr f P := ⟨fun re =>
      let ⟨g,k⟩ := ClassWalk.quiet keep q tr hs re; ⟨g,fun j _ => k j,h re⟩⟩

theorem quietLift {f : Build α} (hs : ForestReady s) (keep : KeepsPorts f) (q : Pins.Quietly f)
    {P : α → Transcript → Builder → Prop} (h : ∀ {x b}, f.run s = some (x,b) → P x tr b) :
    InputWalk s tr (liftM f) P :=
  lift keep fun re => ⟨fun j _ => (ClassAction.quiet keep q hs re).2 j,h re⟩

theorem loop (xs : List α) (init : β) (step : α → β → Walk (ForInStep β)) (I : β → Transcript → Builder → Prop)
    (hs : ForestReady s) (initial : I init tr s)
    (body : ∀ a ∈ xs, ∀ x u b, ForestReady b → I x u b → InputWalk b u (step a x)
      (fun out v t => match out with | .yield x | .done x => I x v t)) :
    InputWalk s tr (forIn xs init step) I := by
  induction xs generalizing init tr s with
  | nil => exact pure initial
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply (body a (by simp) init tr s hs initial).bind
    intro out u b g h
    cases out with
    | done x => exact pure h
    | yield x => exact ih x (g.forest hs) h (fun a m => body a (.tail _ m))

end InputWalk
end VerifierCircuit.Proof
