module

public import VerifierCircuit.Proof.BusTablePhase
public import VerifierCircuit.Proof.BusGridSize
public import VerifierCircuit.Proof.RingSwitchWalk

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout Table tables)

structure WalkReturns {α : Type} (f : Walk α) (P : α → Prop) : Prop where
  run : ∀ {s b : Builder} {t u : Transcript} {a}, (f.run t).run s = some ((a,u),b) → P a

theorem WalkReturns.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : WalkReturns (pure a) P :=
  ⟨fun run => by cases run; exact h⟩

theorem WalkReturns.bind {α β : Type} {f : Walk α} {g : α → Walk β} {P : α → Prop} {Q : β → Prop}
    (hf : WalkReturns f P) (hg : ∀ a, P a → WalkReturns (g a) Q) : WalkReturns (f >>= g) Q := by
  constructor
  intro s b t u a he
  change ((f.run t).run s).bind _ = _ at he
  obtain ⟨⟨⟨v,_⟩,_⟩,left,right⟩ := Option.bind_eq_some_iff.mp he
  exact (hg v (hf.run left)).run right

theorem WalkReturns.skip {α β : Type} (f : Walk α) {g : α → Walk β} {P : β → Prop}
    (hg : ∀ a, WalkReturns (g a) P) : WalkReturns (f >>= g) P :=
  (show WalkReturns f (fun _ => True) from ⟨fun _ => trivial⟩).bind (fun a _ => hg a)

end VerifierCircuit.Proof
