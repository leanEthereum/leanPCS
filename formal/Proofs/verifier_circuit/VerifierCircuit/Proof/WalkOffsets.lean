module

public import VerifierCircuit.Proof.WalkRecordChecks

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

/-- A fact about the result of a successful builder operation at any initial state. -/
structure BuildReturns {α : Type} (f : Build α) (P : α → Prop) : Prop where
  run : ∀ {s b : Builder} {x}, f.run s=some (x,b) → P x

theorem BuildReturns.pure {α : Type} {x : α} {P : α → Prop} (h : P x) : BuildReturns (pure x) P :=
  ⟨fun raw => by cases raw; exact h⟩

theorem BuildReturns.bind {α β : Type} {f : Build α} {g : α → Build β} {P : α → Prop} {Q : β → Prop}
    (h : BuildReturns f P) (k : ∀ x, P x → BuildReturns (g x) Q) : BuildReturns (f >>= g) Q := by
  constructor
  intro s d y raw
  obtain ⟨⟨x,b⟩,left,right⟩ := Option.bind_eq_some_iff.mp raw
  exact (k x (h.run left)).run right

theorem BuildReturns.skip {α β : Type} (f : Build α) {g : α → Build β} {Q : β → Prop}
    (k : ∀ x, BuildReturns (g x) Q) : BuildReturns (f >>= g) Q :=
  (show BuildReturns f (fun _ => True) from ⟨fun _ => trivial⟩).bind (fun x _ => k x)

theorem BuildReturns.liftWalk {α : Type} {f : Build α} {P : α → Prop} (law : BuildReturns f P) :
    WalkReturns (liftM f : Walk α) P := by
  constructor
  intro s b t u a re
  obtain ⟨⟨x,d⟩,run,eq⟩ := Option.bind_eq_some_iff.mp re
  cases eq
  exact law.run run

private theorem gateOffset (a b c : Ext) : BuildReturns (do return Val.fromLimbs (← gate a b c))
    (fun v => v.offset=0) :=
  BuildReturns.skip _ (fun _ => BuildReturns.pure rfl)

theorem add_offset (a b : Val) : BuildReturns (a.add b) (fun v => v.offset=a.offset+b.offset) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc <;> simp only [Val.add,pure_bind] <;> try exact BuildReturns.pure rfl
  split
  · exact BuildReturns.pure rfl
  · exact BuildReturns.skip _ (fun _ => BuildReturns.pure rfl)

private theorem scaleOffset (x : Ext) (k l : E) (h : k=0 ∨ l=0) :
    BuildReturns (Val.scale x k l) (fun v => v.offset=0) := by
  unfold Val.scale
  split
  · exact BuildReturns.pure rfl
  rename_i nz
  have hk := h.resolve_right nz
  split
  · exact BuildReturns.pure hk
  apply BuildReturns.skip; intro d
  apply BuildReturns.skip; intro e
  exact BuildReturns.pure (by simp [hk])

theorem mul_offset_zero (a b : Val) (h : a.offset=0 ∨ b.offset=0) :
    BuildReturns (a.mul b) (fun v => v.offset=0) := by
  obtain ⟨ac,k⟩ := a; obtain ⟨bc,l⟩ := b
  change k=0 ∨ l=0 at h
  cases ac <;> cases bc
  · apply BuildReturns.pure; change k*l=0; rcases h with h|h <;> simp [h]
  · exact scaleOffset _ _ _ h.symm
  · exact scaleOffset _ _ _ h
  · simp only [Val.mul]
    split
    · exact gateOffset _ _ _
    split
    · exact gateOffset _ _ _
    apply BuildReturns.skip; intro x
    split
    · exact gateOffset _ _ _
    apply BuildReturns.skip; intro y
    exact gateOffset _ _ _

end VerifierCircuit.Proof
