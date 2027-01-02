module

public import VerifierCircuit.Proof.FinishArithmeticReady
public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.FinishValueInputs

/-! # Arithmetic replays that preserve finisher readiness -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A guarded arithmetic replay whose successful runs also preserve finisher readiness. -/
structure CheckedReplay {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run : ∀ {x t}, FinishReady s → f.run s = some (x,t) → FinishReady t ∧ Extends s t ∧ P x t

theorem CheckedReplay.step {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
    (h : CheckedReplay s f P) : ReadyStep s f P :=
  ⟨fun hs r => let ⟨h',g,p⟩ := h.run hs r; ⟨h',g.size,p⟩⟩

theorem CheckedReplay.of_step {α : Type} {s : Builder} {f : Build α} {P Q : α → Builder → Prop}
    (h : PartialReplay s f P) (step : ReadyStep s f Q) : CheckedReplay s f P :=
  ⟨fun hs r => let ⟨_,g,p⟩ := h.run r; ⟨(step.run hs r).1,g,p⟩⟩

theorem CheckedReplay.pure {α : Type} {s : Builder} (hs : Allocated s) {x : α} {P : α → Builder → Prop}
    (hp : P x s) : CheckedReplay s (pure x) P :=
  .of_step (Replay.pure hs hp).partial (.pure hp)

theorem CheckedReplay.bind {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : CheckedReplay s f P)
    (hg : ∀ a b, Allocated b → Extends s b → P a b → CheckedReplay b (g a) Q) : CheckedReplay s (f >>= g) Q := by
  constructor; intro x t hs run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨a,b⟩,first,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hb,g,p⟩ := hf.run hs first
  obtain ⟨ht,e,q⟩ := (hg a b hb.allocated g p).run hb rest
  exact ⟨ht,g.trans e,q⟩

/-- The sum of two bounded values is a checked replay. -/
theorem CheckedReplay.add {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    CheckedReplay s (a.add b) ValBound := .of_step (add_replay hs a b ha hb).partial (readyAdd a b ha hb)

/-- The product of two bounded values is a checked replay. -/
theorem CheckedReplay.mul {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    CheckedReplay s (a.mul b) ValBound := .of_step (mul_replay hs a b ha hb).partial (readyMul a b ha hb)

/-- The arithmetic replay rules for runs that preserve finisher readiness. -/
def checkedRules : ReplayRules Allocated where
  run := CheckedReplay
  pure := CheckedReplay.pure
  bind := CheckedReplay.bind
  add := CheckedReplay.add
  mul := CheckedReplay.mul

theorem CheckedReplay.listMap {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (liftP : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → CheckedReplay b (f a) P) :
    CheckedReplay s (xs.mapM f) (fun ys c => ∀ y ∈ ys, P y c) :=
  checkedRules.listMap xs hs liftP step

theorem CheckedReplay.listFold {α β : Type} (xs : List α) (a : β) {f : β → α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (ha : P a s)
    (step : ∀ x ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → ∀ y, P y b → CheckedReplay b (f y x) P) :
    CheckedReplay s (xs.foldlM f a) P :=
  checkedRules.listFold xs a hs ha step

end VerifierCircuit.Proof
