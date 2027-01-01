module

public import VerifierCircuit.Proof.FinishArithmeticReady
public meta import Lean.Elab.Term
import all VerifierCircuit.Proof.WalkFoldAllocation

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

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

/- Reuse an existing allocation proof with explicitly specified stronger lemmas. The result is an ordinary proof term
checked at the new theorem's type. -/
open Lean Elab Term in
elab "replay_with " source:ident " using " fromNames:ident,+ " to " toNames:ident,+ : term => do
  let env ← getEnv
  let source ← resolveGlobalConstNoOverload source
  let some (.thmInfo th) := env.find? source | throwError "expected an imported theorem"
  let fromNames ← fromNames.getElems.mapM resolveGlobalConstNoOverload
  let toNames ← toNames.getElems.mapM resolveGlobalConstNoOverload
  unless fromNames.size == toNames.size do throwError "supply a replacement for each lemma"
  let names := Std.HashMap.ofList (fromNames.zip toNames).toList
  let proof := th.value.replace fun
    | .const n us => (names.get? n).map fun n' => .const n' us
    | _ => none
  let xs := (← getLCtx).decls.toArray.filterMap id
  return mkAppN proof (xs.filter (fun d => !d.isImplementationDetail) |>.map (·.toExpr))

theorem CheckedReplay.listMap {α β : Type} (xs : List α) {f : α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (liftP : ∀ {a b c}, P a b → Extends b c → P a c)
    (step : ∀ a ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → CheckedReplay b (f a) P) :
    CheckedReplay s (xs.mapM f) (fun ys c => ∀ y ∈ ys, P y c) :=
  replay_with Replay.listMap using Replay, Replay.pure, Replay.bind to CheckedReplay, CheckedReplay.pure,
      CheckedReplay.bind

theorem CheckedReplay.listFold {α β : Type} (xs : List α) (a : β) {f : β → α → Build β} {P : β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (ha : P a s)
    (step : ∀ x ∈ xs, ∀ b, Allocated b → s.values.size ≤ b.values.size → ∀ y, P y b → CheckedReplay b (f y x) P) :
    CheckedReplay s (xs.foldlM f a) P :=
  replay_with Replay.listFold using Replay, Replay.pure, Replay.bind to CheckedReplay, CheckedReplay.pure,
      CheckedReplay.bind

end VerifierCircuit.Proof
