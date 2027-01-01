module

public import VerifierCircuit.Proof.FinishBusFrontReady
public meta import Lean

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit

/-- The existing allocation replay with full finisher readiness in its postcondition. -/
def FinishReplay {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ∃ x t, f.run s = some (x,t) ∧ FinishReady t ∧ Extends s t ∧ P x t

def FinishStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  FinishReplay s (f.run t) (fun (a,u) b => Ready u b ∧ P a b)

def FinishRecordingStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  ∃ a u b, (f.run t).run s = some ((a,u),b) ∧ FinishReady b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ P a b

theorem FinishReplay.of_step {α : Type} {s : Builder} {f : Build α} {P Q : α → Builder → Prop}
    (hs : FinishReady s) (re : Replay s f P) (step : ReadyStep s f Q) : FinishReplay s f P :=
  let ⟨x,b,run,_,ext,post⟩ := re
  ⟨x,b,run,(step.run hs run).1,ext,post⟩

theorem FinishStage.of_step {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α → Builder → Prop}
    (hs : FinishReady s) (sp : SpongeBound t.sponge s) (re : Stage s t f P) (step : ReadyWalk s t f Q) :
    FinishStage s t f P := by
  obtain ⟨⟨x,u⟩,b,run,_,ext,post⟩ := re
  exact ⟨(x,u),b,run,(step.run hs sp run).1,ext,post⟩

theorem FinishRecordingStage.of_step {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α → Builder → Prop}
    (hs : FinishReady s) (sp : SpongeBound t.sponge s) (re : RecordingStage s t f P) (step : ReadyWalk s t f Q) :
    FinishRecordingStage s t f P :=
  let ⟨x,u,b,run,_,sz,st,post⟩ := re
  ⟨x,u,b,run,(step.run hs sp run).1,sz,st,post⟩

/- Specialize the existing, checked allocation derivations. Declarations whose type is unchanged
   are reused directly. A changed proof is kernel-checked at the strengthened type before use. -/
open Lean Meta Elab Term in
private meta def replaceConsts (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names.get? n).map fun target => .const target us
    | _ => none

open Lean Meta Elab Term in
private meta partial def specialize (names : Std.HashMap Name Name) (n : Name) : TermElabM Name := do
  if let some target := names.get? n then return target
  let info ← getConstInfo n
  let type := replaceConsts names info.type
  if type == info.type then return n
  let some owner ← getDeclName? | throwError "expected a theorem declaration"
  let fresh := owner ++ `_finishReplay ++ n
  if (← getEnv).contains fresh then return fresh
  let us := info.levelParams.map Level.param
  let direct ← forallTelescope type fun xs _ => do
    let mut args := #[]
    for x in xs do
      let ty ← inferType x
      if ty.isAppOf ``FinishReady then
        args := args.push (← mkAppM ``FinishReady.allocated #[x])
      else args := args.push x
    let v ← mkLambdaFVars xs (mkAppN (.const n us) args)
    try
      check v
      if ← isDefEq (← inferType v) type then return some v
    catch _ => pure ()
    return none
  let value ← match direct with
    | some v => pure v
    | none => do
      let some body := info.value? true | throwError "supply a readiness lemma for {n}"
      let mut localNames := names
      for dep in body.getUsedConstants do
        let target ← try specialize names dep catch e => throwError "{e.toMessageData} (in {n})"
        if target != dep then localNames := localNames.insert dep target
      pure (replaceConsts localNames body)
  try
    check value
    unless ← isDefEq (← inferType value) type do throwError "specialized result has a different type"
    addDecl (.thmDecl { name := fresh, levelParams := info.levelParams, type, value })
  catch e => throwError "while specializing {n}: {e.toMessageData}"
  return fresh

open Lean Meta Elab Term in
elab "finish_replay " src:ident " using " fromNames:ident,+ " to " toNames:ident,+ : term => do
  let old ← fromNames.getElems.mapM resolveGlobalConstNoOverload
  let new ← toNames.getElems.mapM resolveGlobalConstNoOverload
  unless old.size == new.size do throwError "supply a replacement for every lemma"
  let pairs := [(``Allocated,``FinishReady),(``Replay,``FinishReplay),(``Stage,``FinishStage),
    (``RecordingStage,``FinishRecordingStage),(``initial_allocated,``initial_ready)] ++ (old.zip new).toList
  let target ← specialize (Std.HashMap.ofList pairs) (← resolveGlobalConstNoOverload src)
  let th ← mkConstWithFreshMVarLevels target
  let params := ((← getLCtx).decls.toArray.filterMap id).filter (fun d => !d.isImplementationDetail)
  return mkAppN th (params.map (·.toExpr))

end VerifierCircuit.Proof
