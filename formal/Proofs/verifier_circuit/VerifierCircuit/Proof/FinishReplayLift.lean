module

public import VerifierCircuit.Proof.FinishBusFrontReady

/-! # Lifting allocation and recording to finisher readiness -/

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit

/-- The existing allocation replay with full finisher readiness in its postcondition. -/
def FinishReplay {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop :=
  ReplayFor FinishReady s f P

def FinishStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  FinishReplay s (f.run t) (fun (a,u) b => Ready u b ∧ P a b)

def FinishRecordingStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  RecordingFor FinishReady s t f P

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

end VerifierCircuit.Proof
