module

public import VerifierCircuit.Proof.WalkStack
public import VerifierCircuit.Proof.FinishPorts
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WalkClaims
public import VerifierCircuit.Proof.BusTablePhase

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def PartialStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Builder → Prop) :=
  PartialReplay s (f.run t) (fun (a,u) b => Ready u b ∧ P a b)

theorem Stage.partialStage {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α → Builder → Prop}
    (hf : Stage s t f P) : PartialStage s t f P := hf.partial

theorem PartialStage.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : PartialStage s t f P)
    (hg : ∀ a u b, Allocated b → Extends s b → Ready u b → P a b → PartialStage b u (g a) Q) :
    PartialStage s t (f >>= g) Q := by
  unfold PartialStage at *
  rw [StateT.run_bind]
  exact hf.bind (fun (a,u) b hb sb h => hg a u b hb sb h.1 h.2)

theorem PartialStage.lift {α : Type} {s : Builder} {t : Transcript} {f : Build α} {P : α → Builder → Prop}
    (ht : Ready t s) (hf : PartialReplay s f P) : PartialStage s t (liftM f) P := by
  unfold PartialStage
  change PartialReplay s (f >>= fun x => pure (x,t)) _
  exact hf.bind (fun _ _ hb sb ha => (Replay.pure hb ⟨ht.lift sb,ha⟩).partial)

private def exposed (b : Builder) (xs : List Word) := {b with circuit.ports := b.circuit.ports ++ xs.toArray}

private theorem exposed_run (e : Ext) (xs : List Word) (b : Builder) :
    ((do let _ ← forIn xs PUnit.unit (fun i _ => do Word.expose i; return .yield PUnit.unit); pure e : Build Ext).run b)
    =
      some (e,exposed b xs) := by
  induction xs generalizing b with
  | nil => simp [exposed]
  | cons x xs ih =>
    simp only [List.forIn_cons,bind_assoc,pure_bind]
    change ((do let _ ← forIn xs PUnit.unit (fun i _ => do Word.expose i; return .yield PUnit.unit); pure e :
      Build Ext).run _) = _
    rw [ih]
    have eq : b.circuit.ports.push x ++ xs.toArray = b.circuit.ports ++ (x::xs).toArray :=
      Array.toList_inj.mp (by simp)
    exact congrArg (fun ps => some (e,{b with circuit.ports := ps})) eq

theorem bytecodeExpose_replay {s : Builder} (hs : Allocated s) (v : Val) (hv : ValBound v s) :
    Replay s (bytecodeExpose v) (fun e b => Bounded e b ∧ b.circuit.ports = s.circuit.ports ++ e.toArray) := by
  obtain ⟨e,b,run,hb,sb,he⟩ := limbs_replay hs v hv
  let d := exposed b e.toList
  refine ⟨e,d,?_,{hb with},sb.trans ?_,he,?_⟩
  · unfold bytecodeExpose
    rw [StateT.run_bind,run]
    change ((do let _ ← forIn e.toArray PUnit.unit (fun i _ => do Word.expose i; return .yield PUnit.unit); pure e :
      Build Ext).run b) = _
    rw [← Array.forIn_toList]
    exact exposed_run ..
  · exact ⟨le_rfl,fun _ _ => rfl,fun _ => Iff.rfl,fun _ _ raw => raw⟩
  · change b.circuit.ports ++ e.toArray.toList.toArray = _
    have kept : b.circuit.ports=s.circuit.ports := (limbs_ports v).eq run
    simp [kept]

end VerifierCircuit.Proof
