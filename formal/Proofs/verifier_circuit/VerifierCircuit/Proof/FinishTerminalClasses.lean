module

public import VerifierCircuit.Proof.FinishComputedRounds
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishInputWalk

@[expose] public section
namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

abbrev DataValue := ComputedVal (fun _ => False)

/-- Lift a quiet builder computation to the walk while retaining its unchanged transcript. -/
theorem InputWalk.afterQuiet {α β : Type} {s : Builder} {tr : Transcript} {f : Build α} {k : α → Walk β}
    {P : β → Transcript → Builder → Prop} (hs : ForestReady s) (keep : KeepsPorts f) (q : Pins.Quietly f)
    (next : ∀ x b, RecordingGrowth s b → f.run s = some (x,b) → InputWalk b tr (k x) P) :
    InputWalk s tr (liftM f >>= k) P := by
  apply (InputWalk.quietLift hs keep q (P := fun x u b => u = tr ∧ f.run s = some (x,b)) (fun r => ⟨rfl,r⟩)).bind
  rintro x _ b g ⟨rfl,ok⟩; exact next x b g ok

end VerifierCircuit.Proof
