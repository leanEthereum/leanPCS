module

public import VerifierCircuit.Proof.ComposePinsFrontSteps
import LeanPcs.Field
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.Field Spec.VerifierCircuit

section
variable {ok : Builder → Prop} {s s₀ : Builder} {tr : Transcript}

theorem nextScalars_cells (k : Nat) :
    WEnds ok s tr (Transcript.nextScalars k) fun _ xs => xs.length = k ∧ ∀ x ∈ xs, x.cells ≠ none := by
  intro xs tr' t run st _ g
  obtain ⟨ns,rfl,len,_,_,_,g'⟩ := nextScalars_run run st
  refine ⟨g'.trans g,by simpa using len,fun x m => ?_⟩
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
  simp [three,Val.fromLimbs]

end

end VerifierCircuit.Proof.Pins.Front
