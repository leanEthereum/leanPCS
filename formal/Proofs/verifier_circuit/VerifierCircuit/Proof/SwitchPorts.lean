module

public import VerifierCircuit.Proof.FinishPortArithmetic
public import Spec.VerifierCircuit.Switch

/-! # Ports of switched steps

`mux`, `assertEqIf`, each instance of `Mux.mux`, `readIf`, `switched` and `grindCheckIf` keep the relation of each
builder invariant, and so the public ports. The class `TranscriptRules` has no rule for `get` and `set`, which
`readIf` and `switched` use, so the lemmas take the walk instance of `FinishPortActions`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

-- An implicit invariant keeps each lemma for each instance without an instance assumption.
variable {inv : BuilderInvariant}

/-- A selection keeps the ports. -/
theorem mux_ports (sel on off : Val) : PortsKept (mux sel on off) := by unfold mux; repeat port_step

/-- A guarded assertion keeps the ports. -/
theorem assertEqIf_ports (sel a b : Val) : PortsKept (assertEqIf sel a b) := by
  unfold assertEqIf; repeat port_step

/-- The selection of a value keeps the ports. -/
theorem Mux.val_ports (on sel keep : Val) : PortsKept (Mux.mux on sel keep) := mux_ports sel on keep

/-- The selection of two lists keeps the ports when the selection of two elements does. -/
theorem Mux.list_ports {α : Type} [Mux α] {sel : Val} (each : ∀ a b : α, PortsKept (Mux.mux a sel b))
    (on keep : List α) : PortsKept (Mux.mux on sel keep) := by
  simp only [Mux.mux]; repeat first | apply each | port_step

/-- The selection of two vectors of words keeps the ports. -/
theorem Mux.vector_ports {n : Nat} (on : Vector Word n) (sel : Val) (keep : Vector Word n) :
    PortsKept (Mux.mux on sel keep) := by
  simp only [Mux.mux]; repeat first | with_reducible apply mux_ports | port_step

/-- The selection of two pairs keeps the ports when the selection of each side does. -/
theorem Mux.prod_ports {α β : Type} [Mux α] [Mux β] {sel : Val} (left : ∀ a b : α, PortsKept (Mux.mux a sel b))
    (right : ∀ a b : β, PortsKept (Mux.mux a sel b)) (on keep : α × β) : PortsKept (Mux.mux on sel keep) :=
  PortActions.bind (left _ _) fun _ => PortActions.bind (right _ _) fun _ => PortActions.pure _

/-- The selection of two sponges keeps the ports. -/
theorem Mux.sponge_ports (on : Sponge) (sel : Val) (keep : Sponge) : PortsKept (Mux.mux on sel keep) := by
  simp only [Mux.mux]; repeat first | with_reducible apply mux_ports | port_step

/-- `readIf` keeps the ports when its step does. -/
theorem readIf_ports {α : Type} (sel : Val) {step : Walk α} (h : PortsKept step) :
    PortsKept (Transcript.readIf sel step) := by
  unfold Transcript.readIf; repeat first | exact h | port_step

/-- `switched` keeps the ports when its step and the selection of its output do. -/
theorem switched_ports {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : PortsKept step)
    (each : ∀ a, PortsKept (Mux.mux a sel keep)) : PortsKept (Transcript.switched sel keep step) := by
  unfold Transcript.switched
  repeat first | exact h | apply readIf_ports sel h | with_reducible apply Mux.sponge_ports | apply each | port_step

/-- `grindCheckIf` keeps the ports when the permutations do. -/
theorem grindCheckIf_ports [PermutationInvariant inv] (sel : Val) (n : Nat) :
    PortsKept (Transcript.grindCheckIf sel n) := by
  unfold Transcript.grindCheckIf
  repeat first | apply grind_ports | exact next_ports | with_reducible apply nonce_ports
               | with_reducible apply assertEqIf_ports | port_step

end VerifierCircuit.Proof
