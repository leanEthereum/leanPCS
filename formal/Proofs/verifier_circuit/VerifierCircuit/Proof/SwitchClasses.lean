module

public import VerifierCircuit.Proof.FinishClassActions
public import VerifierCircuit.Proof.ComposePinsSwitch
public import VerifierCircuit.Proof.SwitchPorts

/-! # Descriptor classes over switched steps

`mux` and each instance of `Mux.mux` perform no join and keep the ports, so they keep each descriptor class.
`assertEqIf` joins its product with word 0 only, and at the constant one it is the plain assertion, which keeps the
classes against a constant. `readIf` and `switched` keep the classes when their step and the selection of the output
do. `grindCheckIf` is not here, since `bits` joins the nonce word with its packed bits.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- A selection keeps the descriptor classes. -/
theorem mux_classes (sel on off : Val) : ClassAction (mux sel on off) :=
  ClassAction.quiet (mux_ports sel on off) (Pins.mux_quiet sel on off)

/-- The selection of a value keeps the descriptor classes. -/
theorem Mux.val_classes (on sel keep : Val) : ClassAction (Mux.mux on sel keep) := mux_classes sel on keep

/-- The selection of two lists keeps the descriptor classes when the selection of two elements keeps the ports and
performs no join. -/
theorem Mux.list_classes {α : Type} [Mux α] {sel : Val} (ports : ∀ a b : α, KeepsPorts (Mux.mux a sel b))
    (quiet : ∀ a b : α, Pins.Quietly (Mux.mux a sel b)) (on keep : List α) : ClassAction (Mux.mux on sel keep) :=
  ClassAction.quiet (Mux.list_ports ports on keep) (Pins.Mux.list_quiet quiet on keep)

/-- The selection of two vectors of words keeps the descriptor classes. -/
theorem Mux.vector_classes {n : Nat} (on : Vector Word n) (sel : Val) (keep : Vector Word n) :
    ClassAction (Mux.mux on sel keep) :=
  ClassAction.quiet (Mux.vector_ports on sel keep) (Pins.Mux.vector_quiet on sel keep)

/-- The selection of two pairs keeps the descriptor classes when the selection of each side does. -/
theorem Mux.prod_classes {α β : Type} [Mux α] [Mux β] {sel : Val} (left : ∀ a b : α, ClassAction (Mux.mux a sel b))
    (right : ∀ a b : β, ClassAction (Mux.mux a sel b)) (on keep : α × β) : ClassAction (Mux.mux on sel keep) :=
  ClassAction.bind (left _ _) fun _ => ClassAction.bind (right _ _) fun _ => ClassAction.pure _

/-- A guarded assertion joins only its product with word 0. At the constant one it is the plain assertion, which keeps
the classes only against a constant. -/
theorem assertEqIf_classes {sel : Val} (a b : Val) (one : sel = .constant 1 → b.cells = none) :
    ClassAction (assertEqIf sel a b) := by
  unfold assertEqIf
  split
  · rename_i h
    obtain ⟨c,l⟩ := b
    cases one h
    exact constantAssertion_classes a l
  split
  · exact ClassAction.pure ()
  refine ClassAction.bind (ClassAction.quiet (KeepsPorts.add _ _) (Pins.Val.add_quiet _ _)) fun d => ?_
  split
  · exact ClassAction.bind (ClassAction.quiet (keepPorts_valValue _) (Pins.Val.value_quiet _)) fun _ =>
      ClassAction.bind (ClassAction.quiet (keepPorts_guard _) (Pins.Quietly.guard _)) fun _ =>
        ClassAction.bind (ClassAction.quiet (KeepsPorts.mul _ _) (Pins.Val.mul_quiet _ _)) fun m =>
          constantAssertion_classes m 0
  · exact ClassAction.pure ()

end VerifierCircuit.Proof
