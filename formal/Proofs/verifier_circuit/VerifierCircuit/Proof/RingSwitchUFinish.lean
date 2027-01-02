module

public import VerifierCircuit.Proof.RingSwitchU
public import VerifierCircuit.Proof.FinishAlgebra
public import VerifierCircuit.Proof.FinishFrontPorts
public import VerifierCircuit.Proof.ComposePinsQuiet
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirUTopologyQueries

/-! # The ring switch at a height that is data in the finisher families

The walk is the present walk with a weight read through the window (`ringSwitchU_eq`). The window has a fixed
topology, keeps the ports and performs no join, as the present weight does. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (window)

theorem select_topology (o : OneHot) (values : List Val) : FixedBuild (o.select values) := by
  unfold OneHot.select
  refine (Mirrors.guard _).bindEq fun _ => ?_
  cases values with
  | nil => exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  | cons first rest =>
    simp only
    split
    · exact .pure rfl
    · exact (Mirrors.foldEq _ _ fun p d => addTo_fixed d p.1 p.2).bindEq fun _ =>
        Mirrors.foldEq _ _ fun _ _ => (mul_topology _ _).bindEq fun _ => add_topology _ _

theorem window_topology (x : List Val) (height : OneHot) (slots : Nat) : FixedBuild (window x height slots) := by
  unfold window OneHot.mask
  exact ((Mirrors.foldEq _ _ fun _ _ => (add_topology _ _).bindEq fun _ => .pure rfl).bindEq fun _ => .pure rfl).bindEq
    fun _ => (Mirrors.mapListEq _ fun p => mul_topology p.1 p.2).bindEq fun _ =>
      (Mirrors.mapListEq _ fun _ => select_topology height _).bindEq fun _ => .pure rfl

theorem ringSwitchU_topology (pt s : List Val) (height : OneHot) : FixedWalk (Universal.ringSwitch pt s height) := by
  rw [ringSwitchU_eq]
  exact (ringSwitch_topology pt s).bind fun _ => .pure _

private theorem addTo_quiet (d : List (Val × Val)) (entry value : Val) :
    Pins.Quietly (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact Pins.Quietly.pure _
  | cons p rest ih => rw [OneHot.addTo]; repeat first | exact ih | quiet_step

theorem window_quiet (x : List Val) (height : OneHot) (slots : Nat) : Pins.Quietly (window x height slots) := by
  unfold window OneHot.mask OneHot.select; repeat first | apply addTo_quiet | quiet_step

/-- Each run returns a weight that performs no join at any point. -/
theorem ringSwitchU_quietWeight (pt s : List Val) (height : OneHot) :
    WalkReturns (Universal.ringSwitch pt s height) (fun a => ∀ x, Pins.Quietly (a.2 x)) :=
  (ringSwitchU_weight pt s height).imp fun _ ⟨cs, weight⟩ x => weight ▸
    Pins.Quietly.bind (window_quiet x height _) fun y => Pins.ringWeight_quiet pt y cs

variable [inv : BuilderInvariant]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
private theorem addTo_ports (d : List (Val × Val)) (entry value : Val) : PortsKept (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact PortActions.pure _
  | cons p rest ih => rw [OneHot.addTo]; repeat first | exact ih | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem window_ports (x : List Val) (height : OneHot) (slots : Nat) : PortsKept (window x height slots) := by
  unfold window OneHot.mask OneHot.select; repeat first | with_reducible apply addTo_ports | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
/-- Each run returns a weight that keeps the topology and the ports at each point. -/
theorem ringSwitchU_good (pt s : List Val) (height : OneHot) :
    WalkReturns (Universal.ringSwitch pt s height) (fun a => ∀ x, FixedBuild (a.2 x) ∧ PortsKept (a.2 x)) :=
  (ringSwitchU_weight pt s height).imp fun _ ⟨cs, weight⟩ x => weight ▸
    ⟨(window_topology x height _).bindEq fun y => ringWeight_topology pt y cs,
      PortActions.bind (window_ports x height _) fun y => ringWeight_ports pt y cs⟩

variable [act : PortActions Walk] [rules : TranscriptRules inv act]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
theorem ringSwitchU_ports (pt s : List Val) (height : OneHot) : PortsKept (Universal.ringSwitch pt s height) := by
  rw [ringSwitchU_eq]
  exact PortActions.bind (ringSwitch_ports pt s) fun _ => PortActions.pure _

end VerifierCircuit.Proof
