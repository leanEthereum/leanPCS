module

public import VerifierCircuit.Proof.SwitchPorts
public import Spec.VerifierCircuit.Universal.Shape
import Batteries.Control.Lemmas

/-! # Ports of the size gadgets of a range

The one-hot of a size with its mask and its selection, the row count at a height that is data and the class that the
announced sizes give keep the relation of each builder invariant. `statePortActions` is the ports family of an action
on a state over the recorder, for the steps of the stacking and of the placements. `monad_port` tries a bind, a binder
and a pure value, and `bind_port` is `port_step` after it. Most goals of a recording are binds, so a proof tries them
first.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

macro "monad_port" : tactic => `(tactic| first
  | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure)

macro "bind_port" : tactic => `(tactic| first | monad_port | port_step)

/-- A test of each element keeps the ports when each test does. -/
theorem keepPorts_allM {m : Type → Type} [Monad m] [PortActions m] {α : Type} (xs : List α) {p : α → m Bool}
    (h : ∀ a, PortsKept (p a)) : PortsKept (xs.allM p) := by
  induction xs with
  | nil => rw [List.allM_nil]; exact PortActions.pure _
  | cons a xs ih =>
    rw [List.allM_cons]
    exact PortActions.bind (h a) fun b => by cases b <;> first | exact ih | exact PortActions.pure _

/-- Discarding the value of a step keeps the ports when the step does. -/
theorem keepPorts_discard {m : Type → Type} [Monad m] [LawfulMonad m] [PortActions m] {α : Type} {f : m α}
    (h : PortsKept f) : PortsKept (discard f) := by
  show PortsKept (Functor.mapConst PUnit.unit f)
  rw [LawfulFunctor.map_const]; exact keepPorts_map _ h

-- The family holds for each instance of the class, not only for the global instance.
set_option linter.concreteInstances false in
/-- The ports family of an action on a state over the recorder, where its run from each state keeps the relation. It
is a local instance only, since `Walk` is such an action too. A module that uses it makes it irreducible, so that
`intro` does not open it. -/
@[instance_reducible] def statePortActions [BuilderInvariant] (σ : Type) : PortActions (StateT σ Build) where
  keeps f := ∀ p, KeepsPorts (f.run p)
  pure x p := KeepsPorts.pure (x,p)
  bind first next p := by rw [StateT.run_bind]; exact KeepsPorts.bind (first p) fun ⟨x,u⟩ => next x u

attribute [local instance] statePortActions

-- An implicit invariant keeps each lemma for each instance without an instance assumption.
variable {inv : BuilderInvariant}

/-- Adding an entry to the sums of the distinct values keeps the ports. -/
theorem OneHot.addTo_ports (d : List (Val × Val)) (entry value : Val) : PortsKept (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact PortActions.pure _
  | cons p rest ih => rw [OneHot.addTo]; repeat first | exact ih | bind_port

/-- The selection by a one-hot keeps the ports. -/
theorem OneHot.select_ports (o : OneHot) (values : List Val) : PortsKept (o.select values) := by
  unfold OneHot.select; repeat first | monad_port | with_reducible apply OneHot.addTo_ports | port_step

/-- The mask of a one-hot keeps the ports. -/
theorem OneHot.mask_ports (o : OneHot) : PortsKept o.mask := by unfold OneHot.mask; repeat bind_port

/-- The one-hot of a size keeps the ports. -/
theorem OneHot.new_ports (low high value : Nat) : PortsKept (OneHot.new low high value) := by
  unfold OneHot.new; repeat first | monad_port | with_reducible apply eqKernel_ports | port_step

/-- The row count at a height that is data keeps the ports. -/
theorem rowCountU_ports (count : Val) (height : OneHot) (floor : Nat) :
    PortsKept (Universal.rowCount count height floor) := by
  unfold Universal.rowCount
  repeat first | monad_port | with_reducible apply OneHot.mask_ports | with_reducible apply OneHot.select_ports
               | with_reducible apply assertEqIf_ports | port_step

/-- Reading the class that the announced sizes give keeps the ports. -/
theorem Range.find_ports (r : Universal.Range) (announced : List Val) (bytecode : List K) :
    PortsKept (r.find announced bytecode) := by
  unfold Universal.Range.find; repeat bind_port

section
variable {σ α : Type}

/-- Reading the state keeps the ports. -/
theorem statePorts_get : PortsKept (get : StateT σ Build σ) := fun p => KeepsPorts.pure (p,p)

/-- Writing the state keeps the ports. -/
theorem statePorts_set (q : σ) : PortsKept (set q : StateT σ Build PUnit) := fun _ => KeepsPorts.pure ((),q)

/-- Changing the state keeps the ports. -/
theorem statePorts_modify (f : σ → σ) : PortsKept (modify f : StateT σ Build PUnit) :=
  fun p => KeepsPorts.pure ((),f p)

/-- A recorder step that keeps the ports keeps them on a state. -/
theorem statePorts_lift {f : Build α} (h : PortsKept f) : PortsKept (liftM f : StateT σ Build α) :=
  fun p => KeepsPorts.bind h fun x => KeepsPorts.pure (x,p)

/-- An optional value keeps the ports on a state. -/
theorem statePorts_option (x : Option α) : PortsKept (liftM x : StateT σ Build α) :=
  fun p => KeepsPorts.bind (keepPorts_option x) fun y => KeepsPorts.pure (y,p)

/-- A failure keeps the ports on a state. -/
theorem statePorts_failure : PortsKept (failure : StateT σ Build α) := by
  intro p; constructor; intro s u a h; simp [Option.failure_eq_none] at h

/-- A guard keeps the ports on a state. -/
theorem statePorts_guard (c : Prop) [Decidable c] : PortsKept (guard c : StateT σ Build Unit) := by
  by_cases h : c
  · simpa [h] using (PortActions.pure (m := StateT σ Build) ())
  · simpa [h] using (statePorts_failure (σ := σ) (α := Unit))

/-- The run from a state of an action that keeps the ports keeps them. -/
theorem statePorts_run {f : StateT σ Build α} (h : PortsKept f) (p : σ) : PortsKept (f.run p) := h p

/-- A map over a vector keeps the ports on a state when each step does. -/
theorem statePorts_vector {β : Type} {n : Nat} (xs : Vector α n) {f : α → StateT σ Build β}
    (h : ∀ x, PortsKept (f x)) : PortsKept (xs.mapM f) := by
  intro p; constructor; intro s t a run
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  exact (keepPorts_list (m := StateT σ Build) xs.toList h p).eq (a := (a.1.toList,a.2))
    (by rw [← eq]; simp only [StateT.run_map,Option.map_eq_map,run]; rfl)

end

end VerifierCircuit.Proof
