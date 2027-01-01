module

public import VerifierCircuit.Proof.FinishRowCheck
public import VerifierCircuit.Proof.FinishPortActions
public import LeanPCS.Spec.VerifierCircuit.Universal.Multilinear
import Batteries.Control.Lemmas

/-! # Runs that read only the values and the constants of the builder

A run of `OneHot.new` or of `Universal.Stacking.new` reads only the values and the constants of the builder, and
writes the circuit and the copy edges without reading them (`Sim`). `clearBuilder` keeps the values and the constants
and drops the constraints and the copies, so it is honest for each allocated builder. The proofs follow the ports
proofs, with `Sim` as a local family of `PortActions`.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal

/-- A run that reads only the values and the constants of the builder. -/
def Sim {α : Type} (f : Build α) : Prop :=
  ∀ {s s' : Builder} {a : α} {t : Builder}, s.values = s'.values → s.constants = s'.constants →
    f.run s = some (a, t) → ∃ t', f.run s' = some (a, t') ∧ t.values = t'.values ∧ t.constants = t'.constants

/-- The builder with the values and the constants of `s`, an empty circuit and no copy edge. -/
def clearBuilder (s : Builder) : Builder := { s with circuit := {}, parent := Array.range s.values.size }

theorem clearBuilder_values (s : Builder) : (clearBuilder s).values = s.values := rfl

theorem clearBuilder_allocated {s : Builder} (hs : Allocated s) : Allocated (clearBuilder s) :=
  ⟨Array.size_range, hs.base, hs.zero, hs.one, hs.pin⟩

theorem clearBuilder_honest {s : Builder} (hs : Allocated s) : Honest (clearBuilder s) := by
  refine fun w agrees => ⟨⟨by simp [Constraints, clearBuilder], fun v i h => ?_⟩, fun i hi lt => ?_⟩
  · obtain ⟨lt, eq⟩ := hs.pin v i h
    exact (agrees i lt).trans eq
  · simp [clearBuilder] at lt

/-- A run that simulates gives its outputs and its values from the cleared builder. -/
theorem Sim.run {α : Type} {f : Build α} {s t : Builder} {a : α} (h : Sim f) (run : f.run s = some (a, t)) :
    ∃ t', f.run (clearBuilder s) = some (a, t') ∧ t'.values = t.values := by
  obtain ⟨t', run', values, -⟩ := h (s := s) (s' := clearBuilder s) rfl rfl run
  exact ⟨t', run', values.symm⟩

theorem run_bind_some {α β : Type} {x : Build α} {f : α → Build β} {s t : Builder} {b : β}
    (h : (x >>= f).run s = some (b, t)) : ∃ a u, x.run s = some (a, u) ∧ (f a).run u = some (b, t) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, u⟩, hx, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, u, hx, hf⟩

theorem Sim.pure {α : Type} (x : α) : Sim (pure x : Build α) := by
  intro s s' a t hv hc run; cases run; exact ⟨s', rfl, hv, hc⟩

theorem Sim.bind {α β : Type} {f : Build α} {g : α → Build β} (hf : Sim f) (hg : ∀ x, Sim (g x)) :
    Sim (f >>= g) := by
  intro s s' b t hv hc run
  obtain ⟨x, u, first, next⟩ := run_bind_some run
  obtain ⟨u', first', hv', hc'⟩ := hf hv hc first
  obtain ⟨t', next', values, constants⟩ := hg x hv' hc' next
  exact ⟨t', by rw [StateT.run_bind, first']; exact next', values, constants⟩


/-- The runs that simulate, as a family of actions. -/
@[instance_reducible] def simActions : PortActions Build where
  keeps := Sim
  pure := Sim.pure
  bind := Sim.bind

/-- The actions on a state over the recorder whose run from each state simulates. -/
@[instance_reducible] def stateSimActions (σ : Type) : PortActions (StateT σ Build) where
  keeps f := ∀ p, Sim (f.run p)
  pure x p := Sim.pure (x, p)
  bind first next p := by rw [StateT.run_bind]; exact Sim.bind (first p) fun ⟨x, u⟩ => next x u

attribute [local instance 2000] simActions stateSimActions

private theorem sim_of_kept {α : Type} {f : Build α} (h : PortsKept f) : Sim f := h

private theorem kept_of_sim {α : Type} {f : Build α} (h : Sim f) : PortsKept f := h

private theorem sim_get_bind {α : Type} {g : Builder → Build α}
    (same : ∀ b b' : Builder, b.values = b'.values → b.constants = b'.constants → g b = g b')
    (each : ∀ b, PortsKept (g b)) : PortsKept ((get : Build Builder) >>= g) := by
  intro s s' a t hv hc run
  obtain ⟨t', run', rest⟩ := each s hv hc run
  exact ⟨t', (congrArg (fun g => StateT.run g s') (same s s' hv hc)).symm.trans run', rest⟩

private theorem sim_modify (f : Builder → Builder)
    (same : ∀ b b' : Builder, b.values = b'.values → b.constants = b'.constants →
      (f b).values = (f b').values ∧ (f b).constants = (f b').constants) :
    PortsKept (modify f : Build PUnit) := by
  intro s s' a t hv hc run; cases run; exact ⟨f s', rfl, same s s' hv hc⟩

private theorem sim_free (v : UInt64) : PortsKept (Word.free v) := by
  intro s s' a t hv hc run; cases run; rw [hv]; exact ⟨_, rfl, rfl, hc⟩

private theorem sim_option {α : Type} (x : Option α) : PortsKept (liftM x : Build α) := by
  intro s s' a t hv hc run; cases x <;> cases run; exact ⟨s', rfl, hv, hc⟩

private theorem sim_failure {α : Type} : PortsKept (failure : Build α) := by
  intro s s' a t hv hc run; simp [Option.failure_eq_none] at run

private theorem sim_guard (p : Prop) [Decidable p] : PortsKept (guard (f := Build) p) := by
  unfold guard
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact Sim.pure ()
  · simp only [h, ↓reduceIte]; exact sim_failure

/-- A map with an injective function simulates only when the action does. -/
private theorem sim_of_map {α β : Type} {g : α → β} (inj : Function.Injective g) {f : Build α}
    (h : PortsKept (g <$> f)) : PortsKept f := by
  intro s s' a t hv hc run
  have mapped : (g <$> f).run s = some (g a, t) := by simp [StateT.run_map, run]
  obtain ⟨t', run', rest⟩ := h hv hc mapped
  rw [StateT.run_map] at run'
  cases hr : f.run s' with
  | none => simp [hr] at run'
  | some p =>
    obtain ⟨b, u⟩ := p
    simp [hr] at run'
    obtain ⟨eq, rfl⟩ := run'
    exact ⟨u, by rw [inj eq] at *, rest⟩

private theorem sim_state_run {σ α : Type} {f : StateT σ Build α} (h : PortsKept f) (p : σ) : PortsKept (f.run p) :=
  h p

private theorem state_get {σ : Type} : PortsKept (get : StateT σ Build σ) := fun p => Sim.pure (p, p)

private theorem state_modify {σ : Type} (f : σ → σ) : PortsKept (modify f : StateT σ Build PUnit) :=
  fun p => Sim.pure ((), f p)

private theorem state_lift {σ α : Type} {f : Build α} (h : PortsKept f) : PortsKept (liftM f : StateT σ Build α) :=
  fun p => Sim.bind h fun x => Sim.pure (x, p)

private theorem state_option {σ α : Type} (x : Option α) : PortsKept (liftM x : StateT σ Build α) :=
  fun p => Sim.bind (sim_option x) fun y => Sim.pure (y, p)

attribute [local irreducible] simActions stateSimActions

private theorem sim_constant (v : UInt64) : PortsKept (Word.constant v) := by
  unfold Word.constant
  refine sim_get_bind (fun _ _ _ hc => by simp only [hc]) fun _ => ?_
  repeat first | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
               | with_reducible apply sim_free | split
               | exact sim_modify _ fun _ _ hv hc => by simp [hv, hc]

private theorem sim_join (x y : Word) : PortsKept (join x y) :=
  sim_modify _ fun _ _ hv hc => by simp [hv, hc]

private theorem sim_vec {α β : Type} {n : Nat} (xs : Vector α n) {f : α → Build β} (each : ∀ x, PortsKept (f x)) :
    PortsKept (xs.mapM f) := by
  apply sim_of_map (g := fun v : Vector β n => v.toArray.toList)
    (fun a b eq => Vector.toArray_inj.mp (Array.toList_inj.mp eq))
  have eq : (fun v : Vector β n => v.toArray.toList) <$> xs.mapM f = xs.toList.mapM f := by
    rw [show (fun v : Vector β n => v.toArray.toList) = Array.toList ∘ Vector.toArray from rfl, comp_map,
      Vector.toArray_mapM, Array.toList_mapM]; rfl
  rw [eq]
  exact keepPorts_list _ each

private theorem sim_gate (a b c : Ext) : PortsKept (gate a b c) := by
  unfold gate
  refine sim_get_bind (fun _ _ hv _ => by simp only [hv]) fun _ => ?_
  repeat first | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
               | with_reducible apply sim_free | with_reducible apply sim_vec | split
               | exact sim_modify _ fun _ _ hv hc => by simp [hv, hc]

private theorem sim_valValue (v : Val) : PortsKept v.value := by
  unfold Val.value
  exact sim_get_bind (fun _ _ hv _ => by simp only [hv]) fun _ => PortActions.pure _

/-- One step of a proof that a run simulates. -/
macro "sim_step" : tactic => `(tactic| first
  | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
  | with_reducible apply sim_free | with_reducible apply sim_constant | with_reducible apply sim_join
  | with_reducible apply sim_gate | with_reducible apply sim_wordValue | with_reducible apply sim_valValue
  | with_reducible apply sim_option | with_reducible apply sim_guard | with_reducible apply sim_failure
  | with_reducible apply sim_vec | with_reducible apply keepPorts_map | with_reducible apply keepPorts_list
  | with_reducible apply keepPorts_fold | with_reducible apply keepPorts_for
  | with_reducible apply state_get | with_reducible apply state_set | with_reducible apply state_modify
  | with_reducible apply state_lift | with_reducible apply state_option | with_reducible apply state_guard
  | with_reducible apply state_failure | with_reducible apply sim_state_run
  | split)

private theorem sim_limbs (v : Val) : PortsKept v.limbs := by unfold Val.limbs; repeat sim_step

private theorem sim_add (a b : Val) : PortsKept (a.add b) := by unfold Val.add; repeat sim_step

private theorem sim_mul (a b : Val) : PortsKept (a.mul b) := by
  have scale (x : Ext) (k l : E) : PortsKept (Val.scale x k l) := by
    unfold Val.scale; repeat first | with_reducible apply sim_limbs | sim_step
  unfold Val.mul; repeat first | with_reducible apply scale | with_reducible apply sim_limbs | sim_step

private theorem sim_assertEq (a b : Val) : PortsKept (a.assertEq b) := by
  unfold Val.assertEq; repeat first | with_reducible apply sim_limbs | sim_step

/-- One step of a proof that a run of the arithmetic simulates. -/
macro "sim_arith" : tactic => `(tactic| first
  | with_reducible apply sim_add | with_reducible apply sim_mul | with_reducible apply sim_assertEq
  | with_reducible apply sim_limbs | sim_step)

private theorem sim_booleans (bs : List Bool) : PortsKept (booleans bs) := by unfold booleans; repeat sim_arith

private theorem sim_eqKernel (xs : List Val) : PortsKept (eqKernel xs) := by unfold eqKernel; repeat sim_arith

private theorem sim_product (xs : List Val) : PortsKept (product xs) := keepPorts_fold _ _ fun _ _ => sim_mul _ _

private theorem sim_mux (sel on off : Val) : PortsKept (mux sel on off) := by unfold mux; repeat sim_arith

private theorem sim_addTo (d : List (Val × Val)) (entry value : Val) : PortsKept (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact PortActions.pure _
  | cons p rest ih => rw [OneHot.addTo]; repeat first | exact ih | sim_arith

private theorem sim_select (o : OneHot) (values : List Val) : PortsKept (o.select values) := by
  unfold OneHot.select; repeat first | with_reducible apply sim_addTo | sim_arith

private theorem sim_mask (o : OneHot) : PortsKept o.mask := by unfold OneHot.mask; repeat sim_arith

private theorem sim_oneHot (low high value : Nat) : PortsKept (OneHot.new low high value) := by
  unfold OneHot.new
  repeat first | with_reducible apply sim_booleans | with_reducible apply sim_eqKernel | sim_arith

theorem OneHot.new_sim (low high value : Nat) : Sim (OneHot.new low high value) :=
  sim_of_kept (sim_oneHot low high value)

theorem Sim.mapM {α β : Type} {xs : List α} {f : α → Build β} (each : ∀ x, Sim (f x)) : Sim (xs.mapM f) :=
  sim_of_kept (keepPorts_list xs fun x => kept_of_sim (each x))

private theorem sim_optionMap {α β : Type} (o : Option α) {f : α → Build β} (h : ∀ a, PortsKept (f a)) :
    PortsKept (o.mapM f) := by
  cases o
  · exact PortActions.pure _
  · exact keepPorts_map _ (h _)

/-- One step of a proof that a run of the stacking simulates. -/
macro "sim_stack" : tactic => `(tactic| first
  | with_reducible apply sim_booleans | with_reducible apply sim_eqKernel | with_reducible apply sim_select
  | with_reducible apply sim_mask | with_reducible apply sim_oneHot | with_reducible apply sim_mux
  | with_reducible apply sim_product | with_reducible apply sim_optionMap | sim_arith)

attribute [local instance] lexOrd

private theorem sim_hints (value start stop : Nat) : PortsKept (Universal.hints value start stop) := by
  unfold Universal.hints; repeat sim_stack

private theorem sim_powerOf (bits : List Val) : PortsKept (Universal.powerOf bits) := by
  unfold Universal.powerOf; repeat sim_stack

private theorem sim_power (kappa : OneHot) (count : Nat) : PortsKept (Universal.power kappa count) :=
  sim_select _ _

private theorem sim_logSize (total : Total) (floor : Nat) : PortsKept (Universal.logSize total floor) := by
  have bits (power : Val) (exponent start stop : Nat) :
      PortsKept (Universal.exponentBits power exponent start stop) := by
    unfold Universal.exponentBits
    repeat first | with_reducible apply sim_hints | with_reducible apply sim_powerOf | sim_stack
  unfold Universal.logSize; repeat first | with_reducible apply bits | sim_stack

private theorem sim_lanes (stack : OneHot) (bits : List Val) (total : Total) :
    PortsKept (Universal.lanes stack bits total) := by
  unfold Universal.lanes; repeat sim_stack

private theorem sim_order (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) :
    PortsKept (Order.new memory heights sources) := by
  dsimp only [Order.new]; repeat first | with_reducible apply sim_power | sim_stack

private theorem sim_greater (a b : Source) : PortsKept (Order.greater a b) := by
  unfold Order.greater; repeat sim_stack

private theorem sim_layOut (kappas : List Source) : PortsKept (Order.layOut kappas) := by
  simp only [Order.layOut, Std.Legacy.Range.forIn_eq_forIn_range']
  repeat first | with_reducible apply sim_greater | with_reducible apply sim_power | sim_stack

theorem Stacking.new_sim (memory : OneHot) (heights : List OneHot) (l : Spec.Verifier.Layout) :
    Sim (Universal.Stacking.new memory heights l) := by
  apply sim_of_kept
  unfold Stacking.new
  repeat first | with_reducible apply sim_order | with_reducible apply sim_layOut
               | with_reducible apply sim_logSize | with_reducible apply sim_lanes | sim_stack

end VerifierCircuit.Proof
