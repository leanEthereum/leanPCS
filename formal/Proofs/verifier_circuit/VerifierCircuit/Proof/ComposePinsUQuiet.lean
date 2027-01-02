module

public import VerifierCircuit.Proof.ComposePinsSwitch
public import Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas

/-! # Universal steps that perform no join

The selection and the mask of a one-hot, the scalar read with padding, the switched sumcheck, the masked points, the
slots of the bus GKR, the round selectors of the Keccak reduction and the out-of-domain point perform no join. Each
lemma extends `quiet_step`. `StateQuietly` is `WalkQuietly` for any state over the recorder.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `OneHot.addTo` performs no join. -/
theorem OneHot.addTo_quiet (d : List (Val × Val)) (entry value : Val) : Quietly (OneHot.addTo d entry value) := by
  induction d with
  | nil => exact Quietly.pure _
  | cons p rest ih => rw [OneHot.addTo]; repeat first | exact ih | quiet_step

/-- The selection by a one-hot performs no join. -/
theorem OneHot.select_quiet (o : OneHot) (values : List Val) : Quietly (o.select values) := by
  unfold OneHot.select; repeat first | apply OneHot.addTo_quiet | quiet_step

/-- The mask of a one-hot performs no join. -/
theorem OneHot.mask_quiet (o : OneHot) : Quietly o.mask := by unfold OneHot.mask; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply OneHot.select_quiet | apply OneHot.mask_quiet)

/-- The weights of a WHIR level perform no join. -/
theorem levelWeights_quiet (k : Nat) (o : OneHot) (eq : List Val) : Quietly (Universal.Whir.levelWeights k o eq) := by
  unfold Universal.Whir.levelWeights OneHot.mask; repeat quiet_step

/-- An action on a state over the recorder that performs no join, from any state. -/
def StateQuietly {σ α : Type} (f : StateT σ Build α) : Prop := ∀ p, Quietly (f.run p)

section
variable {σ α β : Type}

/-- A pure state action performs no join. -/
theorem StateQuietly.pure (x : α) : StateQuietly (Pure.pure x : StateT σ Build α) := fun p => Quietly.pure (x,p)

/-- State actions that perform no join chain through a bind. -/
theorem StateQuietly.bind {f : StateT σ Build α} {g : α → StateT σ Build β} (first : StateQuietly f)
    (next : ∀ x, StateQuietly (g x)) : StateQuietly (f >>= g) := by
  intro p; rw [StateT.run_bind]; exact Quietly.bind (first p) fun ⟨x,u⟩ => next x u

/-- A lifted recorder action performs no join where the action performs none. -/
theorem StateQuietly.lift {f : Build α} (h : Quietly f) : StateQuietly (StateT.lift f : StateT σ Build α) :=
  fun p => Quietly.bind h fun x => Quietly.pure (x,p)

/-- A lifted option performs no join. -/
theorem StateQuietly.option (x : Option α) :
    StateQuietly (StateT.lift (StateT.lift x : Build α) : StateT σ Build α) :=
  StateQuietly.lift (Quietly.option x)

/-- A read of the state performs no join. -/
theorem StateQuietly.get : StateQuietly (get : StateT σ Build σ) := fun p => Quietly.pure (p,p)

/-- A write of the state performs no join. -/
theorem StateQuietly.set (q : σ) : StateQuietly (set q : StateT σ Build PUnit) :=
  fun _ => Quietly.pure ((),q)

/-- A map of a list by state actions that perform no join performs no join. -/
theorem StateQuietly.list (xs : List α) {f : α → StateT σ Build β} (h : ∀ x, StateQuietly (f x)) :
    StateQuietly (xs.mapM f) := by
  induction xs with
  | nil => exact StateQuietly.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]; exact StateQuietly.bind (h x) fun _ => StateQuietly.bind ih fun _ => StateQuietly.pure _

/-- A map of a vector by state actions that perform no join performs no join. -/
theorem StateQuietly.vector {n : Nat} (xs : Vector α n) {f : α → StateT σ Build β} (h : ∀ x, StateQuietly (f x)) :
    StateQuietly (xs.mapM f) := by
  intro p s a t run size
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  exact StateQuietly.list xs.toList h p (x := (a.1.toList,a.2))
    (by rw [← eq]; simp only [StateT.run_map,Option.map_eq_map,run]; rfl) size

end

/-- A map of a vector by walk steps that perform no join performs no join. -/
theorem WalkQuietly.vector {α β : Type} {n : Nat} (xs : Vector α n) {f : α → Walk β} (h : ∀ x, WalkQuietly (f x)) :
    WalkQuietly (xs.mapM f) :=
  StateQuietly.vector xs h

/-- A scalar read with padding performs no join. -/
theorem Transcript.nextScalarOr_quiet (padding : E) : WalkQuietly (Transcript.nextScalarOr padding) := by
  unfold Transcript.nextScalarOr
  refine WalkQuietly.bind WalkQuietly.get fun t => ?_
  have jp : ∀ v, WalkQuietly (do Transcript.observe v; pure v : Walk Val) := fun v =>
    WalkQuietly.bind (Transcript.observe_quiet v) fun _ => WalkQuietly.pure _
  split
  · exact WalkQuietly.bind Transcript.next_quiet jp
  · exact WalkQuietly.bind (WalkQuietly.vector _ fun _ => WalkQuietly.bind (WalkQuietly.lift (Word.free_quiet _))
      fun _ => WalkQuietly.bind (WalkQuietly.modify _) fun _ => WalkQuietly.pure _) fun _ =>
        WalkQuietly.bind (WalkQuietly.pure _) jp

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply switched_quiet | apply Mux.prod_quiet | apply Mux.list_quiet)

/-- The switched sumcheck performs no join. -/
theorem switchedSumcheck_quiet (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    WalkQuietly (switchedSumcheck claim count rounds) := by
  unfold switchedSumcheck; repeat quiet_step

/-- The masked point of the bus performs no join. -/
theorem Bus.masked_quiet (point mask : List Val) : Quietly (Bus.masked point mask) := by
  unfold Bus.masked; repeat quiet_step

/-- A masked point performs no join. -/
theorem masked_quiet (above point : List Val) : Quietly (masked above point) := by
  unfold masked; repeat quiet_step

/-- The stacked weight performs no join. -/
theorem stackedWeight_quiet (indexBits point x : List Val) : Quietly (stackedWeight indexBits point x) := by
  unfold stackedWeight; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Transcript.nextScalarOr_quiet | apply switchedSumcheck_quiet | apply Bus.masked_quiet | apply masked_quiet
  | apply stackedWeight_quiet)

/-- The slots of the bus GKR perform no join. -/
theorem GkrSlots.new_quiet (depth : OneHot) : Quietly (GkrSlots.new depth) := by
  unfold GkrSlots.new; repeat quiet_step

/-- The round selectors of the Keccak reduction perform no join. -/
theorem KeccakGkr.activeRounds_quiet (height : OneHot) (start tail : Nat) :
    Quietly (KeccakGkr.activeRounds height start tail) := by
  unfold KeccakGkr.activeRounds; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply GkrSlots.new_quiet | apply KeccakGkr.activeRounds_quiet | apply readOodU_quiet)

end VerifierCircuit.Proof.Pins
