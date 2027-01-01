module

public import VerifierCircuit.Proof.FinishPorts
public import Spec.VerifierCircuit.Walk
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- Preservation of the ordered public ports across ordinary builder and transcript actions. -/
class PortActions (m : Type → Type) [Monad m] where
  keeps {α : Type} : m α → Prop
  pure {α : Type} (x : α) : keeps (pure x)
  bind {α β : Type} {f : m α} {g : α → m β} : keeps f → (∀ x, keeps (g x)) → keeps (f >>= g)

abbrev PortsKept {m : Type → Type} [Monad m] [PortActions m] {α : Type} (f : m α) := PortActions.keeps f

variable [inv : BuilderInvariant]

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
include inv in
instance : PortActions Build where
  keeps := KeepsPorts
  pure := KeepsPorts.pure
  bind := KeepsPorts.bind

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
include inv in
instance : PortActions Walk where
  keeps f := ∀ t, KeepsPorts (f.run t)
  pure x t := KeepsPorts.pure (x,t)
  bind := by
    intro α β f g first next t; rw [StateT.run_bind]
    apply KeepsPorts.bind (first t); rintro ⟨x,u⟩; exact next x u

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_lift {α : Type} {f : Build α} (h : PortsKept f) : PortsKept (liftM f : Walk α) :=
  fun t => KeepsPorts.bind h fun x => KeepsPorts.pure (x,t)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_option {α : Type} (x : Option α) : PortsKept (liftM x : Build α) := by
  constructor; intro s t a eq; cases x <;> cases eq; exact inv.refl _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_get : PortsKept (get : Walk Transcript) := fun t => KeepsPorts.pure (t,t)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_set (t : Transcript) : PortsKept (set t : Walk Unit) := fun _ => KeepsPorts.pure ((),t)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_modify (f : Transcript → Transcript) : PortsKept (modify f : Walk Unit) :=
  fun t => KeepsPorts.pure ((),f t)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_failure {α : Type} : PortsKept (failure : Walk α) := by
  intro t; constructor; intro s u a h; simp [Option.failure_eq_none] at h

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_buildFailure {α : Type} : PortsKept (failure : Build α) := by
  constructor; intro s u a h; simp [Option.failure_eq_none] at h

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_guard (p : Prop) [Decidable p] : PortsKept (guard (f := Build) p) := by
  by_cases h : p
  · simpa [h] using (PortActions.pure (m := Build) ())
  · simpa [h] using (keepPorts_buildFailure (α := Unit))

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_walkGuard (p : Prop) [Decidable p] : PortsKept (guard (f := Walk) p) := by
  by_cases h : p
  · simpa [h] using (PortActions.pure (m := Walk) ())
  · simpa [h] using (keepPorts_failure (α := Unit))

omit inv in
theorem keepPorts_map {m : Type → Type} [Monad m] [LawfulMonad m] [PortActions m]
    {α β : Type} {f : m α} (g : α → β) (h : PortsKept f) : PortsKept (g <$> f) := by
  rw [← bind_pure_comp]; exact PortActions.bind h (fun _ => PortActions.pure _)

omit inv in
theorem keepPorts_list {m : Type → Type} [Monad m] [LawfulMonad m] [PortActions m]
    {α β : Type} (xs : List α) {f : α → m β} (h : ∀ x, PortsKept (f x)) : PortsKept (xs.mapM f) := by
  induction xs with
  | nil => exact PortActions.pure _
  | cons x xs ih =>
      rw [List.mapM_cons]; exact PortActions.bind (h x) (fun _ => PortActions.bind ih (fun _ => PortActions.pure _))

omit inv in
theorem keepPorts_fold {m : Type → Type} [Monad m] [PortActions m]
    {α β : Type} (xs : List α) (a : β) {f : β → α → m β} (h : ∀ v x, PortsKept (f v x)) : PortsKept
    (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact PortActions.pure _
  | cons x xs ih => rw [List.foldlM_cons]; exact PortActions.bind (h a x) ih

omit inv in
theorem keepPorts_for {m : Type → Type} [Monad m] [PortActions m]
    {α β : Type} (xs : List α) (a : β) {f : α → β → m (ForInStep β)} (h : ∀ x v, PortsKept (f x v)) :
    PortsKept (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact PortActions.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact PortActions.bind (h _ _) fun step => by cases step <;> first | apply PortActions.pure | apply ih

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_vec {α β : Type} {n : Nat} (xs : Vector α n) {f : α → Build β}
    (each : ∀ x, PortsKept (f x)) : PortsKept (xs.mapM f) := by
  constructor; intro s t a run
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  exact (show KeepsPorts _ from keepPorts_list xs.toList each).eq (a :=
      a.toList) (by rw [← eq]; simp only [StateT.run_map,run]; rfl)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_keccak [PermutationInvariant inv] (a : Lanes) : PortsKept (keccak_f a) := by
  constructor; intro s t out run
  simp only [keccak_f,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · exact (show KeepsPorts _ from keepPorts_vec _ KeepsPorts.constant).eq run
  · obtain ⟨⟨lanes,b⟩,alloc,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    exact inv.trans ((show KeepsPorts _ from keepPorts_vec _ KeepsPorts.free).eq alloc)
      (PermutationInvariant.permutation (inv := inv) b _ (free_vector_bounds alloc))

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_valValue (v : Val) : PortsKept v.value := by constructor; rintro s _ _ ⟨⟩; exact inv.refl s

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem keepPorts_valFree (v : E) : PortsKept (Val.free v) := by
  unfold Val.free; exact keepPorts_map _ (keepPorts_vec _ KeepsPorts.free)

end VerifierCircuit.Proof
