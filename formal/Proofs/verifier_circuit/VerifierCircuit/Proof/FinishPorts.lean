module

public import VerifierCircuit.Proof.FinishWindow
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A transitive relation preserved by builder operations that leave the public port list alone. -/
class BuilderInvariant where
  rel : Builder → Builder → Prop
  refl (s) : rel s s
  trans {s t u} : rel s t → rel t u → rel s u
  free {s t v i} : (Word.free v).run s = some (i,t) → rel s t
  constant {s t v i} : (Word.constant v).run s = some (i,t) → rel s t
  join {s t x y} : (Spec.VerifierCircuit.join x y).run s = some ((),t) → rel s t
  gate {s t : Builder} (g : Gate) : rel s t → Bounded g.d t →
    (∀ i ∈ g.d.toList, i = 0 ∨ s.values.size ≤ i) → rel s {t with circuit.gates := t.circuit.gates.push g}

/-- A recorder phase may also emit a permutation with freshly allocated output. -/
class PermutationInvariant (inv : BuilderInvariant) : Prop where
  permutation (s : Builder) (p :
      Permutation) : Bounded p.output s → inv.rel s {s with circuit.permutations := s.circuit.permutations.push p}

/-- Some recording phases also append shuffles of freshly allocated destinations. -/
class ShuffleInvariant (inv : BuilderInvariant) : Prop where
  shuffle (s : Builder) (p : Shuffle) :
    (∀ r ∈ p.dst, Bounded r.1 s ∧ Bounded r.2 s) → inv.rel s {s with circuit.shuffles := s.circuit.shuffles.push p}

instance portInvariant : BuilderInvariant where
  rel s t := t.circuit.ports = s.circuit.ports
  refl _ := rfl
  trans h k := k.trans h
  free := by rintro _ _ _ _ ⟨⟩; rfl
  constant := by
    intro s t v i run
    cases h : s.constants[v]? <;> simp [Word.constant,h,Word.free] at run <;> obtain ⟨_,rfl⟩ := run <;> rfl
  join := by rintro _ _ _ _ ⟨⟩; rfl
  gate _ same _ _ := same

instance : PermutationInvariant portInvariant where
  permutation _ _ _ := rfl

instance : ShuffleInvariant portInvariant where
  shuffle _ _ _ := rfl

theorem free_list_bounds (vs : List UInt64) {s t : Builder} {ws : List Word}
    (run : (vs.mapM Word.free).run s = some (ws,t)) :
    s.values.size ≤ t.values.size ∧ ∀ i ∈ ws, s.values.size ≤ i ∧ i < t.values.size := by
  induction vs generalizing s ws with
  | nil => cases run; exact ⟨Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    change ((vs.mapM Word.free).run
        {s with values := s.values.push v, parent := s.parent.push s.values.size}).bind _ = _ at run
    obtain ⟨⟨tail,b⟩,next,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    obtain ⟨sz,range⟩ := ih next
    simp only [Array.size_push] at sz
    refine ⟨by omega,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | tail
    · exact ⟨le_rfl,sz⟩
    · have h := range i tail
      simp only [Array.size_push] at h
      exact ⟨by omega,h.2⟩

/-- The words returned by a vector allocation lie in its new interval of cell indices. -/
theorem free_vector_range {n : Nat} {vs : Vector UInt64 n} {ws : Vector Word n} {s t : Builder}
    (run : (vs.mapM Word.free).run s = some (ws,t)) :
    ∀ i ∈ ws.toList, s.values.size ≤ i ∧ i < t.values.size := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.free) = vs.toList.mapM Word.free := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  apply (free_list_bounds vs.toList (s := s) (ws := ws.toList) ?_).2
  rw [← eq]; simp only [StateT.run_map,run]; rfl

/-- A vector of fresh outputs is bounded even when the operation's input words are unrestricted. -/
theorem free_vector_bounds {n : Nat} {vs : Vector UInt64 n} {ws : Vector Word n} {s t : Builder}
    (run : (vs.mapM Word.free).run s = some (ws,t)) : Bounded ws t :=
  fun j h => (free_vector_range run j h).2

variable [inv : BuilderInvariant]

structure KeepsPorts {α : Type} (f : Build α) : Prop where
  eq : ∀ {s t a}, f.run s = some (a,t) → inv.rel s t

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.pure {α : Type} (a : α) : KeepsPorts (pure a) := by constructor; rintro s _ _ ⟨⟩; exact inv.refl s
variable {inv} in
private theorem kp_guard (p : Prop) [Decidable p] : KeepsPorts (guard p) := by
  by_cases h : p
  · simpa [h] using (KeepsPorts.pure ())
  · constructor; intro s t a he; simp [h,Option.failure_eq_none] at he
set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.bind {α β : Type} {f : Build α} {g : α → Build β} (a : KeepsPorts f) (b : ∀ x, KeepsPorts (g x)) :
    KeepsPorts (f >>= g) := by
  constructor
  intro s t y he
  cases ra : f.run s with
  | none => simp [ra] at he
  | some z =>
    obtain ⟨x,u⟩ := z
    simp [ra] at he
    exact inv.trans (a.eq ra) ((b x).eq he)
variable {inv} in
private theorem kp_map {α β : Type} (g : α → β) {f : Build α} (a : KeepsPorts f) : KeepsPorts (g <$> f) := by
  rw [← bind_pure_comp]; exact KeepsPorts.bind a (fun x => KeepsPorts.pure _)
variable {inv} in
private theorem kp_list {α β : Type} (xs : List α) {f : α → Build β} (h : ∀ a, KeepsPorts (f a)) :
    KeepsPorts (xs.mapM f) := by
  induction xs with
  | nil => exact KeepsPorts.pure _
  | cons a xs ih =>
      rw [List.mapM_cons]; exact KeepsPorts.bind (h a) (fun _ => KeepsPorts.bind ih (fun _ => KeepsPorts.pure _))
variable {inv} in
private theorem kp_vec {α β : Type} {n : Nat} (xs : Vector α n) {f : α → Build β} (h : ∀ a, KeepsPorts (f a)) :
    KeepsPorts (xs.mapM f) := by
  constructor
  intro s t a he
  have eq : Array.toList <$> (Vector.toArray <$> xs.mapM f) = xs.toList.mapM f := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  apply (kp_list xs.toList h).eq (a := a.toList)
  rw [← eq]
  simp only [StateT.run_map,he]; rfl
variable {inv} in
private theorem kp_for {α β : Type} (xs : List α) (a : β) {f : α → β → Build (ForInStep β)}
    (h : ∀ x b, KeepsPorts (f x b)) : KeepsPorts (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact KeepsPorts.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact KeepsPorts.bind (h _ _) (fun step => by cases step <;> first | apply KeepsPorts.pure | apply ih)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.free (x : UInt64) : KeepsPorts (Word.free x) := ⟨fun run => inv.free run⟩
set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.constant (x : UInt64) : KeepsPorts (Word.constant x) := ⟨fun run => inv.constant run⟩
set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.join (x y : Word) : KeepsPorts (join x y) := ⟨fun {s t a} run => by cases a; exact inv.join run⟩

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.gate (a b c : Ext) : KeepsPorts (gate a b c) := by
  constructor; intro s t out run
  simp only [Spec.VerifierCircuit.gate,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run
    apply inv.gate _ (inv.free (s := s) (v := _) rfl)
    · intro i hi
      change i ∈ [s.values.size,0,0] at hi
      change i < (s.values.push _).size
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hi
      rw [Array.size_push]
      rcases hi with rfl | rfl
      · exact Nat.lt_succ_self _
      · exact Nat.zero_lt_succ _
    · intro i hi
      change i ∈ [s.values.size,0,0] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hi
      exact hi.elim (fun e => .inr e.ge) Or.inl
  · obtain ⟨⟨d,u⟩,alloc,last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    exact inv.gate _ ((kp_vec _ KeepsPorts.free).eq alloc) (free_vector_bounds alloc)
      (fun j hj => .inr (free_vector_range alloc j hj).1)

variable {inv} in
private theorem kp_limbs (v : Val) : KeepsPorts v.limbs := by
  unfold Val.limbs
  split
  · exact kp_vec _ KeepsPorts.constant
  · split
    · exact KeepsPorts.pure _
    · exact KeepsPorts.bind (kp_vec _ KeepsPorts.constant) (fun _ => KeepsPorts.gate _ _ _)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.add (a b : Val) : KeepsPorts (a.add b) := by
  unfold Val.add
  repeat first | apply KeepsPorts.gate | apply kp_map | apply KeepsPorts.pure | apply KeepsPorts.bind | intro x | split

variable {inv} in
private theorem kp_scale (d : Ext) (k l : E) : KeepsPorts (Val.scale d k l) := by
  unfold Val.scale
  repeat first | apply KeepsPorts.gate | apply kp_limbs | apply KeepsPorts.pure | apply KeepsPorts.bind | intro x
               | split

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.mul (a b : Val) : KeepsPorts (a.mul b) := by
  unfold Val.mul
  repeat first | apply kp_scale | apply KeepsPorts.gate | apply kp_limbs | apply KeepsPorts.pure | apply KeepsPorts.bind
               | intro x | split

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem KeepsPorts.assertEq (a b : Val) : KeepsPorts (a.assertEq b) := by
  unfold Val.assertEq
  repeat first | apply kp_guard | apply kp_limbs | apply KeepsPorts.pure | apply KeepsPorts.join | apply kp_for
               | apply KeepsPorts.bind | intro x | split

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem booleans_ports (bs : List Bool) : KeepsPorts (booleans bs) := by
  unfold booleans
  repeat first | apply KeepsPorts.mul | apply KeepsPorts.add | apply KeepsPorts.assertEq | apply KeepsPorts.free
               | apply KeepsPorts.pure | apply kp_list | apply kp_for | apply KeepsPorts.bind | intro x

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem pack_ports (xs : List Val) (start : Nat) : KeepsPorts (pack xs start) := by
  unfold pack
  repeat first | apply kp_guard | apply kp_limbs | apply KeepsPorts.mul | apply KeepsPorts.add | apply KeepsPorts.pure
               | apply kp_list | apply kp_for | apply KeepsPorts.bind | intro x

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem bits_ports (i : Word) (start : Nat) : KeepsPorts (bits i start) := by
  have value : KeepsPorts (Word.value i) := by
    constructor
    intro s t v he
    cases h : s.values[i]? <;> simp [Word.value,h] at he
    obtain ⟨_,rfl⟩ := he
    exact inv.refl _
  exact KeepsPorts.bind value (fun _ => KeepsPorts.bind (booleans_ports _) (fun _ =>
    KeepsPorts.bind (pack_ports _ _) (fun _ => KeepsPorts.bind (KeepsPorts.assertEq _ _) (fun _ => KeepsPorts.pure _))))

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem limbs_ports (v : Val) : KeepsPorts v.limbs := kp_limbs v

end VerifierCircuit.Proof
