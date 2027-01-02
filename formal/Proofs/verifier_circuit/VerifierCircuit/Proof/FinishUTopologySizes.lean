module

public import VerifierCircuit.Proof.FinishUTopologyErase
public import VerifierCircuit.Proof.SwitchTopology
public import VerifierCircuit.Proof.RingSwitchUFinish
import Batteries.Control.Lemmas
import LeanPcs.Field
import LeanVM.Parameters.Generator

/-! # Topology of the size gadgets

The one-hot of a size records the same cells for each value, and the two results agree up to their values
(`oneHotNew_topology`). Its mask, a selection and the row count gadget record a topology that the hints do not
change. The search of the class and the bits of an exponent read hint values: the class only decides a rejection,
and the bits of a constant power are the same at each hint below `2^63`, because `x` has order `2^64 - 1`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem any_value (a : Val) : Mirrors a.value a.value (fun _ _ => True) :=
  ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, trivial⟩⟩

theorem value_fixed (a : Val) : Mirrors a.value a.value (fun x y => a.cells = none → x = y) :=
  ⟨fun h run => by cases run; exact ⟨_, _, rfl, h, fun e => by simp [Val.assigned, e]⟩⟩

private theorem inverse_free {α : Type} (a : Val) {k : Val → Build α} (next : ∀ v, Mirrors (k v) (k v) Eq) :
    Mirrors (do let x ← a.value; let iv ← Val.free x⁻¹; k iv) (do let x ← a.value; let iv ← Val.free x⁻¹; k iv) Eq :=
  (any_value a).bind fun _ _ _ => Mirrors.bindEq (val_free_topology _ _) next

/-- The mask of a one-hot records a topology that the hints do not change. -/
theorem mask_topology (o : OneHot) : FixedBuild o.mask :=
  (Mirrors.foldEq _ _ fun _ _ => (add_topology _ _).bindEq fun _ => .pure rfl).bindEq fun _ => .pure rfl

/-- The one-hot of a size records the same cells at each value. The two one-hots agree up to their values. -/
theorem oneHotNew_topology (low high v w : Nat) :
    SameRuns (OneHot.new low high v) (OneHot.new low high w) (fun a b => Erase.oneHot a = Erase.oneHot b) := by
  unfold OneHot.new
  apply SameRuns.bind (SameRuns.guard _ _); intro _ _ _
  apply SameRuns.bind (SameRuns.guard _ _); intro _ _ _
  apply SameRuns.bind (booleans_topology _ _ (by simp)).sameRuns; rintro bits _ rfl
  apply SameRuns.bind (kernel_topology bits).sameRuns; rintro entries _ rfl
  apply SameRuns.bind (Mirrors.forInEq _ _ fun _ _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl).sameRuns
  rintro _ _ rfl
  apply SameRuns.pure; rfl

/-- The row count gadget of a range records a topology that the hints do not change. -/
theorem rowCountU_topology (count : Val) (height : OneHot) (floor : Nat) :
    FixedBuild (Universal.rowCount count height floor) := by
  unfold Universal.rowCount
  apply (any_value _).bind; intro _ _ _
  apply Mirrors.bindEq (booleans_topology _ _ (by simp)); intro xs
  repeat with_reducible
    first | exact .pure rfl | apply inverse_free | apply Mirrors.bindEq | apply pack_topology | apply mul_topology |
      apply add_topology | apply assertEq_topology | apply mask_topology | apply select_topology |
      apply assertEqIf_topology | apply Mirrors.forInEq | intro x | split

/-- A run that keeps the builder. -/
private structure KeepsBuilder {α : Type} (f : Build α) : Prop where
  run {s a u} : f.run s = some (a, u) → u = s

private theorem KeepsBuilder.pure {α : Type} (a : α) : KeepsBuilder (Pure.pure a : Build α) :=
  ⟨fun run => by cases run; rfl⟩

private theorem KeepsBuilder.bind {α β : Type} {f : Build α} {k : α → Build β} (hf : KeepsBuilder f)
    (hk : ∀ a, KeepsBuilder (k a)) : KeepsBuilder (f >>= k) := by
  constructor; intro s b u run
  simp only [StateT.run_bind] at run
  obtain ⟨⟨a, t⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
  rw [(hk a).run rest, hf.run first]

private theorem KeepsBuilder.value (v : Val) : KeepsBuilder v.value :=
  ⟨fun run => by cases run; rfl⟩

private theorem KeepsBuilder.mapM {α β : Type} {f : α → Build β} (h : ∀ a, KeepsBuilder (f a)) (xs : List α) :
    KeepsBuilder (xs.mapM f) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih => rw [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => .pure _

/-- The search of the class reads hint values only. -/
theorem find_topology (r : Range) (announced : List Val) (bytecode : List K) :
    SameRuns (r.find announced bytecode) (r.find announced bytecode) (fun _ _ => True) := by
  have keeps : KeepsBuilder (r.find announced bytecode) := by
    unfold Range.find
    refine (KeepsBuilder.mapM KeepsBuilder.value _).bind fun values => ?_
    split
    · exact .pure _
    · exact .pure _
  intro s t u v a b top left right
  rw [keeps.run left, keeps.run right]
  exact ⟨top, trivial⟩

/-- The hints of the bits of a value record the same cells at each value. -/
theorem hints_topology (v w start stop : Nat) :
    SameRuns (Universal.hints v start stop) (Universal.hints w start stop) Eq := by
  unfold Universal.hints
  apply SameRuns.bind (SameRuns.guard _ _); intro _ _ _
  apply SameRuns.bind (booleans_topology _ _ (by simp)).sameRuns; rintro bits _ rfl
  apply SameRuns.pure; rfl

/-- `x^e` from the bits of `e` records a topology that the hints do not change. -/
theorem powerOf_topology (bits : List Val) : FixedBuild (powerOf bits) :=
  Mirrors.foldEq _ _ fun _ _ => (mul_topology _ _).bindEq fun _ => (add_topology _ _).bindEq fun _ =>
    mul_topology _ _

private theorem gpow_inj {a b : Nat} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) (h : LeanVM.Protocol.Verifier.gpow a =
                                                                                   LeanVM.Protocol.Verifier.gpow b) : a
                                                                                       = b := by
  apply LeanVM.Parameters.gpow_injOn ha hb
  apply LeanVM.Parameters.ofK_injective
  change ofK g ^ _ = ofK g ^ _ at h
  rwa [← LeanVM.Parameters.ofK_pow, ← LeanVM.Parameters.ofK_pow] at h

/-- The bits of an exponent of `power` record the same cells at each exponent below `2^stop`. A constant power has one
exponent below `2^63`, so its constant bits are the same. -/
theorem exponentBits_topology (power : Val) (e e' start stop : Nat) (small : stop < 64) :
    SameRuns (exponentBits power e start stop) (exponentBits power e' start stop) Eq := by
  unfold exponentBits
  apply SameRuns.bind (value_fixed power).sameRuns; intro x y same
  cases cells : power.cells with
  | none =>
    obtain rfl := same cells
    split
    · apply SameRuns.bind (value_fixed power).sameRuns; intro x' y' same'
      obtain rfl := same' cells
      apply SameRuns.bind (SameRuns.guard _ _); rintro _ _ ⟨⟨el, ex⟩, er, ey⟩
      have bound : 2 ^ stop < 2 ^ 64 - 1 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show stop ≤ 63 by omega); omega
      obtain rfl := gpow_inj (by omega) (by omega) (ex.symm.trans ey)
      apply SameRuns.pure; rfl
    · apply SameRuns.bind (hints_topology _ _ _ _); rintro bits _ rfl
      apply Mirrors.sameRuns
      exact (powerOf_topology bits).bindEq fun _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl
  | some _ =>
    have other (z : E) : power ≠ .constant z := fun e => by simp [e, Val.constant] at cells
    simp only [other, ite_false]
    apply SameRuns.bind (hints_topology _ _ _ _); rintro bits _ rfl
    apply Mirrors.sameRuns
    exact (powerOf_topology bits).bindEq fun _ => (assertEq_topology _ _).bindEq fun _ => .pure rfl

end VerifierCircuit.Proof
