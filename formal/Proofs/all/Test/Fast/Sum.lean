module

public import Test.Fast.Field
public import Test.Fast.Par
public import LeanPCS.Spec.Prover.Mle

/-!
# Sums by tasks, proved equal to the loops

`sumCoeffs` (a round polynomial: the coefficient lists of a sumcheck's terms, added) and `sumRange` (a sum in `E`)
are loops over `0 … n − 1`. Both additions are associative with a neutral element (the empty list, `0`), so a sum
over a range is the sum of the sums over its two halves: `sumTree` and `sumTreeE` compute the halves of a long
range by tasks, recursively, and add them (`sumTree_eq`, `sumTreeE_eq`).
-/

open LeanPCS

namespace Test.Fast

open Spec.Field Spec.Prover

@[expose] public section

/-! ## Coefficient lists -/

/-- The terms `v i`, `i ∈ l`, added to `acc`, in order: `sumCoeffs`' loop. -/
@[specialize] def foldCoeffs (v : Nat → List E) (acc : List E) (l : List Nat) : List E :=
  l.foldl (fun a i ↦ addCoeffs a (v i)) acc

theorem addCoeffs_nil_left (b : List E) : addCoeffs [] b = b := by cases b <;> rfl

theorem addCoeffs_nil_right (a : List E) : addCoeffs a [] = a := by cases a <;> rfl

theorem addCoeffs_assoc (a b c : List E) : addCoeffs (addCoeffs a b) c = addCoeffs a (addCoeffs b c) := by
  induction a generalizing b c with
  | nil => simp only [addCoeffs_nil_left]
  | cons x a ih =>
    cases b with
    | nil => simp only [addCoeffs_nil_left, addCoeffs_nil_right]
    | cons y b =>
      cases c with
      | nil => simp only [addCoeffs, addCoeffs_nil_right]
      | cons z c => simp only [addCoeffs, ih, E.add_assoc']

theorem foldCoeffs_acc (v : Nat → List E) (acc : List E) (l : List Nat) :
    foldCoeffs v acc l = addCoeffs acc (foldCoeffs v [] l) := by
  induction l generalizing acc with
  | nil => simp only [foldCoeffs, List.foldl_nil, addCoeffs_nil_right]
  | cons i l ih =>
    simp only [foldCoeffs, List.foldl_cons, addCoeffs_nil_left] at ih ⊢
    rw [ih, ih (v i), addCoeffs_assoc]

theorem foldCoeffs_append (v : Nat → List E) (l₁ l₂ : List Nat) :
    foldCoeffs v [] (l₁ ++ l₂) = addCoeffs (foldCoeffs v [] l₁) (foldCoeffs v [] l₂) := by
  rw [foldCoeffs, List.foldl_append, ← foldCoeffs, foldCoeffs_acc]
  rfl

/-- The terms `v lo … v (lo + len − 1)` added: below `2^12` terms a loop, else the two halves, the first by a task
while this one computes the second. -/
@[specialize] def sumTree (v : Nat → List E) (lo len : Nat) : List E :=
  if len ≤ 2 ^ 12 then foldCoeffs v [] (List.range' lo len)
  else
    let half := len / 2
    let first := Task.spawn fun _ ↦ sumTree v lo half
    let second := sumTree v (lo + half) (len - half)
    addCoeffs first.get second
termination_by len
decreasing_by all_goals omega

theorem sumTree_eq (v : Nat → List E) (lo len : Nat) :
    sumTree v lo len = foldCoeffs v [] (List.range' lo len) := by
  induction len using Nat.strongRecOn generalizing lo with
  | _ len ih =>
    rw [sumTree]
    split
    · rfl
    · simp only [get_spawn]
      rw [ih (len / 2) (by omega), ih (len - len / 2) (by omega), ← foldCoeffs_append,
        show lo + len / 2 = lo + 1 * (len / 2) by omega, List.range'_append,
        show len / 2 + (len - len / 2) = len by omega]

/-- `sumCoeffs` by `sumTree`. -/
@[specialize] def sumCoeffsPar (k n : Nat) (v : Nat → List E) : List E := addCoeffs (List.replicate k 0) (sumTree v 0 n)

@[csimp] theorem sumCoeffs_eq : @sumCoeffs = @sumCoeffsPar := by
  funext k n v
  rw [sumCoeffsPar, sumTree_eq, ← foldCoeffs_acc, foldCoeffs, sumCoeffs, List.range_eq_range']

/-! ## Sums in `E` -/

/-- The terms `f i`, `i ∈ l`, added to `acc`, in order. -/
@[specialize] def foldE (f : Nat → E) (acc : E) (l : List Nat) : E := l.foldl (fun a i ↦ a + f i) acc

theorem foldE_acc (f : Nat → E) (acc : E) (l : List Nat) : foldE f acc l = acc + foldE f 0 l := by
  induction l generalizing acc with
  | nil => simp [foldE, E.add_zero']
  | cons i l ih =>
    simp only [foldE, List.foldl_cons] at ih ⊢
    rw [ih, ih (0 + f i), E.zero_add', E.add_assoc']

theorem foldE_append (f : Nat → E) (l₁ l₂ : List Nat) :
    foldE f 0 (l₁ ++ l₂) = foldE f 0 l₁ + foldE f 0 l₂ := by
  rw [foldE, List.foldl_append, ← foldE, foldE_acc]
  rfl

/-- The terms `f lo … f (lo + len − 1)` added: below `2^12` terms a loop, else the two halves, the first by a task
while this one computes the second. -/
@[specialize] def sumTreeE (f : Nat → E) (lo len : Nat) : E :=
  if len ≤ 2 ^ 12 then foldE f 0 (List.range' lo len)
  else
    let half := len / 2
    let first := Task.spawn fun _ ↦ sumTreeE f lo half
    let second := sumTreeE f (lo + half) (len - half)
    first.get + second
termination_by len
decreasing_by all_goals omega

theorem sumTreeE_eq (f : Nat → E) (lo len : Nat) : sumTreeE f lo len = foldE f 0 (List.range' lo len) := by
  induction len using Nat.strongRecOn generalizing lo with
  | _ len ih =>
    rw [sumTreeE]
    split
    · rfl
    · simp only [get_spawn]
      rw [ih (len / 2) (by omega), ih (len - len / 2) (by omega), ← foldE_append,
        show lo + len / 2 = lo + 1 * (len / 2) by omega, List.range'_append,
        show len / 2 + (len - len / 2) = len by omega]

theorem sumRange_foldE (n : Nat) (f : Nat → E) : sumRange n f = foldE f 0 (List.range n) := by
  induction n with
  | zero => simp [sumRange, foldE]
  | succ n ih =>
    rw [sumRange, Nat.fold_succ, ← sumRange, ih, List.range_succ]
    simp [foldE, List.foldl_append]

/-- `sumRange` by `sumTreeE`. -/
@[specialize] def sumRangePar (n : Nat) (f : Nat → E) : E := sumTreeE f 0 n

@[csimp] theorem sumRange_eq : @sumRange = @sumRangePar := by
  funext n f
  rw [sumRangePar, sumTreeE_eq, sumRange_foldE, List.range_eq_range']

end

/-- info: 'Test.Fast.sumCoeffs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.sumCoeffs_eq

/-- info: 'Test.Fast.sumRange_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.sumRange_eq

end Test.Fast
