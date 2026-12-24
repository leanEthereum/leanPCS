-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Security.Pi1
public import LeanVM.Parameters.Field
public import LeanVM.ToMathlib.List
public import Mathlib.Logic.Function.Iterate

/-!
# Facts on the statement's π1 definitions

Small facts on `Spec.Pi1`'s definitions that π1's soundness and completeness proofs share, in a module of their own so
that both reach them without importing each other:

* the ceiling logarithm `Spec.Pi1.log2Ceil` (`le_pow_log2Ceil`, `log2Ceil_le`, `log2Ceil_pow`);
* what a shape's heap and constraint count depend on (`heap_congr`, `constraintCount_congr`), its heights below its
  constraint variables (`height_le_constraintVars`);
* sizes: the coordinate functionals (`size_coordinateFunctionals`), a column placed into a stack's words
  (`size_placeLimb`, `size_placeE`);
* the two deployed shapes (`shape_cases`, `heights_length`);
* a list over `E` read with `[i]!` (`list_getElem!_eq_getD`), repeated squaring (`iterate_square`).
-/

@[expose] public section

namespace Pi1

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Prover

/-! ## The ceiling logarithm -/

/-- `v ≤ 2 ^ log2Ceil v`. -/
theorem le_pow_log2Ceil (v : ℕ) : v ≤ 2 ^ log2Ceil v := by
  unfold log2Ceil
  split
  next => rw [Nat.pow_zero]; omega
  next => have := Nat.lt_log2_self (n := v - 1); omega

/-- `log2Ceil v ≤ k` when `v ≤ 2^k`. -/
theorem log2Ceil_le {v k : ℕ} (hv : v ≤ 2 ^ k) : log2Ceil v ≤ k := by
  unfold log2Ceil
  split
  next => omega
  next =>
    have := (Nat.log2_lt (n := v - 1) (k := k) (by omega)).mpr (by omega)
    omega

/-- `log2Ceil (2^r) = r`. -/
theorem log2Ceil_pow (r : ℕ) : log2Ceil (2 ^ r) = r :=
  le_antisymm (log2Ceil_le le_rfl) ((Nat.pow_le_pow_iff_right (by decide)).mp (le_pow_log2Ceil (2 ^ r)))

/-! ## Shapes -/

/-- A shape's heap depends only on its memory and bytecode sizes and its heights. -/
theorem heap_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : s.heap = s'.heap := by
  unfold Shape.heap
  rw [h1, h2, h3]

/-- `constraintCount` depends only on the memory size and the heights. -/
theorem constraintCount_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h3 : s.heights = s'.heights) :
    constraintCount s = constraintCount s' := by
  unfold constraintCount
  rw [h1, h3]

/-- A table's height is at most the shape's constraint variables `r_W`. -/
theorem height_le_constraintVars (shape : Shape) (op : ℕ) : shape.heights.getD op 0 ≤ shape.constraintVars := by
  unfold Shape.constraintVars
  rw [List.getD_eq_getElem?_getD]
  cases h : shape.heights[op]? with
  | none => exact Nat.zero_le _
  | some v => exact (List.foldl_max_ge _ _).2 v (List.mem_of_getElem? h)

/-- A deployed shape is `Data.reference` or `Data.bench8`. -/
theorem shape_cases {S : Shape} (hS : S ∈ Security.Pi1.shapes) : S = Data.reference ∨ S = Data.bench8 := by
  simpa [Security.Pi1.shapes] using hS

/-- A deployed shape has six table heights. -/
theorem heights_length {S : Shape} (hS : S ∈ Security.Pi1.shapes) : S.heights.length = 6 := by
  rcases shape_cases hS with rfl | rfl <;> rfl

/-! ## Sizes -/

/-- There are `r` coordinate functionals. -/
theorem size_coordinateFunctionals (r : ℕ) : (coordinateFunctionals r).size = r := by
  simp [coordinateFunctionals]

/-- Writing entries one at a time keeps an array's size. -/
private theorem size_foldl_set! {α : Type} (f : α → ℕ) (g : α → K) :
    ∀ (l : List α) (w : Array K), (l.foldl (fun w k ↦ w.set! (f k) (g k)) w).size = w.size
  | [], _ => rfl
  | k :: l, w => by rw [List.foldl_cons, size_foldl_set! f g l, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- Placing a limb of a column into a stack's words keeps their size. -/
theorem size_placeLimb (layout : StackLayout) (column : Column) (limb : ℕ) (novel words : Array K) :
    (placeLimb layout column limb novel words).size = words.size := by
  unfold placeLimb
  split
  · rfl
  · exact size_foldl_set! _ _ _ _

/-- Placing an `E` column's three limbs into a stack's words keeps their size. -/
theorem size_placeE (layout : StackLayout) (column : Column) (novel : Array E) (words : Array K) :
    (placeE layout column novel words).size = words.size := by
  unfold placeE
  generalize (limbArrays novel).zipIdx = l
  induction l generalizing words with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, size_placeLimb]

/-! ## Lists and powers -/

/-- `l[i]!` is `l.getD i 0`, for a list over `E`. -/
theorem list_getElem!_eq_getD (l : List E) (i : ℕ) : l[i]! = l.getD i 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

/-- Squaring `m` times is the power `2^m`. -/
theorem iterate_square {M : Type*} [Monoid M] (x : M) : ∀ m : ℕ, (fun y : M ↦ y * y)^[m] x = x ^ 2 ^ m
  | 0 => by rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_square x m, ← pow_two, ← pow_mul, pow_succ]

end Pi1

end
