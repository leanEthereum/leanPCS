-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Security.Pi1
public import LeanVM.Parameters.Field
public import LeanVM.ToMathlib.List

/-!
# Facts on the statement's π1 definitions

Small facts on `Spec.Pi1`'s definitions that π1's soundness and completeness proofs share, in a module of their own so
that both reach them without importing each other:

* the ceiling logarithm `Spec.Pi1.log2Ceil` (`le_pow_log2Ceil`, `log2Ceil_le`, `log2Ceil_pow`);
* a table's height (`heights_getD`); a valid shape (`validate_iff`: six tables, a memory of at least two cells, every height at most `31`, `SHA3`'s at
  least `7`);
* what a shape's heap, constraint variables and constraint count depend on (`heap_congr`, `constraintVars_congr`,
  `constraintCount_congr`), its heights and memory below its constraint variables (`height_le_constraintVars`,
  `logMemory_le_constraintVars`);
* sizes: the coordinate functionals (`size_coordinateFunctionals`), a column placed into a stack's words
  (`size_placeLimb`, `size_placeE`);
* `StackLayout.new`'s step (`layoutStep`);
* the two deployed shapes (`shape_cases`, `heights_length`);
* a list over `E` read with `[i]!` (`list_getElem!_eq_getD`);
* a column's blocks in a stack (`mem_limbs_iff`);
* the channel's next `n` bytes when there are `n` (`channel_take_of_le`).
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

/-- **A table's height**: `⌈log₂⌉` of its rows (`0` past the tables). -/
theorem heights_getD (s : Shape) (t : ℕ) : s.heights.getD t 0 = log2Ceil (s.tableRows.getD t 0) := by
  rw [Shape.heights, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases s.tableRows[t]? <;> rfl

/-- A shape's heap depends only on its memory and bytecode sizes and its heights. -/
theorem heap_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : s.heap = s'.heap := by
  unfold Shape.heap
  rw [h1, h2, h3]

/-- `constraintVars` depends only on the memory size and the heights. -/
theorem constraintVars_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h3 : s.heights = s'.heights) :
    s.constraintVars = s'.constraintVars := by
  unfold Shape.constraintVars
  rw [h1, h3]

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

/-- The memory's variables are at most the shape's constraint variables `r_W`. -/
theorem logMemory_le_constraintVars (shape : Shape) : shape.logMemory ≤ shape.constraintVars :=
  (List.foldl_max_ge _ _).1

/-- **A valid shape** (`Shape::validate`): six tables, a memory of at least two cells, every height at most `31`,
`SHA3`'s at least `7`. -/
theorem validate_iff {s : Shape} :
    s.validate = true ↔ s.tableRows.length = Spec.KeccakVm.nTables ∧ 1 ≤ s.logMemory ∧ (∀ h ∈ s.heights, h ≤ 31) ∧
      7 ≤ s.heights.getD Spec.KeccakVm.opSha3 0 := by
  simp only [Shape.validate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- A valid shape has one height a table. -/
theorem length_heights_of_validate {s : Shape} (hv : s.validate = true) : s.heights.length = Spec.KeccakVm.nTables :=
  by rw [Shape.heights, List.length_map, (validate_iff.mp hv).1]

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

/-! ## Stack layouts -/

/-- `StackLayout.new`'s step: a block at the offset, the offset past it. -/
def layoutStep (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ) : List (Column × ℕ × ℕ × ℕ) × ℕ :=
  (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)

/-! ## Lists -/

/-- `l[i]!` is `l.getD i 0`, for a list over `E`. -/
theorem list_getElem!_eq_getD (l : List E) (i : ℕ) : l[i]! = l.getD i 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

/-- **A column's block in a stack**: `(limb, variables, offset)` is one of `limbs column` iff the stack has the
block `(column, limb, variables, offset)`. -/
theorem mem_limbs_iff {L : StackLayout} {col : Column} {x : ℕ × ℕ × ℕ} :
    x ∈ L.limbs col ↔ (col, x.1, x.2.1, x.2.2) ∈ L.blocks := by
  simp only [StackLayout.limbs, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨c, l, v, o⟩, ⟨hb, rfl⟩, rfl⟩
    exact hb
  · exact fun h ↦ ⟨(col, x.1, x.2.1, x.2.2), ⟨h, rfl⟩, rfl⟩

/-! ## The channel -/

/-- The channel's next `n` bytes, when there are `n`: the stream's from the cursor on, the cursor moved by `n`. -/
theorem channel_take_of_le {c : KeccakChannel} {n : ℕ} (h : c.cursor + n ≤ c.stream.size) :
    c.take n = some ((c.stream.extract c.cursor (c.cursor + n)).toList, { c with cursor := c.cursor + n }) :=
  ite_eq_left h

end Pi1

end
