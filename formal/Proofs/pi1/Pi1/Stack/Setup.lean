-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The setup stack is legacy
-- `UniKeccak/Mapping.lean`'s `setupStackK` (with `tupleSlotK`), as `Spec.Pi1.setupWords` transcribes `f_stack`.
module

public import Pi1.Stack.Mapping
public import Spec.Pi1.Prover
public import Security.Pi1

/-!
# The setup's words, read back

`Spec.Pi1.setupWords program shape` (`f_stack` of `setup_polys`) at the reference shapes: its layout puts the
bytecode's interleaved tuple slots first (`2^(logBytecode + 4)` words from `0`), the memory's addresses after
(`2^logMemory` words from `2^(logBytecode + 4)`). Read as blocks (`Pi1.Stack.c1Block` on the setup layout):

* **`setupBlock_tuple`**: the `bytecodeTuple` block's word `j` is coefficient `j / 16` of slot `j % 16`'s basis-`B`
  coefficients (`bCoefficients` of the slot's `2^logBytecode` values, `tupleSlot`);
* **`setupBlock_address`**: the `address` block is the basis-`B` coefficients of `g^0, …, g^(2^logMemory − 1)`.

With the interpolation `basisValue (bCoefficients r v) r x = v_x` (`x < 2^r`), the setup's blocks evaluate to the
bytecode's tuples and the addresses on `V_r`.
-/

@[expose] public section

namespace Pi1.Stack

open LeanVM.Parameters Spec.Pi1

/-- The setup's layout at a shape (`stack_layouts`' setup). -/
def setupLayout (shape : Shape) : StackLayout := StackLayout.new (setupColumns shape)

/-- **A layout of two single-limb columns**, the first at least as large: the first at `0`, the second after it. -/
theorem stackLayout_two (c₁ c₂ : Column) {v₁ v₂ : ℕ} (h : v₂ ≤ v₁) :
    StackLayout.new [(c₁, v₁, false), (c₂, v₂, false)] =
      ⟨max (log2Ceil (max (0 + 2 ^ v₁ + 2 ^ v₂) 2)) minVariables, [(c₁, 0, v₁, 0), (c₂, 0, v₂, 0 + 2 ^ v₁)]⟩ := by
  have hp : List.Pairwise (fun a b : Column × ℕ × ℕ ↦ decide (a.2.2 ≥ b.2.2) = true) [(c₁, 0, v₁), (c₂, 0, v₂)] := by
    simp [h]
  have hf : ([(c₁, v₁, false), (c₂, v₂, false)] : List (Column × ℕ × Bool)).flatMap
      (fun (x : Column × ℕ × Bool) ↦ (List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1)) =
        [(c₁, 0, v₁), (c₂, 0, v₂)] := rfl
  unfold StackLayout.new
  simp only [hf, List.mergeSort_of_pairwise hp]
  rfl

/-- The setup's layout at the reference shapes: the tuple block first, the address block after. -/
theorem setupLayout_limbs : ∀ shape ∈ Security.Pi1.shapes,
    (setupLayout shape).limbs .bytecodeTuple = [(0, shape.logBytecode + 4, 0)] ∧
      (setupLayout shape).limbs .address = [(0, shape.logMemory, 2 ^ (shape.logBytecode + 4))] ∧
      shape.logMemory ≤ shape.logBytecode + 4 ∧ 2 ^ (shape.logBytecode + 4) + 2 ^ shape.logMemory ≤
        2 ^ (setupShape shape).n := by
  intro shape hs
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;>
  · unfold setupLayout setupShape setupColumns
    rw [stackLayout_two _ _ (by decide)]
    decide

/-- **The setup's tuple block**: word `j` is coefficient `j / 16` of slot `j % 16`'s basis-`B` coefficients. -/
theorem setupBlock_tuple (program : Spec.KeccakVm.Program) {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    c1Block (setupLayout shape) (stackOf (setupWords program shape)) .bytecodeTuple =
      Array.ofFn (n := 2 ^ (shape.logBytecode + 4)) fun j ↦
        (bCoefficients shape.logBytecode (Array.ofFn (n := 2 ^ shape.logBytecode) fun i ↦
          tupleSlot program (j.val % 16) i.val)).getD (j.val / 16) 0 := by
  obtain ⟨ht, ha, -, hfit⟩ := setupLayout_limbs shape hs
  unfold c1Block
  rw [ht]
  refine Array.ext (by simp) fun j h1 h2 ↦ ?_
  simp only [Array.getElem_ofFn, Nat.zero_add]
  have hj : j < 2 ^ (shape.logBytecode + 4) := by simpa using h1
  have hj' : j < 2 ^ (setupShape shape).n := lt_of_lt_of_le hj (le_trans (Nat.le_add_right _ _) hfit)
  simp only [stackOf, hj', ↓reduceDIte, setupWords, Vector.getElem_ofFn]
  rw [← setupLayout, ht, ha]
  simp only [List.headD_cons, Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte, Nat.sub_zero]
  have h16 : j % 16 < 16 := Nat.mod_lt _ (by norm_num)
  simp [Array.getD_eq_getD_getElem?, h16]

/-- **The setup's address block**: the basis-`B` coefficients of the addresses `g^i`. -/
theorem setupBlock_address (program : Spec.KeccakVm.Program) {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    c1Block (setupLayout shape) (stackOf (setupWords program shape)) .address =
      Array.ofFn (n := 2 ^ shape.logMemory) fun i ↦
        (bCoefficients shape.logMemory (Array.ofFn (n := 2 ^ shape.logMemory) fun i ↦
          Spec.KeccakVm.gk i.val)).getD i.val 0 := by
  obtain ⟨ht, ha, hle, hfit⟩ := setupLayout_limbs shape hs
  unfold c1Block
  rw [ha]
  refine Array.ext (by simp) fun i h1 h2 ↦ ?_
  simp only [Array.getElem_ofFn]
  have hi : i < 2 ^ shape.logMemory := by simpa using h1
  have hi' : 2 ^ (shape.logBytecode + 4) + i < 2 ^ (setupShape shape).n := by omega
  simp only [stackOf, hi', ↓reduceDIte, setupWords, Vector.getElem_ofFn]
  rw [← setupLayout, ht, ha]
  have hn : ¬ (0 ≤ 2 ^ (shape.logBytecode + 4) + i ∧
      2 ^ (shape.logBytecode + 4) + i < 0 + 2 ^ (shape.logBytecode + 4)) :=
    fun h ↦ by omega
  simp only [List.headD_cons, hn, ↓reduceIte, Nat.le_add_right, Nat.add_lt_add_iff_left, hi, and_self,
    Nat.add_sub_cancel_left]

end Pi1.Stack

end

/-- info: 'Pi1.Stack.setupBlock_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Stack.setupBlock_tuple

/-- info: 'Pi1.Stack.setupBlock_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Stack.setupBlock_address
