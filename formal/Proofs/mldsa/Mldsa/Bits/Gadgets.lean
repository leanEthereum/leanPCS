-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Defs

/-!
# The bit gadgets' rows

The gadgets of `crates/mldsa/circuit/src/gadgets.rs` as the values their rows force, on membership's gate
`V = Y + C + X·C` (`gate`, over any ring), over any field `F` of characteristic two: the cells' field
`K = GF(2^64)` (`LeanVM.Parameters.K`), or its extension `E` where an extracted witness lives.
A satisfied row's output is `gate` of its three sources, so a gadget's output is the expression below of its inputs:

| gadget | row `(X, Y, C)` | value |
|---|---|---|
| `not a` | `(0, 1, a)` | `1 + a` |
| `xor a b` | `(0, a, b)` | `a + b` |
| `mul a b` (AND) | `(a, b, b)` | `a · b` |
| `or a b` | `(a, a, b)` | `a + b + a · b` |
| `andn a b` (`b ∧ ¬a`) | `(a, 0, b)` | `(1 + a) · b` |
| `mux s x0 x1` | `d = xor x0 x1`, `(s, x1, d)` | `x0 + s · (x0 + x1)` |

The Rust skips a row when a source is the constant `0` or `1` and returns another source instead; the builder's
specifications (`Mldsa.Link.Spec`) cover those arms.

A **bit** is a row reading itself, `v = v + v + v·v`, that is `v² = v`: `v = 0` or `v = 1` (`isBit_of_mul_self`),
the image `bitF b` of a `Bool` (`IsBit.exists_bool`; `bitF` over any ring). On bits each gadget is its boolean
function (`notG_bit`, `xorG_bit`, `andG_bit`, `orG_bit`, `andnG_bit`; `muxG_bit` and `andG_bitF_left` on any
operands besides the bit).
-/

@[expose] public section

namespace Mldsa.Bits

/-- Membership's gate: a row `(X, Y, C)` outputs `V = Y + C + X·C`. -/
def gate {R : Type*} [Add R] [Mul R] (x y c : R) : R := y + c + x * c

/-- A `Bool` as a cell: `0` or `1`. -/
def bitF {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- `bitF false = 0`. -/
@[simp] theorem bitF_false {R : Type*} [Zero R] [One R] : (bitF false : R) = 0 := rfl
/-- `bitF true = 1`. -/
@[simp] theorem bitF_true {R : Type*} [Zero R] [One R] : (bitF true : R) = 1 := rfl

variable {F : Type*} [Field F]

/-- `not a`: the row `(0, 1, a)`. -/
def notG (a : F) : F := gate 0 1 a

/-- `xor a b`: the row `(0, a, b)`. -/
def xorG (a b : F) : F := gate 0 a b

/-- `mul a b`, AND on bits: the row `(a, b, b)`. -/
def andG (a b : F) : F := gate a b b

/-- `or a b`: the row `(a, a, b)`. -/
def orG (a b : F) : F := gate a a b

/-- `andn a b = b ∧ ¬a`: the row `(a, 0, b)`. -/
def andnG (a b : F) : F := gate a 0 b

/-- `mux s x0 x1 = s ? x1 : x0`: `d = xor x0 x1`, then the row `(s, x1, d)`. -/
def muxG (s x0 x1 : F) : F := gate s x1 (xorG x0 x1)

/-- A cell is a bit: `0` or `1`. -/
def IsBit (a : F) : Prop := a = 0 ∨ a = 1

/-- `bitF` is injective. -/
theorem bitF_inj {a b : Bool} : (bitF a : F) = bitF b ↔ a = b := by
  cases a <;> cases b <;> simp

/-- `bitF b = 0` exactly at `false`. -/
theorem bitF_eq_zero {b : Bool} : (bitF b : F) = 0 ↔ b = false := by
  cases b <;> simp

/-- A bit row, `v² = v`, holds a bit. -/
theorem isBit_of_mul_self {a : F} (h : a * a = a) : IsBit a := by
  have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- A bit is `bitF` of a `Bool`. -/
theorem IsBit.exists_bool {a : F} (h : IsBit a) : ∃ b : Bool, a = bitF b := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- Cells that are all bits are `bitF` of a list of `Bool`s. -/
theorem exists_bools_of_isBit : ∀ (xs : List F), (∀ a ∈ xs, IsBit a) → ∃ bs : List Bool, xs = bs.map bitF
  | [], _ => ⟨[], rfl⟩
  | a :: xs, h => by
    obtain ⟨b, hb⟩ := (h a List.mem_cons_self).exists_bool
    obtain ⟨bs, hbs⟩ := exists_bools_of_isBit xs fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    exact ⟨b :: bs, by rw [List.map_cons, ← hb, ← hbs]⟩

/-! ## The gadgets' values -/

/-- `not a = 1 + a`. -/
theorem notG_eq (a : F) : notG a = 1 + a := by
  simp only [notG, gate, zero_mul, add_zero]

/-- `xor a b = a + b`. -/
theorem xorG_eq (a b : F) : xorG a b = a + b := by
  simp only [xorG, gate, zero_mul, add_zero]

/-- `xor 0 y = y`. -/
theorem xorG_zero_left (y : F) : xorG 0 y = y := by rw [xorG_eq, zero_add]

/-- `xor y 0 = y`. -/
theorem xorG_zero_right (y : F) : xorG y 0 = y := by rw [xorG_eq, add_zero]

/-- `or a b = a + b + a · b`. -/
theorem orG_eq (a b : F) : orG a b = a + b + a * b := rfl

/-- `andn a b = (1 + a) · b`. -/
theorem andnG_eq (a b : F) : andnG a b = (1 + a) * b := by
  simp only [andnG, gate, zero_add, add_mul, one_mul]

variable [CharP F 2]

/-- `mul a b = a · b` (characteristic two: the row's `b + b` vanishes). -/
theorem andG_eq (a b : F) : andG a b = a * b := by
  simp only [andG, gate, CharTwo.add_self_eq_zero, zero_add]

/-- `mux s x0 x1 = x0 + s · (x0 + x1)`. -/
theorem muxG_eq (s x0 x1 : F) : muxG s x0 x1 = x0 + s * (x0 + x1) := by
  simp only [muxG, xorG_eq, gate]
  rw [add_comm x0 x1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_comm x1 x0]

/-! ## The Rust's shortcuts are the rows' values -/

/-- `mux(s, x, x) = x`, `mux(0, x0, x1) = x0`, `mux(1, x0, x1) = x1`. -/
theorem mux_folds (s x x0 x1 : F) : muxG s x x = x ∧ muxG 0 x0 x1 = x0 ∧ muxG 1 x0 x1 = x1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [muxG_eq]
  · rw [CharTwo.add_self_eq_zero, mul_zero, add_zero]
  · rw [zero_mul, add_zero]
  · rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-! ## On bits, the boolean functions -/

/-- `not` on a bit. -/
@[simp] theorem notG_bit (a : Bool) : notG (bitF a : F) = bitF (!a) := by
  cases a <;> simp [notG_eq, CharTwo.add_self_eq_zero]

/-- `xor` on bits. -/
@[simp] theorem xorG_bit (a b : Bool) : xorG (bitF a : F) (bitF b) = bitF (a ^^ b) := by
  cases a <;> cases b <;> simp [xorG_eq, CharTwo.add_self_eq_zero]

/-- `mul` on bits is AND. -/
@[simp] theorem andG_bit (a b : Bool) : andG (bitF a : F) (bitF b) = bitF (a && b) := by
  cases a <;> cases b <;> simp [andG_eq]

/-- `or` on bits. -/
@[simp] theorem orG_bit (a b : Bool) : orG (bitF a : F) (bitF b) = bitF (a || b) := by
  cases a <;> cases b <;> simp [orG_eq, CharTwo.add_self_eq_zero]

/-- `andn a b` on bits is `b ∧ ¬a`. -/
@[simp] theorem andnG_bit (a b : Bool) : andnG (bitF a : F) (bitF b) = bitF (!a && b) := by
  cases a <;> cases b <;> simp [andnG_eq, CharTwo.add_self_eq_zero]

/-- A product by a bit, on any value: keeps or clears. -/
theorem andG_bitF_left (s : Bool) (y : F) : andG (bitF s) y = if s then y else 0 := by
  cases s <;> simp [andG_eq]

/-- `mux` with a bit selector, on any values: `s ? x1 : x0`. -/
@[simp] theorem muxG_bit (s : Bool) (x0 x1 : F) : muxG (bitF s) x0 x1 = if s then x1 else x0 := by
  cases s
  · exact (mux_folds 0 0 x0 x1).2.1
  · exact (mux_folds 0 0 x0 x1).2.2

end Mldsa.Bits

end
