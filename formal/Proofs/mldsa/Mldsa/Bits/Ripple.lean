-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Compare

/-!
# Increment and decrement by ripple

UseHint's `r1 ± 1 mod 16` (`crates/mldsa/circuit/src/circuit.rs`, "w: decompose, UseHint"): from the low bit, the
increment `inc_k = r_k ⊕ carry`, `carry ← r_k ∧ carry`, and the decrement `dec_k = r_k ⊕ borrow`,
`borrow ← andn(r_k, borrow) = borrow ∧ ¬r_k`, both from `1`. On bits (`incFrom_map`, `decFrom_map`) the increment
spells `val r + c` less its carry out (`incFromB_val`) and the decrement `val r − b` plus its borrow out
(`decFromB_val`): on four bits, `(r + 1) mod 16` and `(r − 1) mod 16` (`incB_val4`, `decB_val4`).
-/

@[expose] public section

namespace Mldsa.Bits

variable {F : Type*} [Field F] [CharP F 2]

/-- The increment's cells from the carry `c`: the output bits and the carry out. -/
def incFrom (c : F) : List F → List F × F
  | [] => ([], c)
  | r :: rs => let p := incFrom (andG r c) rs; (xorG r c :: p.1, p.2)

/-- The decrement's cells from the borrow `b`: the output bits and the borrow out. -/
def decFrom (b : F) : List F → List F × F
  | [] => ([], b)
  | r :: rs => let p := decFrom (andnG r b) rs; (xorG r b :: p.1, p.2)

/-- The circuit's `inc`: the increment from carry `1`. -/
def incG (r : List F) : List F := (incFrom 1 r).1

/-- The circuit's `dec`: the decrement from borrow `1`. -/
def decG (r : List F) : List F := (decFrom 1 r).1

/-- The increment on `Bool`s. -/
def incFromB (c : Bool) : List Bool → List Bool × Bool
  | [] => ([], c)
  | r :: rs => let p := incFromB (r && c) rs; ((r ^^ c) :: p.1, p.2)

/-- The decrement on `Bool`s. -/
def decFromB (b : Bool) : List Bool → List Bool × Bool
  | [] => ([], b)
  | r :: rs => let p := decFromB (!r && b) rs; ((r ^^ b) :: p.1, p.2)

/-- `incG` on `Bool`s. -/
def incB (r : List Bool) : List Bool := (incFromB true r).1

/-- `decG` on `Bool`s. -/
def decB (r : List Bool) : List Bool := (decFromB true r).1

/-- The increment on bit cells is the increment on `Bool`s. -/
theorem incFrom_map : ∀ (c : Bool) (r : List Bool),
    incFrom (bitF c : F) (r.map bitF) = ((incFromB c r).1.map bitF, bitF (incFromB c r).2)
  | c, [] => rfl
  | c, a :: r => by
    simp only [List.map_cons, incFrom, incFromB, andG_bit, xorG_bit, incFrom_map]

/-- The decrement on bit cells is the decrement on `Bool`s. -/
theorem decFrom_map : ∀ (b : Bool) (r : List Bool),
    decFrom (bitF b : F) (r.map bitF) = ((decFromB b r).1.map bitF, bitF (decFromB b r).2)
  | b, [] => rfl
  | b, a :: r => by
    simp only [List.map_cons, decFrom, decFromB, andnG_bit, xorG_bit, decFrom_map]

/-- `incG` on bit cells. -/
theorem incG_map (r : List Bool) : incG (r.map bitF : List F) = (incB r).map bitF := by
  rw [incG, ← bitF_true, incFrom_map, incB]

/-- `decG` on bit cells. -/
theorem decG_map (r : List Bool) : decG (r.map bitF : List F) = (decB r).map bitF := by
  rw [decG, ← bitF_true, decFrom_map, decB]

/-- The increment keeps the length. -/
@[simp] theorem length_incFromB : ∀ (c : Bool) (r : List Bool), (incFromB c r).1.length = r.length
  | _, [] => rfl
  | _, a :: r => by simp only [incFromB, List.length_cons, length_incFromB]

/-- The decrement keeps the length. -/
@[simp] theorem length_decFromB : ∀ (b : Bool) (r : List Bool), (decFromB b r).1.length = r.length
  | _, [] => rfl
  | _, a :: r => by simp only [decFromB, List.length_cons, length_decFromB]

/-- The increment adds the carry in: `val out + 2^n · carry_out = val r + c`. -/
theorem incFromB_val : ∀ (c : Bool) (r : List Bool),
    val (incFromB c r).1 + 2 ^ r.length * (incFromB c r).2.toNat = val r + c.toNat
  | c, [] => by simp [incFromB]
  | c, a :: r => by
    have ih := incFromB_val (a && c) r
    simp only [incFromB, val_cons, List.length_cons, pow_succ]
    generalize 2 ^ r.length = P at ih ⊢
    generalize incFromB (a && c) r = p at ih ⊢
    rcases p with ⟨o, k⟩
    cases a <;> cases c <;> cases k <;> simp at ih ⊢ <;> omega

/-- The decrement takes the borrow in: `val out + b = val r + 2^n · borrow_out`. -/
theorem decFromB_val : ∀ (b : Bool) (r : List Bool),
    val (decFromB b r).1 + b.toNat = val r + 2 ^ r.length * (decFromB b r).2.toNat
  | b, [] => by simp [decFromB]
  | b, a :: r => by
    have ih := decFromB_val (!a && b) r
    simp only [decFromB, val_cons, List.length_cons, pow_succ]
    generalize 2 ^ r.length = P at ih ⊢
    generalize decFromB (!a && b) r = p at ih ⊢
    rcases p with ⟨o, k⟩
    cases a <;> cases b <;> cases k <;> simp at ih ⊢ <;> omega

/-- On four bits, `inc` is `r + 1 mod 16`. -/
theorem incB_val4 (r : List Bool) (h : r.length = 4) : val (incB r) = (val r + 1) % 16 := by
  have e := incFromB_val true r
  have hv := val_lt r
  have ho := val_lt (incFromB true r).1
  have hc := Bool.toNat_le (incFromB true r).2
  rw [length_incFromB] at ho
  rw [h] at e hv ho
  rw [incB]
  simp only [Bool.toNat_true, show (2 : ℕ) ^ 4 = 16 from rfl] at e hv ho
  omega

/-- On four bits, `dec` is `r − 1 mod 16`. -/
theorem decB_val4 (r : List Bool) (h : r.length = 4) : val (decB r) = (val r + 15) % 16 := by
  have e := decFromB_val true r
  have hv := val_lt r
  have ho := val_lt (decFromB true r).1
  have hc := Bool.toNat_le (decFromB true r).2
  rw [length_decFromB] at ho
  rw [h] at e hv ho
  rw [decB]
  simp only [Bool.toNat_true, show (2 : ℕ) ^ 4 = 16 from rfl] at e hv ho
  omega

end Mldsa.Bits

end
