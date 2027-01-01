-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Exp.Rows
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponent integers with bounds, and the soundness of their bookkeeping

The Rust `Int` (`gadgets.rs`) is a cell with bounds `[lo, hi]`; `ExpInt` is the same without its honest value: a
cell value and the static bounds. `x.Holds v` says the cell is `g^v` with `lo ≤ v ≤ hi`; `x.Checked` is the Rust's
`check`, `−2^62 < lo`, `hi < 2^62`. Each operation below computes the bounds exactly as the Rust does, and its
`Holds.*` lemma says that **every** cell assignment satisfying the operation's rows keeps the value in the bounds:

- `eq_of_cell_eq`: two checked exponent integers with equal cells are equal integers (`assert_int_eq`);
- `add`, `addConst`, `const` (`add`, `add_const`, `konst(gexp c)`): `Holds.add`, `Holds.addConst`, `holds_const`;
- `scale` (`ζ · a` by the squares `σ_i` of `a`'s cell, `Squares`): `Holds.scale`, any sign of `a.lo` (the Rust's
  `a.lo ≥ 0` is not needed for soundness);
- `fromBits` (`int_from_bits`: factor rows of bits of weights of either sign, from the constant `g^offset`):
  `holds_fromBits`, the value `offset + Σ_{b_i = 1} w_i` (`bitsValue`);
- `subLazy` (`sub_lazy`: a free cell `f` with `f · g^t = g^a · g^c`): `Holds.subLazy`, the value `a + c − t`, for any
  `c` (the Rust's `c ≥ t.hi` only keeps the bounds nonnegative).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Exp

open Spec.Field LeanPcs.Common
open Mldsa.Bits (gate)

/-- `INT_BOUND = 2^62` (`gadgets.rs`): every checked exponent integer lies in `(−2^62, 2^62)`. -/
def intBound : ℤ := 4611686018427387904

/-- `intBound` is `2^62`. -/
theorem intBound_eq : intBound = 2 ^ 62 := by norm_num [intBound]

/-- An exponent integer (the Rust `Int` without its honest value): a cell value and its static bounds. -/
structure ExpInt where
  /-- The cell's value, `g^v` for the integer `v` it holds. -/
  cell : K
  /-- The lower bound. -/
  lo : ℤ
  /-- The upper bound. -/
  hi : ℤ

namespace ExpInt

/-- `x` holds the integer `v`: its cell is `g^v` and `lo ≤ v ≤ hi`. -/
def Holds (x : ExpInt) (v : ℤ) : Prop := x.cell = gz v ∧ x.lo ≤ v ∧ v ≤ x.hi

/-- The Rust's `check`: `−2^62 < lo` and `hi < 2^62`. -/
def Checked (x : ExpInt) : Prop := -intBound < x.lo ∧ x.hi < intBound

/-- `assert_int_eq`: two checked exponent integers with equal cells hold equal integers (`|u − v| < 2^63 < N`). -/
theorem eq_of_cell_eq {x y : ExpInt} {u v : ℤ} (hx : x.Holds u) (hy : y.Holds v) (cx : x.Checked)
    (cy : y.Checked) (h : x.cell = y.cell) : u = v := by
  obtain ⟨hxc, hxl, hxh⟩ := hx
  obtain ⟨hyc, hyl, hyh⟩ := hy
  obtain ⟨cxl, cxh⟩ := cx
  obtain ⟨cyl, cyh⟩ := cy
  refine eq_of_gz_eq (by rw [← hxc, ← hyc, h]) ?_
  have hN : ((N : ℕ) : ℤ) = 18446744073709551615 := by norm_num [N]
  rw [hN, abs_lt]
  unfold intBound at cxl cxh cyl cyh
  constructor <;> omega

/-- A checked exponent integer holds one integer. -/
theorem Holds.unique {x : ExpInt} {u v : ℤ} (hu : x.Holds u) (hv : x.Holds v) (cx : x.Checked) : u = v :=
  eq_of_cell_eq hu hv cx cx rfl

/-! ## Constants, sums -/

/-- The constant `c`: the cell `g^c` (`konst(gexp(c))`), bounds `[c, c]`. -/
def const (c : ℤ) : ExpInt := ⟨gz c, c, c⟩

/-- The constant `c` holds `c`. -/
theorem holds_const (c : ℤ) : (const c).Holds c := ⟨rfl, le_rfl, le_rfl⟩

/-- `add(a, b)`: the product `mul(a, b)` of the cells, the bounds added. -/
def add (a b : ExpInt) : ExpInt := ⟨a.cell * b.cell, a.lo + b.lo, a.hi + b.hi⟩

/-- `add` holds the sum. -/
theorem Holds.add {a b : ExpInt} {u v : ℤ} (ha : a.Holds u) (hb : b.Holds v) : (a.add b).Holds (u + v) := by
  obtain ⟨hac, hal, hah⟩ := ha
  obtain ⟨hbc, hbl, hbh⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · show a.cell * b.cell = gz (u + v)
    rw [hac, hbc, gz_add]
  · show a.lo + b.lo ≤ u + v
    omega
  · show u + v ≤ a.hi + b.hi
    omega

/-- `add_const(a, c)`: the product of `a`'s cell and the constant `g^c`, the bounds shifted by `c`. -/
def addConst (a : ExpInt) (c : ℤ) : ExpInt := ⟨a.cell * gz c, a.lo + c, a.hi + c⟩

/-- `add_const` holds the sum. -/
theorem Holds.addConst {a : ExpInt} {u : ℤ} (ha : a.Holds u) (c : ℤ) : (a.addConst c).Holds (u + c) := by
  obtain ⟨hac, hal, hah⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · show a.cell * gz c = gz (u + c)
    rw [hac, gz_add]
  · show a.lo + c ≤ u + c
    omega
  · show u + c ≤ a.hi + c
    omega

/-! ## Scaling by a constant, by squares -/

/-- `σ` are the squares of `c` up to `n`: `σ 0 = c` and each next one the row `sqr(σ i) = (σ i, σ i, σ i)`. -/
def Squares (c : K) (σ : ℕ → K) (n : ℕ) : Prop :=
  σ 0 = c ∧ ∀ i, i + 1 < n → σ (i + 1) = gate (σ i) (σ i) (σ i)

/-- The `i`-th square is `c^(2^i)`. -/
theorem Squares.eq_pow {c : K} {σ : ℕ → K} {n : ℕ} (h : Squares c σ n) (i : ℕ) (hi : i < n) :
    σ i = c ^ 2 ^ i := by
  induction i with
  | zero => rw [h.1, pow_zero, pow_one]
  | succ i ih => rw [h.2 i hi, gate_sqr, ih (by omega), ← pow_add, ← two_mul, ← pow_succ']

/-- The product of `c^(2^i)` over the set bits `i < n` of `ζ` is `c^(ζ mod 2^n)`. -/
theorem prod_testBit_pow (n : ℕ) : ∀ (c : K) (ζ : ℕ),
    ∏ i ∈ Finset.range n, (if ζ.testBit i then c ^ 2 ^ i else 1) = c ^ (ζ % 2 ^ n) := by
  induction n with
  | zero => intro c ζ; rw [Finset.prod_range_zero, pow_zero, Nat.mod_one, pow_zero]
  | succ n ih =>
    intro c ζ
    have hs : ∀ i ∈ Finset.range n, (if ζ.testBit (i + 1) then c ^ 2 ^ (i + 1) else 1) =
        (if (ζ / 2).testBit i then (c ^ 2) ^ 2 ^ i else 1) := by
      intro i _
      rw [Nat.testBit_succ, pow_succ', pow_mul]
    rw [Finset.prod_range_succ', Finset.prod_congr rfl hs, ih, show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n from
      Nat.pow_succ', Nat.mod_mul, pow_add, pow_mul, mul_comm]
    rcases Nat.mod_two_eq_zero_or_one ζ with h | h <;> simp [h, Nat.testBit_zero]

/-- The cell of `scale(a, ζ)`: the product of the squares `σ i` at the set bits `i` of `ζ`, `i < size ζ` (the
Rust's `63 − leading_zeros(ζ)` is `size ζ − 1`); `1` for `ζ = 0`. -/
def scaleCell (σ : ℕ → K) (ζ : ℕ) : K :=
  ∏ i ∈ Finset.range (Nat.size ζ), if ζ.testBit i then σ i else 1

/-- The squares' product at the bits of `ζ` is `c^ζ`. -/
theorem scaleCell_eq {c : K} {σ : ℕ → K} {ζ : ℕ} (h : Squares c σ (Nat.size ζ)) : scaleCell σ ζ = c ^ ζ := by
  rw [scaleCell, Finset.prod_congr rfl (fun i hi ↦ by rw [h.eq_pow i (Finset.mem_range.1 hi)]),
    prod_testBit_pow, Nat.mod_eq_of_lt (Nat.lt_size_self ζ)]

/-- `scale(a, ζ)`: the cell `scaleCell σ ζ` of `a`'s squares `σ`, the bounds times `ζ`. -/
def scale (a : ExpInt) (σ : ℕ → K) (ζ : ℕ) : ExpInt := ⟨scaleCell σ ζ, a.lo * ζ, a.hi * ζ⟩

/-- `scale` holds `ζ` times the integer, whatever the sign of `a.lo`. -/
theorem Holds.scale {a : ExpInt} {u : ℤ} (ha : a.Holds u) {σ : ℕ → K} {ζ : ℕ}
    (hσ : Squares a.cell σ (Nat.size ζ)) : (a.scale σ ζ).Holds (u * ζ) := by
  obtain ⟨hac, hal, hah⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · show scaleCell σ ζ = gz (u * ζ)
    rw [scaleCell_eq hσ, hac, gz_mul_nat]
  · exact mul_le_mul_of_nonneg_right hal (Int.natCast_nonneg ζ)
  · exact mul_le_mul_of_nonneg_right hah (Int.natCast_nonneg ζ)

/-! ## Integers from bits -/

/-- A bit's contribution: `w` if the bit is `1`, `0` otherwise. -/
def bitVal (b : K) (w : ℤ) : ℤ := if b = 1 then w else 0

/-- One bit of `int_from_bits`: the product with the factor row, and the Rust's bounds (`hi += w` for `w > 0`,
`lo += w` otherwise). -/
def step (x : ExpInt) (bw : K × ℤ) : ExpInt :=
  if 0 < bw.2 then ⟨x.cell * factor bw.1 bw.2, x.lo, x.hi + bw.2⟩
  else ⟨x.cell * factor bw.1 bw.2, x.lo + bw.2, x.hi⟩

/-- `int_from_bits(bits, weights, offset)`: from the constant `g^offset`, a step a pair (bit, weight). -/
def fromBits (offset : ℤ) (bs : List (K × ℤ)) : ExpInt := bs.foldl step (const offset)

/-- The integer the bits spell: `Σ_{b_i = 1} w_i`. -/
def bitsValue (bs : List (K × ℤ)) : ℤ := (bs.map fun bw ↦ bitVal bw.1 bw.2).sum

/-- One step holds the integer plus the bit's contribution. -/
theorem Holds.step {x : ExpInt} {v : ℤ} (hx : x.Holds v) {b : K} (hb : b * b = b) (w : ℤ) :
    (x.step (b, w)).Holds (v + bitVal b w) := by
  obtain ⟨hc, hl, hh⟩ := hx
  have hcell : x.cell * factor b w = gz (v + bitVal b w) := by rw [hc, factor_eq hb, gz_add, bitVal]
  have hv : bitVal b w = w ∨ bitVal b w = 0 := by
    unfold bitVal
    by_cases h1 : b = 1
    · exact Or.inl (ite_eq_left h1)
    · exact Or.inr (ite_eq_right h1)
  by_cases hw : 0 < w
  · have hs : x.step (b, w) = ⟨x.cell * factor b w, x.lo, x.hi + w⟩ := ite_eq_left hw
    rw [hs]
    refine ⟨hcell, ?_, ?_⟩ <;> dsimp only <;> omega
  · have hs : x.step (b, w) = ⟨x.cell * factor b w, x.lo + w, x.hi⟩ := ite_eq_right hw
    rw [hs]
    refine ⟨hcell, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The steps over bits hold the integer plus the bits' value. -/
theorem Holds.foldl : ∀ (bs : List (K × ℤ)) {x : ExpInt} {v : ℤ}, x.Holds v →
    (∀ p ∈ bs, p.1 * p.1 = p.1) → (bs.foldl ExpInt.step x).Holds (v + bitsValue bs)
  | [], x, v, hx, _ => by
    simp only [List.foldl_nil, bitsValue, List.map_nil, List.sum_nil, add_zero]
    exact hx
  | (b, w) :: bs, x, v, hx, hb => by
    have h := Holds.foldl bs (hx.step (hb (b, w) (List.mem_cons.2 (Or.inl rfl))) w)
      (fun p hp ↦ hb p (List.mem_cons.2 (Or.inr hp)))
    rw [List.foldl_cons, bitsValue, List.map_cons, List.sum_cons, ← add_assoc]
    exact h

/-- `int_from_bits` holds `offset + Σ_{b_i = 1} w_i`, for weights of either sign, when every bit is a bit. -/
theorem holds_fromBits (offset : ℤ) {bs : List (K × ℤ)} (hb : ∀ p ∈ bs, p.1 * p.1 = p.1) :
    (fromBits offset bs).Holds (offset + bitsValue bs) :=
  Holds.foldl bs (holds_const offset) hb

/-- With positive weights the steps keep `lo` and add the weights to `hi`. -/
theorem foldl_bounds_pos : ∀ (bs : List (K × ℤ)) (x : ExpInt), (∀ p ∈ bs, 0 < p.2) →
    (bs.foldl step x).lo = x.lo ∧ (bs.foldl step x).hi = x.hi + (bs.map Prod.snd).sum
  | [], x, _ => by simp
  | (b, w) :: bs, x, hw => by
    have h0 : 0 < w := hw (b, w) (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨h1, h2⟩ := foldl_bounds_pos bs (x.step (b, w)) (fun p hp ↦ hw p (List.mem_cons.2 (Or.inr hp)))
    have hs : x.step (b, w) = ⟨x.cell * factor b w, x.lo, x.hi + w⟩ := ite_eq_left h0
    rw [List.foldl_cons, h1, h2, hs, List.map_cons, List.sum_cons]
    exact ⟨rfl, add_assoc _ _ _⟩

/-! ## The lazy subtraction -/

/-- `sub_lazy(a, t, c)`: the free cell `f`, bounds `[a.lo + c − t.hi, a.hi + c − t.lo]`. -/
def subLazy (a t : ExpInt) (c : ℤ) (f : K) : ExpInt := ⟨f, a.lo + c - t.hi, a.hi + c - t.lo⟩

/-- `sub_lazy`'s assertion `f · g^t = g^a · g^c` (the product `mul(f, t)` asserted equal to `add_const(a, c)`) makes
`f` hold `a + c − t`, for any constant `c`. -/
theorem Holds.subLazy {a t : ExpInt} {u v : ℤ} (ha : a.Holds u) (ht : t.Holds v) (c : ℤ) {f : K}
    (hf : f * t.cell = (a.addConst c).cell) : (a.subLazy t c f).Holds (u + c - v) := by
  obtain ⟨hac, hal, hah⟩ := ha
  obtain ⟨htc, htl, hth⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · show f = gz (u + c - v)
    have h2 : f * gz v = gz (u + c - v) * gz v := by
      rw [gz_sub_mul, ← htc, hf]
      show a.cell * gz c = gz (u + c)
      rw [hac, gz_add]
    exact mul_right_cancel₀ (gz_ne_zero v) h2
  · show a.lo + c - t.hi ≤ u + c - v
    omega
  · show u + c - v ≤ a.hi + c - t.lo
    omega

end ExpInt

end Mldsa.Exp

end
