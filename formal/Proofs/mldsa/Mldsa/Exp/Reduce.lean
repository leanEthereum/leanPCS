-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Exp.ExpInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary integers, `reduce` and `assert_congruent`, over the integers

- `binary s bits`: bits of weights `s·2^i` (the Rust's `q << i`; `int_bits` is `s = 1`), `binVal` the integer they
  spell: `holds_binary` (`fromBits 0 (binary s bits)` holds `s · binVal bits`), `binVal_bounds`
  (`0 ≤ binVal bits < 2^len`), `fromBits_binary_bounds` (the Rust's bounds: `[0, s(2^len − 1)]`).
- `reduce(p, q, tbits)` (`gadgets.rs`): `t` from `tbits` free bits (`reduceT`), `q·k` from `k`'s free bits
  (`reduceQK`), their sum (`reduceSum`) asserted equal to `p` as exponent integers. `reduce_sound`: every assignment
  satisfying these rows has `p = t + q·k` over `ℤ`, `0 ≤ t < 2^tbits`, `0 ≤ k < 2^kbits`. Soundness needs neither
  `p.lo ≥ 0` nor `kbits = size(p.hi / q)` (those are the Rust's completeness); it needs `p` and the sum checked.
  `t` is not canonical: at `tbits = 23 > log₂ q` both `ζ·b mod q` and `ζ·b mod q + q` may satisfy the rows, so the
  NTT is reasoned about modulo `q` (`Mldsa.Ntt.Lazy`).
- `congruent_sound`: `assert_congruent(lhs, x)` (`circuit.rs`) gives `lhs + q·M = x + q·k`, `0 ≤ k < 2^kbits`.
-/

@[expose] public section

namespace Mldsa.Exp

open Spec.Field

namespace ExpInt

/-- The weights `s·2^i`, `i < n` (the Rust's `(0..n).map(|i| s << i)`). -/
def binWeights (s : ℤ) (n : ℕ) : List ℤ := ((List.range n).map fun i ↦ (2 : ℤ) ^ i).map (s * ·)

/-- Bits with the weights `s·2^i`, low bit first. -/
def binary (s : ℤ) (bits : List K) : List (K × ℤ) := bits.zip (binWeights s bits.length)

/-- The integer bits spell in binary, low bit first: `Σ_{b_i = 1} 2^i`. -/
def binVal (bits : List K) : ℤ := bitsValue (bits.zip ((List.range bits.length).map fun i ↦ (2 : ℤ) ^ i))

/-- Scaling every weight by `s` scales the bits' value by `s`. -/
theorem bitsValue_zip_mul (s : ℤ) : ∀ (bits : List K) (ws : List ℤ),
    bitsValue (bits.zip (ws.map (s * ·))) = s * bitsValue (bits.zip ws)
  | [], _ => by simp [bitsValue]
  | _ :: _, [] => by simp [bitsValue]
  | b :: bits, w :: ws => by
    have ih := bitsValue_zip_mul s bits ws
    unfold bitsValue at ih ⊢
    rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, ih, mul_add]
    congr 1
    unfold bitVal
    by_cases h : b = 1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The value of `binary s bits` is `s · binVal bits`. -/
theorem bitsValue_binary (s : ℤ) (bits : List K) : bitsValue (binary s bits) = s * binVal bits :=
  bitsValue_zip_mul s _ _

/-- `Σ_{i<n} 2^i = 2^n − 1`. -/
theorem sum_pow_two (n : ℕ) : ((List.range n).map fun i ↦ (2 : ℤ) ^ i).sum = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, pow_succ]
    ring

/-- `Σ s·x = s · Σ x`. -/
theorem sum_map_mul (s : ℤ) : ∀ l : List ℤ, (l.map (s * ·)).sum = s * l.sum
  | [] => by simp
  | x :: l => by rw [List.map_cons, List.sum_cons, List.sum_cons, sum_map_mul s l, mul_add]

/-- The weights `s·2^i` sum to `s(2^n − 1)`. -/
theorem binWeights_sum (s : ℤ) (n : ℕ) : (binWeights s n).sum = s * (2 ^ n - 1) := by
  rw [binWeights, sum_map_mul, sum_pow_two]

/-- The weights of `binary s bits` are `binWeights s (length bits)`. -/
theorem map_snd_binary (s : ℤ) (bits : List K) : (binary s bits).map Prod.snd = binWeights s bits.length :=
  List.map_snd_zip (by simp [binWeights])

/-- For `s > 0` every weight is positive. -/
theorem binary_pos {s : ℤ} (hs : 0 < s) (bits : List K) : ∀ p ∈ binary s bits, 0 < p.2 := by
  intro p hp
  obtain ⟨y, hy, hpy⟩ := List.mem_map.1 (List.of_mem_zip hp).2
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
  rw [← hpy]
  positivity

/-- The Rust's bounds of `int_from_bits(bits, s·2^i, 0)`: `[0, s(2^len − 1)]`. -/
theorem fromBits_binary_bounds {s : ℤ} (hs : 0 < s) (bits : List K) :
    (fromBits 0 (binary s bits)).lo = 0 ∧ (fromBits 0 (binary s bits)).hi = s * (2 ^ bits.length - 1) := by
  obtain ⟨h1, h2⟩ := foldl_bounds_pos (binary s bits) (const 0) (binary_pos hs bits)
  rw [fromBits, h1, h2, map_snd_binary, binWeights_sum]
  exact ⟨rfl, zero_add _⟩

/-- Bits of weights `s·2^i` hold `s · binVal bits`. -/
theorem holds_binary (s : ℤ) {bits : List K} (hb : ∀ b ∈ bits, b * b = b) :
    (fromBits 0 (binary s bits)).Holds (s * binVal bits) := by
  have h := holds_fromBits 0 (bs := binary s bits) (fun p hp ↦ hb p.1 (List.of_mem_zip hp).1)
  rwa [zero_add, bitsValue_binary] at h

/-- Bits spell an integer in `[0, 2^len)`. -/
theorem binVal_bounds {bits : List K} (hb : ∀ b ∈ bits, b * b = b) :
    0 ≤ binVal bits ∧ binVal bits < 2 ^ bits.length := by
  obtain ⟨_, hl, hh⟩ := holds_binary 1 hb
  obtain ⟨h1, h2⟩ := fromBits_binary_bounds one_pos bits
  rw [h1] at hl
  rw [h2] at hh
  constructor <;> linarith

/-! ## `reduce` -/

/-- `reduce`'s remainder `t`: `int_bits` of `tbits` free bits. -/
def reduceT (tb : List K) : ExpInt := fromBits 0 (binary 1 tb)

/-- `reduce`'s `q·k`: `int_from_bits` of `k`'s free bits, weights `q·2^i`. -/
def reduceQK (q : ℤ) (kb : List K) : ExpInt := fromBits 0 (binary q kb)

/-- `reduce`'s sum `t + q·k`, asserted equal to `p`. -/
def reduceSum (q : ℤ) (tb kb : List K) : ExpInt := (reduceT tb).add (reduceQK q kb)

/-- `t`'s bounds are `[0, 2^tbits − 1]`. -/
theorem reduceT_bounds (tb : List K) : (reduceT tb).lo = 0 ∧ (reduceT tb).hi = 2 ^ tb.length - 1 := by
  obtain ⟨h1, h2⟩ := fromBits_binary_bounds one_pos tb
  exact ⟨h1, h2.trans (one_mul _)⟩

/-- **`reduce` is sound**: if `p` holds `pv`, the bits are bits, `p` and the sum are checked, and the cells of `p` and
`t + q·k` are equal (the assertion), then `pv = t + q·k` over `ℤ` with `0 ≤ t < 2^tbits` and `0 ≤ k < 2^kbits`;
the returned `t` holds `t`. -/
theorem reduce_sound {p : ExpInt} {pv q : ℤ} {tb kb : List K} (hp : p.Holds pv)
    (htb : ∀ b ∈ tb, b * b = b) (hkb : ∀ b ∈ kb, b * b = b) (hpc : p.Checked) (hsc : (reduceSum q tb kb).Checked)
    (hassert : p.cell = (reduceSum q tb kb).cell) :
    (reduceT tb).Holds (binVal tb) ∧ pv = binVal tb + q * binVal kb ∧
      0 ≤ binVal tb ∧ binVal tb < 2 ^ tb.length ∧ 0 ≤ binVal kb ∧ binVal kb < 2 ^ kb.length := by
  have hT : (reduceT tb).Holds (binVal tb) := by
    have h := holds_binary 1 htb
    rwa [one_mul] at h
  have hS : (reduceSum q tb kb).Holds (binVal tb + q * binVal kb) := hT.add (holds_binary q hkb)
  obtain ⟨t0, t1⟩ := binVal_bounds htb
  obtain ⟨k0, k1⟩ := binVal_bounds hkb
  exact ⟨hT, eq_of_cell_eq hp hS hpc hsc hassert, t0, t1, k0, k1⟩

/-- **`assert_congruent(lhs, x)` is sound** (`circuit.rs`): `add_const(lhs, q·M)` asserted equal to `add(x, q·k)`
(`k`'s bits `kb`), both checked, gives `lhs + q·M = x + q·k` with `0 ≤ k < 2^kbits`, for any `M` and `kbits`. -/
theorem congruent_sound {l x : ExpInt} {lv xv q M : ℤ} {kb : List K} (hl : l.Holds lv) (hx : x.Holds xv)
    (hkb : ∀ b ∈ kb, b * b = b) (hlc : (l.addConst (q * M)).Checked) (hrc : (x.add (reduceQK q kb)).Checked)
    (hassert : (l.addConst (q * M)).cell = (x.add (reduceQK q kb)).cell) :
    ∃ k : ℤ, 0 ≤ k ∧ k < 2 ^ kb.length ∧ lv + q * M = xv + q * k := by
  obtain ⟨k0, k1⟩ := binVal_bounds hkb
  exact ⟨binVal kb, k0, k1,
    eq_of_cell_eq (hl.addConst (q * M)) (hx.add (holds_binary q hkb)) hlc hrc hassert⟩

end ExpInt

end Mldsa.Exp

end
