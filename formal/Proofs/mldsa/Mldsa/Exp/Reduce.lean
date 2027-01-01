-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Exp.ExpInt
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary integers, `scale_reduce` and `assert_congruent`, over the integers

- `binary s bits`: bits of weights `s·2^i` (the Rust's `q << i`; `int_bits` is `s = 1`), `binVal` the integer they
  spell: `holds_binary` (`fromBits 0 (binary s bits)` holds `s · binVal bits`), `binVal_bounds`
  (`0 ≤ binVal bits < 2^len`), `fromBits_binary_bounds` (the Rust's bounds: `[0, s(2^len − 1)]`).
- `wire_roots`: the two values a factor row permits, after restoring its denominator. `wire_step` extends the
  product by one binary digit, within the checked bound.
- `scaleReduce_sound`: the small fraction's integer equation gives `t ≡ ζ v` modulo prime `q`.
- `congruent_sound`: `assert_congruent(lhs, x)` (`circuit.rs`) gives `lhs + q·M = x + q·k`, `0 ≤ k < 2^kbits`.
-/

open LeanPCS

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

/-- The weights `s·2^i` sum to `s(2^n − 1)`. -/
theorem binWeights_sum (s : ℤ) (n : ℕ) : (binWeights s n).sum = s * (2 ^ n - 1) := by
  simp only [binWeights, List.map_map, Function.comp_def, List.sum_map_mul_left, sum_pow_two]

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

/-! ## Wires and the small fraction -/

/-- The row `(u, r/(r+1)², u)` outputs zero exactly at the two normalized roots. -/
theorem wire_roots {r u : K} (hr : r ≠ 1) :
    r * (r + 1)⁻¹ ^ 2 + u + u * u = 0 ↔ (r + 1) * u = 1 ∨ (r + 1) * u = r := by
  have hd : r + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp hr
  have e : (r + 1) ^ 2 * (r * (r + 1)⁻¹ ^ 2 + u + u * u) =
      ((r + 1) * u + 1) * ((r + 1) * u + r) := by
    rw [inv_pow, mul_add, mul_add, mul_left_comm _ r, mul_inv_cancel₀ (pow_ne_zero 2 hd)]
    ring
  rw [← mul_eq_zero_iff_left (pow_ne_zero 2 hd), e, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]

/-- One more wire doubles the range. The checked upper bound keeps the weight below the order of `g`. -/
theorem wire_step {unit v : ℤ} {i n : ℕ} {u : K} (hu : 0 < unit) (hi : i < n)
    (hb : unit * (2 ^ n - 1) < intBound) (hv : 0 ≤ v) (hv' : v < 2 ^ i)
    (hz : gz (unit * 2 ^ i) * (gz (unit * 2 ^ i) + 1)⁻¹ ^ 2 + u + u * u = 0) :
    ∃ x : ℤ, 0 ≤ x ∧ x < 2 ^ (i + 1) ∧
      gz (unit * v) * ((gz (unit * 2 ^ i) + 1) * u) = gz (unit * x) := by
  have hw : 0 < unit * 2 ^ i := by positivity
  have hlt : unit * 2 ^ i < intBound :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by
      have : (2 : ℤ) ^ i < 2 ^ n := pow_lt_pow_right₀ (by decide) hi
      omega) hu.le) hb
  have hr : gz (unit * 2 ^ i) ≠ 1 := by
    intro h
    rw [← gz_zero] at h
    have := eq_of_gz_eq h (by rw [sub_zero, abs_of_pos hw]; exact hlt.trans (by decide : intBound < (N : ℤ)))
    omega
  rw [pow_succ]
  rcases (wire_roots hr).mp hz with h | h
  · exact ⟨v, hv, by omega, by rw [h, mul_one]⟩
  · exact ⟨v + 2 ^ i, by omega, by omega, by rw [h, ← gz_add, mul_add]⟩

/-- The two signs give `b t ≡ a v`. Cancel the denominator using `0 < b < q` and primality. -/
theorem scaleReduce_sound {q : ℕ} {a b ζ v t k M : ℤ} (hq : q.Prime) (hb : 0 < b) (hb' : b < q)
    (hfrac : (b * ζ - a) % q = 0)
    (he : if 0 < a then a * v + q * M = b * t + q * k else -a * v + b * t = q * k) :
    t ≡ ζ * v [ZMOD (q : ℤ)] := by
  have ht : b * t ≡ a * v [ZMOD (q : ℤ)] := by
    apply Int.modEq_of_dvd
    split at he
    · exact ⟨k - M, by linarith⟩
    · exact ⟨-k, by linarith⟩
  have hf : b * ζ ≡ a [ZMOD (q : ℤ)] := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hfrac
  have h := ht.trans (hf.symm.mul_right v)
  rw [mul_assoc] at h
  have hg : (q : ℤ).gcd b = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).gcd_eq_one
  have hc := Int.ModEq.cancel_left_div_gcd (by omega) h
  rwa [hg, Nat.cast_one, Int.ediv_one] at hc

/-! ## Binary inputs and the pointwise check -/

/-- `int_bits` of free bits. -/
def reduceT (tb : List K) : ExpInt := fromBits 0 (binary 1 tb)

/-- `assert_congruent`'s `q·k`: `int_from_bits` of `k`'s free bits, weights `q·2^i`. -/
def reduceQK (q : ℤ) (kb : List K) : ExpInt := fromBits 0 (binary q kb)

/-- `t`'s bounds are `[0, 2^tbits − 1]`. -/
theorem reduceT_bounds (tb : List K) : (reduceT tb).lo = 0 ∧ (reduceT tb).hi = 2 ^ tb.length - 1 := by
  obtain ⟨h1, h2⟩ := fromBits_binary_bounds one_pos tb
  exact ⟨h1, h2.trans (one_mul _)⟩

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
