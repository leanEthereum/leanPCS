module

public import Fast.Field
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# `K`'s product by integer products of words with holes

`K.mul` multiplies bit by bit (`K.clmul`, 64 steps). `mulK` computes the same carry-less product with the machine's
integer product: a word below `2^32` is split into four words with holes, `a_r` keeping the bits `4t + r`; in the
integer product `a_r · b_s` the bit `4m + r + s` is the parity of the pairs of bits that meet there, at most eight of
them, so no carry reaches the next such bit; the four products whose holes meet at a bit class are summed by `xor` and
masked to it (`clmul32`). The 64-bit product is three of these by Karatsuba on halves, then reduced (`K.reduce`).

The proof reads every word as a polynomial over `ZMod 2` (`pn`): the statement's loop (through `Fast.Field`'s
`clmulWide`) multiplies them (`pn_clmulWide`), and so do `clmul32` (`pn_clmul32`) and the halves
(`mulK_wide`). A product with holes is a polynomial over `ℕ` evaluated at `16` whose coefficients stay below `16`
(`testBit_eval16`).
-/

namespace Test.Fast

open LeanVM.Parameters

@[expose] public section

/-- The carry-less product of two words below `2^32`: the four words with holes of each (bits `4t + r`), the integer
products whose holes meet at a bit class summed by `xor`, each masked to its class. -/
@[inline] def clmul32 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0x11111111
  let a1 := a &&& 0x22222222
  let a2 := a &&& 0x44444444
  let a3 := a &&& 0x88888888
  let b0 := b &&& 0x11111111
  let b1 := b &&& 0x22222222
  let b2 := b &&& 0x44444444
  let b3 := b &&& 0x88888888
  let z0 := (a0 * b0) ^^^ (a1 * b3) ^^^ (a2 * b2) ^^^ (a3 * b1)
  let z1 := (a0 * b1) ^^^ (a1 * b0) ^^^ (a2 * b3) ^^^ (a3 * b2)
  let z2 := (a0 * b2) ^^^ (a1 * b1) ^^^ (a2 * b0) ^^^ (a3 * b3)
  let z3 := (a0 * b3) ^^^ (a1 * b2) ^^^ (a2 * b1) ^^^ (a3 * b0)
  (z0 &&& 0x1111111111111111) ||| (z1 &&& 0x2222222222222222) ||| (z2 &&& 0x4444444444444444) |||
    (z3 &&& 0x8888888888888888)

/-- The carry-less product of two words, `(high, low)`: Karatsuba on their 32-bit halves, three `clmul32`. -/
@[inline] def clmul64 (x y : UInt64) : UInt64 × UInt64 :=
  let xl := x &&& 0xffffffff
  let xh := x >>> 32
  let yl := y &&& 0xffffffff
  let yh := y >>> 32
  let ll := clmul32 xl yl
  let hh := clmul32 xh yh
  let mm := clmul32 (xl ^^^ xh) (yl ^^^ yh) ^^^ ll ^^^ hh
  (hh ^^^ (mm >>> 32), ll ^^^ (mm <<< 32))

/-- `K`'s product by integer products (`clmul64`), reduced. -/
def mulK (a b : K) : K :=
  let p := clmul64 a.lane b.lane
  ⟨K.reduce p.1 p.2⟩

end

/-! ## Words as polynomials over `ZMod 2` -/

open Polynomial

/-- The low `n` bits of `v` as a polynomial over `ZMod 2`, bit `i` the coefficient of `X^i`. -/
noncomputable def pn : ℕ → ℕ → (ZMod 2)[X]
  | 0, _ => 0
  | n + 1, v => (if v.testBit 0 then 1 else 0) + X * pn n (v / 2)

theorem pn_zero (v : ℕ) : pn 0 v = 0 := rfl

theorem pn_succ (n v : ℕ) : pn (n + 1) v = (if v.testBit 0 then 1 else 0) + X * pn n (v / 2) := rfl

theorem coeff_pn (n v k : ℕ) : (pn n v).coeff k = if k < n ∧ v.testBit k = true then 1 else 0 := by
  induction n generalizing v k with
  | zero => simp [pn_zero]
  | succ n ih =>
    cases k with
    | zero => by_cases h : v.testBit 0 <;> simp [pn_succ, h]
    | succ k =>
      simp only [pn_succ, coeff_add, coeff_X_mul, ih, Nat.testBit_div_two]
      by_cases h : v.testBit 0 <;> simp [h, coeff_one]

theorem pn_ext {n v w : ℕ} (hv : v < 2 ^ n) (hw : w < 2 ^ n) (h : pn n v = pn n w) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (·.coeff i) h
    simp only [coeff_pn, hi, true_and] at this
    by_cases a : v.testBit i <;> by_cases b : w.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem pn_of_lt {m n v : ℕ} (hv : v < 2 ^ m) (hmn : m ≤ n) : pn n v = pn m v := by
  ext k
  simp only [coeff_pn]
  by_cases hk : k < m
  · simp [hk, show k < n by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem ite_xor (p q : Bool) :
    ((if (p ^^ q) = true then 1 else 0 : ZMod 2)) = (if p = true then 1 else 0) + (if q = true then 1 else 0) := by
  cases p <;> cases q <;> decide

theorem pn_xor (n v w : ℕ) : pn n (v ^^^ w) = pn n v + pn n w := by
  ext k
  simp only [coeff_add, coeff_pn, Nat.testBit_xor]
  by_cases hk : k < n
  · simpa [hk] using ite_xor (v.testBit k) (w.testBit k)
  · simp [hk]

/-! ## The statement's product -/

open LeanVM.Fast.Field

theorem pn_double (n v : ℕ) : pn (n + 1) (2 * v) = X * pn n v := by
  simp [pn_succ, Nat.testBit_zero, Nat.mul_div_cancel_left v (by omega : 0 < 2)]

/-- **The statement's loop multiplies polynomials** (`clmulWide`, on 128-bit vectors), `b` below `2^(128 - n)`. -/
theorem pn_clmulWide (n : ℕ) (a : BitVec 64) (b acc : BitVec 128) (hb : b.toNat < 2 ^ (128 - n))
    (hn : n ≤ 64) :
    pn 128 (clmulWide n a b acc).toNat = pn 128 acc.toNat + pn n a.toNat * pn 128 b.toNat := by
  induction n generalizing a b acc with
  | zero => simp [clmulWide, pn_zero]
  | succ n ih =>
    have hb2 : (b <<< 1).toNat = 2 * b.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> [ring; skip]
      have : 2 ^ (128 - (n + 1)) * 2 ≤ 2 ^ 128 := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [clmulWide, ih (a >>> 1) (b <<< 1) _ (by
        rw [hb2]
        have : 2 ^ (128 - n) = 2 * 2 ^ (128 - (n + 1)) := by
          rw [← pow_succ']; congr 1; omega
        omega) (by omega)]
    have hpb : pn 128 (b <<< 1).toNat = X * pn 128 b.toNat := by
      rw [hb2, show pn 128 (2 * b.toNat) = X * pn 127 b.toNat from pn_double 127 _,
        pn_of_lt (m := 127) (n := 128) (by
          have : 2 ^ (128 - (n + 1)) ≤ 2 ^ 127 := Nat.pow_le_pow_right (by omega) (by omega)
          omega) (by omega)]
    rw [hpb, BitVec.toNat_ushiftRight, Nat.shiftRight_one]
    rw [pn_succ n a.toNat]
    have h0 : a.getLsbD 0 = a.toNat.testBit 0 := rfl
    by_cases ha : a.toNat.testBit 0
    · simp only [h0, ha, ite_true, BitVec.toNat_xor, pn_xor]
      ring
    · simp only [h0, ha, Bool.false_eq_true, ite_false]
      ring

theorem toNat_wide (h l : UInt64) : (wide h l).toNat = h.toNat * 2 ^ 64 + l.toNat := by
  rw [wide, BitVec.toNat_append, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
    ← Nat.shiftLeft_add_eq_or_of_lt (UInt64.toNat_lt l), Nat.shiftLeft_eq]

/-! ## Words with holes -/

/-- The masks: mask `r` keeps the bits `4t + r`, `t < 8`. -/
def hm : ℕ → ℕ
  | 0 => 0x11111111
  | 1 => 0x22222222
  | 2 => 0x44444444
  | _ => 0x88888888

theorem testBit_hm (r : ℕ) (hr : r < 4) (i : ℕ) : (hm r).testBit i = decide (i < 32 ∧ i % 4 = r) := by
  rcases lt_or_ge i 64 with hi | hi
  · have h : ∀ r < 4, ∀ i < 64, (hm r).testBit i = decide (i < 32 ∧ i % 4 = r) := by decide
    exact h r hr i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show hm r < 2 ^ 64 by
      rcases r with _ | _ | _ | _ <;> simp [hm]) (Nat.pow_le_pow_right (by omega) hi))]
    simp; omega

/-- A word's bits `4t + r`, `t < 8`, as the coefficients of a polynomial over `ℕ`. -/
noncomputable def U (r a : ℕ) : ℕ[X] := ∑ t ∈ Finset.range 8, C (if a.testBit (4 * t + r) then 1 else 0) * X ^ t

theorem coeff_U (r a j : ℕ) : (U r a).coeff j = if j < 8 ∧ a.testBit (4 * j + r) = true then 1 else 0 := by
  simp only [U, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < 8 <;> by_cases h : a.testBit (4 * j + r) <;> simp [hj, h]

theorem coeff_U_le (r a j : ℕ) : (U r a).coeff j ≤ 1 := by
  rw [coeff_U]; split <;> omega

/-- **A polynomial with coefficients below `16`, evaluated at `16`**: its bits `4m + e` are coefficient `m`'s. -/
theorem testBit_eval16 (P : ℕ[X]) (hP : ∀ j, P.coeff j < 16) (m e : ℕ) (he : e < 4) :
    (P.eval 16).testBit (4 * m + e) = (P.coeff m).testBit e := by
  have hv : ∀ Q : ℕ[X], Q.eval 16 = Q.coeff 0 + 16 * (divX Q).eval 16 := fun Q ↦ by
    conv_lhs => rw [← divX_mul_X_add Q]
    simp only [eval_add, eval_mul, eval_X, eval_C]; ring
  induction m generalizing P with
  | zero =>
    have h1 : (P.eval 16) % 2 ^ 4 = P.coeff 0 := by
      rw [hv, show (2 : ℕ) ^ 4 = 16 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hP 0)]
    have h2 := Nat.testBit_mod_two_pow (P.eval 16) 4 e
    simp only [he, decide_true, Bool.true_and, h1] at h2
    simpa using h2.symm
  | succ m ih =>
    have h1 : (P.eval 16) / 2 ^ 4 = (divX P).eval 16 := by
      rw [hv, show (2 : ℕ) ^ 4 = 16 from rfl, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hP 0), Nat.zero_add]
    rw [show 4 * (m + 1) + e = (4 * m + e) + 4 by ring, ← Nat.testBit_div_two_pow, h1,
      ih (divX P) (fun j ↦ by rw [coeff_divX]; exact hP _), coeff_divX]

theorem coeff_UU_le (r a s b j : ℕ) : (U r a * U s b).coeff j ≤ 8 := by
  rw [U, Finset.sum_mul, finsetSum_coeff]
  calc ∑ t ∈ Finset.range 8, (C (if a.testBit (4 * t + r) then 1 else 0) * X ^ t * U s b).coeff j
      ≤ ∑ t ∈ Finset.range 8, 1 := by
        apply Finset.sum_le_sum
        intro t _
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        have := coeff_U_le s b (j - t)
        split <;> split <;> omega
    _ = 8 := by simp

theorem testBit_le_one {n e : ℕ} (hn : n ≤ 1) (he : e ≠ 0) : n.testBit e = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show n < 2 ^ 1 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The masked word, a polynomial over `ℕ` at `16`, moved up `r` bits. -/
theorem and_hm (r a : ℕ) (hr : r < 4) : a &&& hm r = (U r a).eval 16 * 2 ^ r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_hm r hr, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hir : r ≤ i
  · obtain ⟨q, e, he, hi⟩ : ∃ q e, e < 4 ∧ i - r = 4 * q + e :=
      ⟨(i - r) / 4, (i - r) % 4, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    rw [hi, testBit_eval16 _ (fun j ↦ by have := coeff_U_le r a j; omega) q e he]
    by_cases he0 : e = 0
    · subst he0
      have hi' : i = 4 * q + r := by omega
      subst hi'
      rw [coeff_U]
      by_cases hq : q < 8 <;> by_cases ha : a.testBit (4 * q + r) <;> simp [ha, hq] <;> omega
    · rw [testBit_le_one (coeff_U_le r a q) he0]
      simp; omega
  · simp [hir]; omega

theorem natCast_zmod2 (n : ℕ) : ((n : ℕ) : ZMod 2) = if n.testBit 0 then 1 else 0 := by
  rw [← ZMod.natCast_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- The masked word as a polynomial over `ZMod 2`. -/
theorem pn_hole (r a : ℕ) (hr : r < 4) :
    pn 64 (a &&& hm r) = X ^ r * expand (ZMod 2) 4 (map (Nat.castRingHom (ZMod 2)) (U r a)) := by
  ext i
  rw [coeff_pn, coeff_X_pow_mul', Nat.testBit_and, testBit_hm r hr]
  by_cases hir : r ≤ i
  · simp only [hir, ↓reduceIte]
    rw [coeff_expand (by omega), coeff_map]
    by_cases hd : 4 ∣ i - r
    · obtain ⟨q, hq⟩ := hd
      have hi' : i = 4 * q + r := by omega
      subst hi'
      simp only [show 4 ∣ 4 * q + r - r from ⟨q, hq⟩, ↓reduceIte, show (4 * q + r - r) / 4 = q by omega,
        coeff_U]
      by_cases hq8 : q < 8 <;> by_cases ha : a.testBit (4 * q + r) <;> simp [hq8, ha] <;> omega
    · simp only [hd, ↓reduceIte]
      simp; omega
  · simp only [hir, ↓reduceIte]; simp; omega

theorem hm_lt (r : ℕ) : hm r < 2 ^ 32 := by
  unfold hm; split <;> norm_num

theorem and_hm_lt (r a : ℕ) : a &&& hm r < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (hm_lt r)

/-- **A product of words with holes**: at the bits of its class it is the product of their polynomials over
`ZMod 2`, which has no other bits. -/
theorem coeff_pn_holes (r s a b k : ℕ) (hr : r < 4) (hs : s < 4) :
    (pn 64 (a &&& hm r) * pn 64 (b &&& hm s)).coeff k =
      if k % 4 = (r + s) % 4 then
        (if ((a &&& hm r) * (b &&& hm s)).testBit k then 1 else 0) else 0 := by
  have hprod : (a &&& hm r) * (b &&& hm s) = (U r a * U s b).eval 16 * 2 ^ (r + s) := by
    rw [and_hm r a hr, and_hm s b hs, eval_mul, pow_add]; ring
  have hpoly : pn 64 (a &&& hm r) * pn 64 (b &&& hm s) =
      X ^ (r + s) * expand (ZMod 2) 4 (map (Nat.castRingHom (ZMod 2)) (U r a * U s b)) := by
    rw [pn_hole r a hr, pn_hole s b hs, Polynomial.map_mul, map_mul, pow_add]; ring
  rw [hpoly, coeff_X_pow_mul', hprod, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hk : r + s ≤ k
  · simp only [hk, ↓reduceIte, decide_true, Bool.true_and]
    rw [coeff_expand (by omega), coeff_map]
    by_cases hd : 4 ∣ k - (r + s)
    · obtain ⟨q, hq⟩ := hd
      have hc : k % 4 = (r + s) % 4 := by omega
      have h16 := testBit_eval16 (U r a * U s b) (fun j ↦ by have := coeff_UU_le r a s b j; omega) q 0
        (by omega)
      rw [Nat.add_zero] at h16
      simp only [hc, hq, h16, Nat.dvd_mul_right, ↓reduceIte, show 4 * q / 4 = q by omega, Nat.coe_castRingHom,
        natCast_zmod2]
    · have hc : ¬ k % 4 = (r + s) % 4 := by omega
      simp only [hd, hc, ↓reduceIte]
  · have : ¬ k ≥ r + s := by omega
    simp only [hk, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
    split <;> rfl

theorem pn_split4 (a : ℕ) (ha : a < 2 ^ 32) :
    pn 64 a = pn 64 (a &&& hm 0) + pn 64 (a &&& hm 1) + pn 64 (a &&& hm 2) + pn 64 (a &&& hm 3) := by
  have h : a = (a &&& hm 0) ^^^ (a &&& hm 1) ^^^ (a &&& hm 2) ^^^ (a &&& hm 3) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, testBit_hm 0 (by omega), testBit_hm 1 (by omega),
      testBit_hm 2 (by omega), testBit_hm 3 (by omega)]
    by_cases hi : i < 32
    · have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp [hi]
  conv_lhs => rw [h]
  rw [pn_xor, pn_xor, pn_xor]

theorem testBit_m64 (k : ℕ) (hk : k < 64) :
    (0x1111111111111111 : ℕ).testBit k = decide (k % 4 = 0) ∧ (0x2222222222222222 : ℕ).testBit k = decide (k % 4 = 1) ∧
      (0x4444444444444444 : ℕ).testBit k = decide (k % 4 = 2) ∧
      (0x8888888888888888 : ℕ).testBit k = decide (k % 4 = 3) := by
  have h : ∀ k < 64, (0x1111111111111111 : ℕ).testBit k = decide (k % 4 = 0) ∧
      (0x2222222222222222 : ℕ).testBit k = decide (k % 4 = 1) ∧
      (0x4444444444444444 : ℕ).testBit k = decide (k % 4 = 2) ∧
      (0x8888888888888888 : ℕ).testBit k = decide (k % 4 = 3) := by decide
  exact h k hk

/-- `clmul32`'s bit `k`: the `xor` of the four products of words with holes of its class. -/
theorem testBit_clmul32 (a b : UInt64) (k : ℕ) (hk : k < 64) :
    (clmul32 a b).toNat.testBit k =
      if k % 4 = 0 then
        ((a.toNat &&& hm 0) * (b.toNat &&& hm 0)).testBit k ^^ ((a.toNat &&& hm 1) * (b.toNat &&& hm 3)).testBit k ^^
          ((a.toNat &&& hm 2) * (b.toNat &&& hm 2)).testBit k ^^ ((a.toNat &&& hm 3) * (b.toNat &&& hm 1)).testBit k
      else if k % 4 = 1 then
        ((a.toNat &&& hm 0) * (b.toNat &&& hm 1)).testBit k ^^ ((a.toNat &&& hm 1) * (b.toNat &&& hm 0)).testBit k ^^
          ((a.toNat &&& hm 2) * (b.toNat &&& hm 3)).testBit k ^^ ((a.toNat &&& hm 3) * (b.toNat &&& hm 2)).testBit k
      else if k % 4 = 2 then
        ((a.toNat &&& hm 0) * (b.toNat &&& hm 2)).testBit k ^^ ((a.toNat &&& hm 1) * (b.toNat &&& hm 1)).testBit k ^^
          ((a.toNat &&& hm 2) * (b.toNat &&& hm 0)).testBit k ^^ ((a.toNat &&& hm 3) * (b.toNat &&& hm 3)).testBit k
      else
        ((a.toNat &&& hm 0) * (b.toNat &&& hm 3)).testBit k ^^ ((a.toNat &&& hm 1) * (b.toNat &&& hm 2)).testBit k ^^
          ((a.toNat &&& hm 2) * (b.toNat &&& hm 1)).testBit k ^^
          ((a.toNat &&& hm 3) * (b.toNat &&& hm 0)).testBit k := by
  obtain ⟨m0, m1, m2, m3⟩ := testBit_m64 k hk
  simp only [clmul32, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_mul,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    show (0x11111111 : UInt64).toNat = hm 0 from rfl, show (0x22222222 : UInt64).toNat = hm 1 from rfl,
    show (0x44444444 : UInt64).toNat = hm 2 from rfl, show (0x88888888 : UInt64).toNat = hm 3 from rfl,
    show (0x1111111111111111 : UInt64).toNat = 0x1111111111111111 from rfl,
    show (0x2222222222222222 : UInt64).toNat = 0x2222222222222222 from rfl,
    show (0x4444444444444444 : UInt64).toNat = 0x4444444444444444 from rfl,
    show (0x8888888888888888 : UInt64).toNat = 0x8888888888888888 from rfl, m0, m1, m2, m3]
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [h]

theorem ite_xor4 (p q r t : Bool) :
    ((if (p ^^ q ^^ r ^^ t) = true then 1 else 0 : ZMod 2)) =
      (if p = true then 1 else 0) + (if q = true then 1 else 0) + (if r = true then 1 else 0) +
        (if t = true then 1 else 0) := by
  cases p <;> cases q <;> cases r <;> cases t <;> decide

/-- **`clmul32` multiplies polynomials.** -/
theorem pn_clmul32 (a b : UInt64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    pn 64 (clmul32 a b).toNat = pn 64 a.toNat * pn 64 b.toNat := by
  rw [pn_split4 _ ha, pn_split4 _ hb]
  ext k
  simp only [add_mul, mul_add, coeff_add]
  rw [coeff_pn]
  have H (r s : ℕ) (hr : r < 4) (hs : s < 4) := coeff_pn_holes r s a.toNat b.toNat k hr hs
  rw [H 0 0 (by omega) (by omega), H 0 1 (by omega) (by omega), H 0 2 (by omega) (by omega),
    H 0 3 (by omega) (by omega), H 1 0 (by omega) (by omega), H 1 1 (by omega) (by omega),
    H 1 2 (by omega) (by omega), H 1 3 (by omega) (by omega), H 2 0 (by omega) (by omega),
    H 2 1 (by omega) (by omega), H 2 2 (by omega) (by omega), H 2 3 (by omega) (by omega),
    H 3 0 (by omega) (by omega), H 3 1 (by omega) (by omega), H 3 2 (by omega) (by omega),
    H 3 3 (by omega) (by omega)]
  by_cases hk : k < 64
  · rw [testBit_clmul32 a b k hk]
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h <;>
      simp only [h, hk, true_and, ↓reduceIte, ite_xor4, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
        add_zero, zero_add] <;> ring
  · have hz (r s : ℕ) : ((a.toNat &&& hm r) * (b.toNat &&& hm s)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mul_lt_mul'' (and_hm_lt r _) (and_hm_lt s _))
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hk, hz]

/-! ## Halves -/

theorem pn_zero_val (n : ℕ) : pn n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pn_succ, ih]

/-- A word of two halves: its polynomial is the low half's plus `X^m` times the high half's. -/
theorem pn_split (m n H L : ℕ) (hL : L < 2 ^ m) : pn (m + n) (H * 2 ^ m + L) = pn m L + X ^ m * pn n H := by
  induction m generalizing L with
  | zero => simp at hL; subst hL; simp [pn_zero]
  | succ m ih =>
    have hc : H * 2 ^ (m + 1) = 2 * (H * 2 ^ m) := by rw [pow_succ]; ring
    rw [show m + 1 + n = (m + n) + 1 by omega, pn_succ, pn_succ m L, hc,
      show (2 * (H * 2 ^ m) + L) / 2 = H * 2 ^ m + L / 2 by omega,
      ih (L / 2) (by rw [pow_succ] at hL; omega), Nat.testBit_zero, Nat.testBit_zero,
      show (2 * (H * 2 ^ m) + L) % 2 = L % 2 by omega]
    ring

theorem two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

/-- **`clmul64` is the statement's carry-less product**, on 128-bit vectors. -/
theorem wide_clmul64 (x y : UInt64) :
    wide (clmul64 x y).1 (clmul64 x y).2 = clmulWide 64 x.toBitVec (wide 0 y) 0 := by
  have hy : (wide 0 y).toNat = y.toNat := by rw [toNat_wide]; simp
  apply BitVec.eq_of_toNat_eq
  apply pn_ext (n := 128) (BitVec.isLt _) (BitVec.isLt _)
  rw [pn_clmulWide 64 _ _ 0 (by rw [hy]; exact UInt64.toNat_lt y) le_rfl,
    show (0 : BitVec 128).toNat = 0 from rfl, pn_zero_val, zero_add,
    hy, pn_of_lt (UInt64.toNat_lt y) (by omega), UInt64.toNat_toBitVec, toNat_wide,
    show (128 : ℕ) = 64 + 64 from rfl, pn_split 64 64 _ _ (UInt64.toNat_lt _)]
  -- The halves.
  have hlo (z : UInt64) : (z &&& 0xffffffff).toNat = z.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hhi (z : UInt64) : (z >>> 32).toNat = z.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hsplit (z : ℕ) (hz : z < 2 ^ 64) : pn 64 z = pn 32 (z % 2 ^ 32) + X ^ 32 * pn 32 (z / 2 ^ 32) := by
    conv_lhs => rw [← Nat.div_add_mod z (2 ^ 32), Nat.mul_comm]
    exact pn_split 32 32 _ _ (Nat.mod_lt _ (by omega))
  have hdiv (z : UInt64) : z.toNat / 2 ^ 32 < 2 ^ 32 := by have := UInt64.toNat_lt z; omega
  have hmod (z : UInt64) : z.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have h32 (z : ℕ) (hz : z < 2 ^ 32) : pn 64 z = pn 32 z := pn_of_lt hz (by omega)
  -- The three products.
  have hxl : (x &&& 0xffffffff).toNat < 2 ^ 32 := by rw [hlo]; exact hmod x
  have hyl : (y &&& 0xffffffff).toNat < 2 ^ 32 := by rw [hlo]; exact hmod y
  have hxh : (x >>> 32).toNat < 2 ^ 32 := by rw [hhi]; exact hdiv x
  have hyh : (y >>> 32).toNat < 2 ^ 32 := by rw [hhi]; exact hdiv y
  have hxm : ((x &&& (0xffffffff : UInt64)) ^^^ (x >>> 32)).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hxl hxh
  have hym : ((y &&& (0xffffffff : UInt64)) ^^^ (y >>> 32)).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hyl hyh
  -- The middle word moved up 32 bits.
  have hmid (z : UInt64) :
      pn 64 (z <<< 32).toNat + X ^ 64 * pn 64 (z >>> 32).toNat = X ^ 32 * pn 64 z.toNat := by
    have hl : (z <<< 32).toNat = (z.toNat % 2 ^ 32) * 2 ^ 32 + 0 := by
      rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mul_mod_mul_right, Nat.add_zero]
    rw [hl, show (64 : ℕ) = 32 + 32 from rfl, pn_split 32 32 _ _ (by omega), pn_zero_val, hhi,
      ← show (64 : ℕ) = 32 + 32 from rfl, h32 _ (hdiv z), hsplit _ (UInt64.toNat_lt z)]
    ring
  have ex := hsplit _ (UInt64.toNat_lt x)
  have ey := hsplit _ (UInt64.toNat_lt y)
  have ell := pn_clmul32 _ _ hxl hyl
  have ehh := pn_clmul32 _ _ hxh hyh
  have emm := pn_clmul32 _ _ hxm hym
  rw [UInt64.toNat_xor, UInt64.toNat_xor, pn_xor, pn_xor] at emm
  rw [h32 _ hxl, h32 _ hyl, hlo, hlo] at ell
  rw [h32 _ hxh, h32 _ hyh, hhi, hhi] at ehh
  rw [h32 _ hxl, h32 _ hyl, h32 _ hxh, h32 _ hyh, hlo, hlo, hhi, hhi] at emm
  simp only [clmul64, UInt64.toNat_xor, pn_xor]
  have em := hmid ((clmul32 ((x &&& (0xffffffff : UInt64)) ^^^ (x >>> 32))
    ((y &&& (0xffffffff : UInt64)) ^^^ (y >>> 32))) ^^^
    clmul32 (x &&& (0xffffffff : UInt64)) (y &&& (0xffffffff : UInt64)) ^^^ clmul32 (x >>> 32) (y >>> 32))
  rw [UInt64.toNat_xor, UInt64.toNat_xor, pn_xor, pn_xor, emm, ell, ehh] at em
  rw [ell, ehh, ex, ey]
  linear_combination em + (X ^ 32 * (pn 32 (x.toNat % 2 ^ 32) * pn 32 (y.toNat % 2 ^ 32) +
    pn 32 (x.toNat / 2 ^ 32) * pn 32 (y.toNat / 2 ^ 32))) * two_eq_zero_poly

/-- **`mulK` is `K.mul`**, and compiles in its place. -/
@[csimp] public theorem K.mul_eq_mulK : @K.mul = @mulK := by
  funext a b
  have h1 := wide_clmul 64 a.lane 0 b.lane 0 0
  rw [wide_zero] at h1
  obtain ⟨e1, e2⟩ := wide_inj (h1.trans (wide_clmul64 a.lane b.lane).symm)
  simp only [K.mul, mulK, e1, e2]

/-- info: 'Test.Fast.K.mul_eq_mulK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.K.mul_eq_mulK

end Test.Fast
