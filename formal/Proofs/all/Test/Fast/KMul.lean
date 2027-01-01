module

public import LeanPCS.Fast.Field

/-!
# `K`'s product by integer products of words with holes

`K.mul` multiplies bit by bit (`K.clmul`, 64 steps). `mulK` computes the same carry-less product with the machine's
integer product: a word below `2^32` is split into four words with holes, `a_r` keeping the bits `4t + r`; in the
integer product `a_r · b_s` the bit `4m + r + s` is the parity of the pairs of bits that meet there, at most eight of
them, so no carry reaches the next such bit; the four products whose holes meet at a bit class are summed by `xor` and
masked to it (`clmul32`). The 64-bit product is three of these by Karatsuba on halves, then reduced (`K.reduce`).

The proof is on naturals, with `xor` for the sum: `clN n a b` is the carry-less product of `a`'s low `n` bits and
`b`, the statement's loop (`Fast.Field`'s `clmulWide`) on 128-bit vectors (`toNat_clmulWide`). It is linear in each
factor and commutes with shifts. A product of words with holes has, at its class's bits, the parities of nibble
digits that never carry (at most eight pairs of bits meet in one): `clN`'s bits there (`nib_mul`, `clN_hole`). So
`clmul32` is `clN` (`toNat_clmul32`), and Karatsuba's three products are its four (`wide_clmul64`).
-/

open LeanPCS

namespace Test.Fast

open Spec.Field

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


/-! ## Bits and `xor` on naturals -/

theorem testBit_mul_pow (x s i : Nat) : (x * 2 ^ s).testBit i = (decide (i ≥ s) && x.testBit (i - s)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

theorem xor_mul_pow (a b s : Nat) : (a ^^^ b) * 2 ^ s = a * 2 ^ s ^^^ b * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_mul_pow, Nat.testBit_xor]
  cases decide (i ≥ s) <;> simp

theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_div_two, Nat.testBit_xor]

theorem xor_left_comm' (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_cancel_left' (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem bne_left_comm' (a b c : Bool) : (a != (b != c)) = (b != (a != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem testBit_16_mul (z i : Nat) : (16 * z).testBit i = (decide (i ≥ 4) && z.testBit (i - 4)) := by
  rw [Nat.mul_comm, show (16 : Nat) = 2 ^ 4 from rfl, testBit_mul_pow]

theorem ite_mul_pow (c : Bool) (b s : Nat) :
    (if c = true then b * 2 ^ s else 0) = (if c = true then b else 0) * 2 ^ s := by
  cases c <;> simp

/-! ## The carry-less product on naturals -/

open Fast.Field

/-- `a`'s low `n` bits times `b`, carry-less: bit `0` of `a` adds `b`, then `a` moves right and `b` left. -/
def clN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if a.testBit 0 then b else 0) ^^^ clN n (a / 2) (2 * b)

theorem clN_zero_left (n b : Nat) : clN n 0 b = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [clN, ih]

theorem clN_xor_right (n a b c : Nat) : clN n a (b ^^^ c) = clN n a b ^^^ clN n a c := by
  induction n generalizing a b c with
  | zero => simp [clN]
  | succ n ih =>
    have h2 : 2 * (b ^^^ c) = 2 * b ^^^ 2 * c := by
      simpa [Nat.mul_comm] using xor_mul_pow b c 1
    simp only [clN, h2, ih]
    cases a.testBit 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, Nat.xor_assoc, xor_left_comm']

theorem clN_xor_left (n a a' b : Nat) : clN n (a ^^^ a') b = clN n a b ^^^ clN n a' b := by
  induction n generalizing a a' b with
  | zero => simp [clN]
  | succ n ih =>
    simp only [clN, Nat.testBit_xor, xor_div_two, ih]
    cases a.testBit 0 <;> cases a'.testBit 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.false_xor, Bool.xor_self, Nat.zero_xor,
          Nat.xor_assoc, xor_left_comm', xor_cancel_left']

theorem clN_mul_pow_right (n a b s : Nat) : clN n a (b * 2 ^ s) = clN n a b * 2 ^ s := by
  induction n generalizing a b with
  | zero => simp [clN]
  | succ n ih =>
    simp only [clN, ← Nat.mul_assoc, ih, ite_mul_pow, xor_mul_pow]

/-- Splitting `a`'s bits at `n`. -/
theorem clN_add (n k a b : Nat) : clN (n + k) a b = clN n a b ^^^ clN k (a / 2 ^ n) (b * 2 ^ n) := by
  induction n generalizing a b with
  | zero => simp [clN]
  | succ n ih =>
    rw [Nat.add_right_comm, clN, ih, clN, Nat.xor_assoc, Nat.div_div_eq_div_mul, ← Nat.pow_succ',
      show 2 * b * 2 ^ n = b * 2 ^ (n + 1) by rw [Nat.pow_succ', Nat.mul_comm 2 b, Nat.mul_assoc]]

theorem clN_of_lt {m a : Nat} (k b : Nat) (h : a < 2 ^ m) : clN (m + k) a b = clN m a b := by
  rw [clN_add, Nat.div_eq_of_lt h, clN_zero_left, Nat.xor_zero]

theorem clN_mul_pow_zero (s a b : Nat) : clN s (a * 2 ^ s) b = 0 := by
  induction s generalizing a b with
  | zero => rfl
  | succ s ih =>
    rw [clN, show a * 2 ^ (s + 1) / 2 = a *
        2 ^ s by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)],
      ih, testBit_mul_pow]
    simp

theorem clN_mul_pow_left (s n a b : Nat) : clN (s + n) (a * 2 ^ s) b = clN n a b * 2 ^ s := by
  rw [clN_add, clN_mul_pow_zero, Nat.zero_xor, Nat.mul_div_cancel _ (Nat.two_pow_pos s), clN_mul_pow_right]

/-- **The statement's loop is `clN`** (`clmulWide`, on 128-bit vectors), `b` below `2^(128 - n)`. -/
theorem toNat_clmulWide (n : Nat) (a : BitVec 64) (b acc : BitVec 128) (hb : b.toNat < 2 ^ (128 - n))
    (hn : n ≤ 64) : (clmulWide n a b acc).toNat = acc.toNat ^^^ clN n a.toNat b.toNat := by
  induction n generalizing a b acc with
  | zero => simp [clmulWide, clN]
  | succ n ih =>
    have hp : 2 ^ (128 - n) = 2 * 2 ^ (128 - (n + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hb2 : (b <<< 1).toNat = 2 * b.toNat := by
      have : 2 ^ (128 - n) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    rw [clmulWide, ih (a >>> 1) (b <<< 1) _ (by rw [hb2]; omega) (by omega), hb2, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, clN]
    have h0 : a.getLsbD 0 = a.toNat.testBit 0 := rfl
    rw [h0]
    cases a.toNat.testBit 0 <;> simp [BitVec.toNat_xor, Nat.xor_assoc]

/-! ## Nibble digits -/

/-- Digit `m` of `x` in base `16`. -/
def dig (m x : Nat) : Nat := x / 2 ^ (4 * m) % 16

theorem dig_succ (m x : Nat) : dig (m + 1) x = dig m (x / 16) := by
  rw [dig, dig, Nat.div_div_eq_div_mul, show 4 * (m + 1) = 4 + 4 * m by omega, Nat.pow_add]

theorem dig_mul16 (m x : Nat) : dig (m + 1) (16 * x) = dig m x := by
  rw [dig_succ, Nat.mul_div_cancel_left _ (by omega)]

theorem dig_mul16_zero (x : Nat) : dig 0 (16 * x) = 0 := by
  simp [dig]

/-- **Digits that do not carry add.** -/
theorem dig_add (m x y : Nat) (h : ∀ j, dig j x + dig j y < 16) : dig m (x + y) = dig m x + dig m y := by
  induction m generalizing x y with
  | zero =>
    have := h 0
    simp only [dig, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this ⊢
    omega
  | succ m ih =>
    have h0 := h 0
    simp only [dig, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [dig_succ, dig_succ, dig_succ, show (x + y) / 16 = x / 16 + y / 16 by omega]
    exact ih _ _ fun j ↦ by rw [← dig_succ, ← dig_succ]; exact h (j + 1)

theorem testBit_four_mul (m x : Nat) : x.testBit (4 * m) = decide (dig m x % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, dig, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]

theorem testBit_add_dig (m x y : Nat) (h : ∀ j, dig j x + dig j y < 16) :
    (x + y).testBit (4 * m) = (x.testBit (4 * m) ^^ y.testBit (4 * m)) := by
  rw [testBit_four_mul, testBit_four_mul, testBit_four_mul, dig_add m x y h]
  rcases Nat.mod_two_eq_zero_or_one (dig m x) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (dig m y) with hy | hy <;> simp [Nat.add_mod, hx, hy]

/-- A number whose bits are at multiples of `4` below `4 n`. -/
def Nib (n x : Nat) : Prop := ∀ i, x.testBit i = true → i % 4 = 0 ∧ i < 4 * n

theorem dig_le_one {n x : Nat} (hx : Nib n x) (m : Nat) : dig m x ≤ 1 := by
  have hb (j : Nat) (hj : j < 4) : (dig m x).testBit j = x.testBit (4 * m + j) := by
    rw [dig, show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [hj, Nat.add_comm]
  have hf (j : Nat) (hj : 0 < j) (hj4 : j < 4) : (dig m x).testBit j = false := by
    rw [hb j hj4]
    cases h : x.testBit (4 * m + j)
    · rfl
    · have := (hx _ h).1; omega
  have key : ∀ d < 16, d.testBit 1 = false → d.testBit 2 = false → d.testBit 3 = false → d ≤ 1 := by decide
  exact key _ (Nat.mod_lt _ (by omega)) (hf 1 (by omega) (by omega)) (hf 2 (by omega) (by omega))
    (hf 3 (by omega) (by omega))

theorem eq_zero_of_nib {x : Nat} (hx : Nib 0 x) : x = 0 :=
  Nat.eq_of_testBit_eq fun i ↦ by
    cases h : x.testBit i
    · simp
    · have := (hx i h).2; omega

/-- **A product of nibble numbers**: its digits are at most `n` (no carry), and at multiples of `4` its bits are
`clN`'s, which has no others. -/
theorem nib_mul : ∀ (n x y : Nat), n ≤ 8 → Nib n x → Nib 8 y →
    (∀ m, dig m (x * y) ≤ n) ∧ ∀ i, (clN (4 * n) x y).testBit i = (decide (i % 4 = 0) && (x * y).testBit i)
  | 0, x, y, _, hx, _ => by
    rw [eq_zero_of_nib hx]
    exact ⟨fun m ↦ by simp [dig], fun i ↦ by simp [clN]⟩
  | n + 1, x, y, hn, hx, hy => by
    have hxb (j : Nat) (hj : 0 < j) (hj4 : j < 4) : x.testBit j = false := by
      cases h : x.testBit j
      · rfl
      · have := (hx j h).1; omega
    have hx1 : Nib n (x / 16) := fun i h ↦ by
      rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow] at h
      have := hx _ h; omega
    have ih := nib_mul n (x / 16) y (by omega) hx1 hy
    -- `x` is its bit `0` plus `16 (x / 16)`.
    have hc : x % 16 = if x.testBit 0 then 1 else 0 := by
      have := dig_le_one hx 0
      simp only [dig, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
      rw [Nat.testBit_zero]
      by_cases h : x % 2 = 1 <;> simp [h] <;> omega
    have hxy : x * y = (if x.testBit 0 then y else 0) + 16 * (x / 16 * y) := by
      rw [show x * y = (x % 16 + 16 * (x / 16)) * y by rw [Nat.mod_add_div], hc]
      cases x.testBit 0 <;> simp [Nat.add_mul, Nat.mul_assoc]
    have hcy (m : Nat) : dig m (if x.testBit 0 then y else 0) ≤ 1 := by
      cases x.testBit 0
      · simp [dig]
      · exact dig_le_one hy m
    have h16 (m : Nat) : dig m (16 * (x / 16 * y)) ≤ n := by
      cases m with
      | zero => rw [dig_mul16_zero]; omega
      | succ m => rw [dig_mul16]; exact ih.1 m
    have hsum : ∀ j, dig j (if x.testBit 0 then y else 0) + dig j (16 * (x / 16 * y)) < 16 := fun j ↦ by
      have := hcy j; have := h16 j; omega
    refine ⟨fun m ↦ by rw [hxy, dig_add m _ _ hsum]; have := hcy m; have := h16 m; omega, fun i ↦ ?_⟩
    have h4 : clN 4 x y = if x.testBit 0 then y else 0 := by
      simp only [clN, Nat.testBit_div_two, Nat.reduceAdd, hxb 1 (by omega) (by omega),
        hxb 2 (by omega) (by omega), hxb 3 (by omega) (by omega), Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, clN_add, h4, clN_mul_pow_right, Nat.testBit_xor, testBit_mul_pow,
      show (2 : Nat) ^ 4 = 16 from rfl, ih.2]
    have hyb : (if x.testBit 0 then y else 0).testBit i = true → i % 4 = 0 := fun h ↦ by
      cases hb : x.testBit 0 <;> rw [hb] at h
      · simp at h
      · exact (hy i (by simpa using h)).1
    by_cases hi : i % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, i = 4 * m := ⟨i / 4, by omega⟩
      rw [hxy, testBit_add_dig m _ _ hsum, testBit_16_mul]
      simp only [hi, decide_true, Bool.true_and]
      congr 1
      by_cases hm : 4 * m ≥ 4
      · simp [hm, show (4 * m - 4) % 4 = 0 by omega]
      · simp [hm]
    · simp only [hi, decide_false, Bool.false_and]
      cases h : (if x.testBit 0 then y else 0).testBit i
      · by_cases h4 : i ≥ 4
        · simp [h4, show ¬ (i - 4) % 4 = 0 by omega]
        · simp [h4]
      · exact absurd (hyb h) hi

/-! ## Words with holes -/

/-- The masks: mask `r` keeps the bits `4t + r`, `t < 8`. -/
def hm : Nat → Nat
  | 0 => 0x11111111
  | 1 => 0x22222222
  | 2 => 0x44444444
  | _ => 0x88888888

theorem testBit_hm (r : Nat) (hr : r < 4) (i : Nat) : (hm r).testBit i = decide (i < 32 ∧ i % 4 = r) := by
  rcases Nat.lt_or_ge i 64 with hi | hi
  · have h : ∀ r < 4, ∀ i < 64, (hm r).testBit i = decide (i < 32 ∧ i % 4 = r) := by decide
    exact h r hr i hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show hm r < 2 ^ 64 by
      rcases r with _ | _ | _ | _ <;> simp [hm]) (Nat.pow_le_pow_right (by omega) hi))]
    simp; omega

theorem and_hm_lt (r a : Nat) : a &&& hm r < 2 ^ 32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by unfold hm; split <;> decide)

/-- A masked word is a nibble number moved up `r` bits. -/
theorem hole (r a : Nat) (hr : r < 4) :
    a &&& hm r = (a &&& hm r) / 2 ^ r * 2 ^ r ∧ Nib 8 ((a &&& hm r) / 2 ^ r) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [testBit_mul_pow, Nat.testBit_div_two_pow, Nat.testBit_and, testBit_hm r hr]
    by_cases h : i ≥ r
    · simp [h, Nat.sub_add_cancel h]
    · simp [h]; omega
  · intro i h
    rw [Nat.testBit_div_two_pow, Nat.testBit_and, testBit_hm r hr] at h
    simp at h; omega

/-- **A product of words with holes**: at the bits of its class, `clN`'s bits; `clN` has no others. -/
theorem clN_hole (a b r s : Nat) (hr : r < 4) (hs : s < 4) (i : Nat) :
    (clN 32 (a &&& hm r) (b &&& hm s)).testBit i =
      (decide (i % 4 = (r + s) % 4) && ((a &&& hm r) * (b &&& hm s)).testBit i) := by
  obtain ⟨ea, na⟩ := hole r a hr
  obtain ⟨eb, nb⟩ := hole s b hs
  have hc := (nib_mul 8 _ _ (Nat.le_refl _) na nb).2
  rw [← clN_of_lt r _ (and_hm_lt r a), Nat.add_comm, ea, clN_mul_pow_left, eb, clN_mul_pow_right,
    show (a &&& hm r) / 2 ^ r * 2 ^ r * ((b &&& hm s) / 2 ^ s * 2 ^ s) =
      (a &&& hm r) / 2 ^ r * ((b &&& hm s) / 2 ^ s) * 2 ^ s * 2 ^ r by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc],
    testBit_mul_pow, testBit_mul_pow, testBit_mul_pow, testBit_mul_pow, hc]
  by_cases h : r + s ≤ i
  · have e : (i - r - s) % 4 = 0 ↔ i % 4 = (r + s) % 4 := by omega
    simp [show i ≥ r by omega, show i - r ≥ s by omega, e]
  · by_cases h' : i ≥ r
    · simp [h', show ¬ i - r ≥ s by omega]
    · simp [h']

/-! ## `clmul32` and `clmul64` -/

/-- The masks of `clmul32`'s classes. -/
def cm : Nat → Nat
  | 0 => 0x1111111111111111
  | 1 => 0x2222222222222222
  | 2 => 0x4444444444444444
  | _ => 0x8888888888888888

theorem testBit_cm (c : Nat) (hc : c < 4) (i : Nat) : (cm c).testBit i = decide (i < 64 ∧ i % 4 = c) := by
  rcases Nat.lt_or_ge i 64 with hi | hi
  · have h : ∀ c < 4, ∀ i < 64, (cm c).testBit i = decide (i < 64 ∧ i % 4 = c) := by decide
    exact h c hc i hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show cm c < 2 ^ 64 by
      rcases c with _ | _ | _ | _ <;> simp [cm]) (Nat.pow_le_pow_right (by omega) hi))]
    simp; omega

theorem split4 (a : Nat) (ha : a < 2 ^ 32) :
    a = (a &&& hm 0) ^^^ (a &&& hm 1) ^^^ (a &&& hm 2) ^^^ (a &&& hm 3) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, testBit_hm 0 (by omega), testBit_hm 1 (by omega),
    testBit_hm 2 (by omega), testBit_hm 3 (by omega)]
  by_cases hi : i < 32
  · have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hi]

theorem mul_hm_lt (a b r s : Nat) : (a &&& hm r) * (b &&& hm s) < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (and_hm_lt r a) (and_hm_lt s b)) (by decide)

/-- **`clmul32` is `clN`**, on words below `2^32`. -/
theorem toNat_clmul32 (a b : UInt64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (clmul32 a b).toNat = clN 32 a.toNat b.toNat := by
  rw [split4 a.toNat ha, split4 b.toNat hb]
  simp only [clN_xor_left, clN_xor_right]
  apply Nat.eq_of_testBit_eq; intro i
  have hz (r s : Nat) (hi : ¬ i < 64) : ((a.toNat &&& hm r) * (b.toNat &&& hm s)).testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mul_hm_lt _ _ r s) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmod (r s : Nat) : (a.toNat &&& hm r) * (b.toNat &&& hm s) % 2 ^ 64 = (a.toNat &&& hm r) * (b.toNat &&& hm s) :=
    Nat.mod_eq_of_lt (mul_hm_lt _ _ r s)
  simp only [clmul32, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_mul,
    show (0x11111111 : UInt64).toNat = hm 0 from rfl, show (0x22222222 : UInt64).toNat = hm 1 from rfl,
    show (0x44444444 : UInt64).toNat = hm 2 from rfl, show (0x88888888 : UInt64).toNat = hm 3 from rfl,
    show (0x1111111111111111 : UInt64).toNat = cm 0 from rfl, show (0x2222222222222222 : UInt64).toNat = cm 1 from rfl,
    show (0x4444444444444444 : UInt64).toNat = cm 2 from rfl, show (0x8888888888888888 : UInt64).toNat = cm 3 from rfl,
    hmod, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_cm 0 (by omega), testBit_cm 1 (by omega),
    testBit_cm 2 (by omega), testBit_cm 3 (by omega),
    clN_hole _ _ _ _ (by omega : (0 : Nat) < 4) (by omega : (0 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (0 : Nat) < 4) (by omega : (1 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (0 : Nat) < 4) (by omega : (2 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (0 : Nat) < 4) (by omega : (3 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (1 : Nat) < 4) (by omega : (0 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (1 : Nat) < 4) (by omega : (1 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (1 : Nat) < 4) (by omega : (2 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (1 : Nat) < 4) (by omega : (3 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (2 : Nat) < 4) (by omega : (0 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (2 : Nat) < 4) (by omega : (1 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (2 : Nat) < 4) (by omega : (2 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (2 : Nat) < 4) (by omega : (3 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (3 : Nat) < 4) (by omega : (0 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (3 : Nat) < 4) (by omega : (1 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (3 : Nat) < 4) (by omega : (2 : Nat) < 4),
    clN_hole _ _ _ _ (by omega : (3 : Nat) < 4) (by omega : (3 : Nat) < 4)]
  by_cases hi : i < 64
  · have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, hi] <;> simp only [Bool.bne_assoc, bne_comm, bne_left_comm']
  · simp [hi, hz _ _ hi]

theorem toNat_wide (h l : UInt64) : (wide h l).toNat = h.toNat <<< 64 ||| l.toNat := by
  rw [wide, BitVec.toNat_append, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]

/-- **`clmul64` is the statement's carry-less product**, on 128-bit vectors. -/
theorem wide_clmul64 (x y : UInt64) :
    wide (clmul64 x y).1 (clmul64 x y).2 = clmulWide 64 x.toBitVec (wide 0 y) 0 := by
  have hy : (wide 0 y).toNat = y.toNat := by rw [toNat_wide]; simp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_clmulWide 64 _ _ 0 (by rw [hy]; exact UInt64.toNat_lt y) (Nat.le_refl _), hy,
    show (0 : BitVec 128).toNat = 0 from rfl, Nat.zero_xor, UInt64.toNat_toBitVec, toNat_wide]
  -- The halves.
  have hlo (z : UInt64) : (z &&& 0xffffffff).toNat = z.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hhi (z : UInt64) : (z >>> 32).toNat = z.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hsplit (z : Nat) : z = z / 2 ^ 32 * 2 ^ 32 ^^^ z % 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, testBit_mul_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i ≥ 32
    · simp [h, show ¬ i < 32 by omega, Nat.sub_add_cancel h]
    · simp [h, show i < 32 by omega]
  have hdiv (z : UInt64) : z.toNat / 2 ^ 32 < 2 ^ 32 := by have := UInt64.toNat_lt z; omega
  have hmod (z : Nat) : z % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have hxl : (x &&& 0xffffffff).toNat < 2 ^ 32 := by rw [hlo]; exact hmod _
  have hyl : (y &&& 0xffffffff).toNat < 2 ^ 32 := by rw [hlo]; exact hmod _
  have hxh : (x >>> 32).toNat < 2 ^ 32 := by rw [hhi]; exact hdiv x
  have hyh : (y >>> 32).toNat < 2 ^ 32 := by rw [hhi]; exact hdiv y
  have hxm : ((x &&& (0xffffffff : UInt64)) ^^^ (x >>> 32)).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hxl hxh
  have hym : ((y &&& (0xffffffff : UInt64)) ^^^ (y >>> 32)).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hyl hyh
  -- The four products of the halves, from `clN 64`.
  have e64 : clN 64 x.toNat y.toNat =
      clN 32 (x.toNat % 2 ^ 32) (y.toNat % 2 ^ 32) ^^^
        (clN 32 (x.toNat % 2 ^ 32) (y.toNat / 2 ^ 32) ^^^ clN 32 (x.toNat / 2 ^ 32) (y.toNat % 2 ^ 32)) * 2 ^ 32 ^^^
        clN 32 (x.toNat / 2 ^ 32) (y.toNat / 2 ^ 32) * 2 ^ 32 * 2 ^ 32 := by
    rw [show clN 64 x.toNat y.toNat = clN 64 (x.toNat / 2 ^ 32 * 2 ^ 32 ^^^ x.toNat % 2 ^ 32)
      (y.toNat / 2 ^ 32 * 2 ^ 32 ^^^ y.toNat % 2 ^ 32) by rw [← hsplit, ← hsplit]]
    rw [clN_xor_left, clN_xor_right, clN_xor_right, show (64 : Nat) = 32 + 32 from rfl, clN_mul_pow_left,
      clN_mul_pow_left, clN_mul_pow_right, clN_mul_pow_right, clN_of_lt _ _ (hmod _),
      clN_of_lt _ _ (hmod _), xor_mul_pow]
    simp only [Nat.xor_assoc, Nat.xor_comm]
  have ll := toNat_clmul32 _ _ hxl hyl
  have hh := toNat_clmul32 _ _ hxh hyh
  have mm := toNat_clmul32 _ _ hxm hym
  rw [hlo, hlo] at ll
  rw [hhi, hhi] at hh
  rw [UInt64.toNat_xor, UInt64.toNat_xor, hlo, hlo, hhi, hhi, clN_xor_left, clN_xor_right, clN_xor_right] at mm
  rw [e64]
  simp only [clmul64]
  generalize clmul32 (x &&& (0xffffffff : UInt64)) (y &&& (0xffffffff : UInt64)) = L at ll ⊢
  generalize clmul32 (x >>> (32 : UInt64)) (y >>> (32 : UInt64)) = H at hh ⊢
  generalize clmul32 ((x &&& (0xffffffff : UInt64)) ^^^ x >>> (32 : UInt64))
    ((y &&& (0xffffffff : UInt64)) ^^^ y >>> (32 : UInt64)) = P at mm ⊢
  -- The middle product, Karatsuba's: the sum's product less the other two.
  have hM : (P ^^^ L ^^^ H).toNat =
      clN 32 (x.toNat % 2 ^ 32) (y.toNat / 2 ^ 32) ^^^ clN 32 (x.toNat / 2 ^ 32) (y.toNat % 2 ^ 32) := by
    rw [UInt64.toNat_xor, UInt64.toNat_xor, mm, ll, hh]
    simp only [Nat.xor_assoc, xor_left_comm', Nat.xor_comm, xor_cancel_left', Nat.xor_self, Nat.zero_xor]
  have bL := UInt64.toNat_lt L
  have bH := UInt64.toNat_lt H
  have bM := UInt64.toNat_lt (P ^^^ L ^^^ H)
  rw [ll] at bL
  rw [hh] at bH
  rw [hM] at bM
  generalize P ^^^ L ^^^ H = M at hM bM ⊢
  simp only [UInt64.toNat_xor, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, ll, hh, hM,
    show (32 : UInt64).toNat % 64 = 32 from rfl]
  generalize clN 32 (x.toNat % 2 ^ 32) (y.toNat % 2 ^ 32) = a at bL ⊢
  generalize clN 32 (x.toNat / 2 ^ 32) (y.toNat / 2 ^ 32) = c at bH ⊢
  generalize clN 32 (x.toNat % 2 ^ 32) (y.toNat / 2 ^ 32) ^^^ clN 32 (x.toNat / 2 ^ 32) (y.toNat % 2 ^ 32) = b
    at bM ⊢
  have z (v : Nat) (hv : v < 2 ^ 64) (j : Nat) (hj : j ≥ 64) : v.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hj))
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, testBit_mul_pow]
  by_cases h64 : i ≥ 64
  · simp [h64, z a bL i h64, show i ≥ 32 by omega, show i - 32 ≥ 32 by omega, show i - 32 - 32 = i - 64 by omega,
      show ¬ i < 64 by omega, show 32 + (i - 64) = i - 32 by omega, Bool.xor_comm]
  · by_cases h32 : i ≥ 32
    · simp [h64, h32, show i < 64 by omega, show ¬ i - 32 ≥ 32 by omega]
    · simp [h64, h32, show i < 64 by omega]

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
