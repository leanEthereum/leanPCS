-- The big-endian, element and operation lemmas (`beNat_*`, `beBytes_*`, `elementBytes_eq`, `wordBytes_ofE`,
-- `ofE_toE`, `toE_xor`, `frobWord_ofE`) are WP-M4's (formal/Proofs/membership/Membership/Contract/Words.lean,
-- branch lean-v2-m4), made generic here.
module

public import Spec.Evm.Run
public import Spec.Pi1.Transcript
public import Common.Lanes
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Words and bytes

What a contract's 256-bit words are in the verifiers' terms (`Spec.Evm.Run`):

* big-endian numbers and bytes (`beNat_append`, `beNat_beBytes`, `beBytes_beNat`, `beBytes_add`);
* an element's word `ofE x` is its 24 bytes as a number (`elementBytes_eq`), its 32 bytes eight zeros then them
  (`wordBytes_ofE`); a word below `2^192` is its element's (`ofE_toE`);
* the contract's operations on words are `E`'s: `XOR` is the sum (`toE_xor`), the Frobenius code is `E.frobenius`
  (`frobWord_ofE`);
* the transcript's decoders (`Spec.Pi1.scalarOfBytes`, `rootHeadOfBytes`, `challengeOf`, an integer) read the number
  their bytes make (`scalarOfBytes_eq`, `rootHeadOfBytes_eq`, `ofK_beK_eq`, `challengeOf_eq`), and Keccak-256's digest
  is its sponge's first 32 rate bytes (`keccak256With_eq`).
-/

@[expose] public section

namespace Base.Evm

open Spec Spec.Evm LeanVM.Parameters LeanVM.Protocol

/-! ## Big-endian numbers -/

theorem beNat_foldl (acc : Nat) (l : Bytes) :
    l.foldl (fun acc b ↦ acc * 256 + b.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons b l ih =>
    simp only [List.foldl_cons, beNat, Nat.zero_mul, Nat.zero_add, List.length_cons] at ih ⊢
    rw [ih, ih (b.toNat)]
    ring

theorem beNat_cons (b : UInt8) (l : Bytes) : beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
  simp only [beNat, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact beNat_foldl _ _

theorem beNat_append (a b : Bytes) : beNat (a ++ b) = beNat a * 256 ^ b.length + beNat b := by
  simp only [beNat, List.foldl_append]
  exact beNat_foldl _ _

@[simp] theorem beNat_nil : beNat [] = 0 := rfl

theorem beNat_lt (l : Bytes) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [beNat_cons, List.length_cons, pow_succ]
    have := b.toNat_lt
    nlinarith

theorem beBytes_succ (w n : Nat) :
    beBytes (w + 1) n = (n / 256 ^ w % 256).toUInt8 :: beBytes w n := by
  simp [beBytes, List.range_succ]

@[simp] theorem beBytes_zero (n : Nat) : beBytes 0 n = [] := rfl

@[simp] theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by simp [beBytes]

theorem toNat_toUInt8_mod (n : Nat) : (n % 256).toUInt8.toNat = n % 256 := by
  simp [Nat.toUInt8]

theorem beNat_beBytes (w n : Nat) : beNat (beBytes w n) = n % 256 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [beBytes_succ, beNat_cons, ih, length_beBytes, toNat_toUInt8_mod, pow_succ, Nat.mod_mul,
      Nat.mul_comm (256 ^ w)]
    ring

theorem beBytes_mod (w n : Nat) : beBytes w (n % 256 ^ w) = beBytes w n := by
  simp only [beBytes]
  apply List.map_congr_left
  intro i hi
  have hi : i < w := by simpa using hi
  congr 1
  obtain ⟨d, rfl⟩ : ∃ d, w = i + 1 + d := ⟨w - (i + 1), by omega⟩
  rw [pow_add, pow_add, Nat.mul_assoc, Nat.mod_mul_right_div_self, pow_one,
    Nat.mod_mul_right_mod]

theorem beBytes_add (a b n : Nat) : beBytes (a + b) n = beBytes a (n / 256 ^ b) ++ beBytes b n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, beBytes_succ, beBytes_succ, ih, Nat.div_div_eq_div_mul,
      ← pow_add, Nat.add_comm b a]
    rfl

theorem beBytes_beNat {l : Bytes} {w : Nat} (h : l.length = w) : beBytes w (beNat l) = l := by
  subst h
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hr := beNat_lt l
    have hp : 0 < 256 ^ l.length := by positivity
    have e : b.toNat * 256 ^ l.length + beNat l = beNat l + 256 ^ l.length * b.toNat := by ring
    have h1 : (beNat l + 256 ^ l.length * b.toNat) / 256 ^ l.length % 256 = b.toNat := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt b.toNat_lt]
    have h2 : beBytes l.length (beNat l + 256 ^ l.length * b.toNat) = l := by
      rw [← beBytes_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ih]
    rw [List.length_cons, beBytes_succ, beNat_cons, e, h1, h2]
    simp

/-- The number of a split list: its first part on top. -/
theorem beNat_split (l : Bytes) (n : Nat) :
    beNat l = beNat (l.take n) * 256 ^ (l.length - n) + beNat (l.drop n) := by
  conv_lhs => rw [← List.take_append_drop n l]
  rw [beNat_append, List.length_drop]

/-! ## An element's word -/

theorem wordBytes_byte (w : UInt64) (k : Nat) (hk : k < 8) :
    (w >>> (8 * k).toUInt64).toUInt8 = (w.toNat / 256 ^ k % 256).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64, Nat.shiftRight_eq_div_pow,
    toNat_toUInt8_mod]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * k < 64),
    pow_mul]
  norm_num

/-- A lane's little-endian bytes, reversed, are its big-endian bytes. -/
theorem wordBytes_reverse (w : UInt64) : (KeccakHash.wordBytes w).reverse = beBytes 8 w.toNat := by
  rw [KeccakHash.wordBytes, ← List.map_reverse, beBytes]
  apply List.map_congr_left
  intro k hk
  exact wordBytes_byte w k (by simpa using hk)

theorem ofE_eq (x : E) : ofE x = x.c0.lane.toNat + 2 ^ 64 * x.c1.lane.toNat + 2 ^ 128 * x.c2.lane.toNat := rfl

/-- **An element's 24 bytes are its word's**, big-endian. -/
theorem elementBytes_eq (x : E) : elementBytes x = beBytes 24 (ofE x) := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  rw [show (24 : Nat) = 8 + 16 from rfl, beBytes_add, show (16 : Nat) = 8 + 8 from rfl, beBytes_add,
    ← beBytes_mod 8 (ofE _ / 256 ^ (8 + 8)), ← beBytes_mod 8 (ofE _ / 256 ^ 8), ← beBytes_mod 8 (ofE _)]
  simp only [elementBytes, LeanPcs.elementBytes, E.toBytes, K.toBytes, E.limb, List.reverse_append,
    wordBytes_reverse, ofE_eq]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  congr 2 <;> congr 1 <;> norm_num <;> omega

/-- **An element's 32-byte word**: eight zero bytes, then its 24 bytes. -/
theorem wordBytes_ofE (x : E) : wordBytes (ofE x) = List.replicate 8 0 ++ elementBytes x := by
  rw [wordBytes, show (32 : Nat) = 8 + 24 from rfl, beBytes_add, elementBytes_eq,
    Nat.div_eq_of_lt (by have := ofE_lt x; norm_num; omega)]
  rfl

theorem ofE_injective : Function.Injective ofE := fun x y h ↦ by
  rw [← toE_ofE x, h, toE_ofE]

theorem ofE_zero_iff (x : E) : ofE x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← toE_ofE x, h]
    rfl
  · rintro rfl
    rfl

theorem toNat_toUInt64_mod (n : Nat) : (n % 2 ^ 64).toUInt64.toNat = n % 2 ^ 64 := by
  simp [Nat.toUInt64]

/-- A word below `2^192` is its element's. -/
theorem ofE_toE {w : Nat} (h : w < 2 ^ 192) : ofE (toE w) = w := by
  show (w % 2 ^ 64).toUInt64.toNat + 2 ^ 64 * (w / 2 ^ 64 % 2 ^ 64).toUInt64.toNat +
    2 ^ 128 * (w / 2 ^ 128 % 2 ^ 64).toUInt64.toNat = w
  rw [toNat_toUInt64_mod, toNat_toUInt64_mod, toNat_toUInt64_mod]
  omega

/-! ## The operations -/

/-- **`XOR` of words is the sum of elements.** -/
theorem toE_xor (a b : Nat) : toE (a ^^^ b) = toE a + toE b := by
  have key : ∀ i : Nat, ((a ^^^ b) / 2 ^ i % 2 ^ 64).toUInt64 =
      (a / 2 ^ i % 2 ^ 64).toUInt64 ^^^ (b / 2 ^ i % 2 ^ 64).toUInt64 := fun i ↦ by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_xor, toNat_toUInt64_mod, toNat_toUInt64_mod, toNat_toUInt64_mod,
      ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  have k0 := key 0
  simp only [pow_zero, Nat.div_one] at k0
  simp only [toE, k0, key 64, key 128]
  rfl

/-- `ofE` of a sum is the `XOR` of the words. -/
theorem ofE_add (x y : E) : ofE (x + y) = ofE x ^^^ ofE y := by
  have h : ofE x ^^^ ofE y < 2 ^ 192 := Nat.xor_lt_two_pow (ofE_lt x) (ofE_lt y)
  rw [← ofE_toE h, toE_xor, toE_ofE, toE_ofE]

/-- **The Frobenius code** is `E.frobenius` on an element's word. -/
theorem frobWord_ofE (x : E) : frobWord (ofE x) = ofE (E.frobenius x) := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  have hx : (b.toNat ^^^ c.toNat) < 2 ^ 64 := Nat.xor_lt_two_pow hb hc
  have hw : ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ = a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat := rfl
  have hi : ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ >>> 128 = c.toNat := by
    rw [hw, Nat.shiftRight_eq_div_pow]; omega
  have hm : (ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ >>> 64) &&& (2 ^ 64 - 1) = b.toNat := by
    rw [hw, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hl : ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ &&& (2 ^ 64 - 1) = a.toNat := by
    rw [hw, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hr : ofE (E.frobenius ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩) = a.toNat + 2 ^ 64 * c.toNat + 2 ^ 128 * (b.toNat ^^^ c.toNat) := by
    simp only [E.frobenius, ofE]
    rfl
  simp only [frobWord, hi, hm, hl, hr, wordModulus, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.lor_assoc, Nat.lor_comm (c.toNat * 2 ^ 64), LeanVM.RpmVcv.or_mul_two_pow _ ha, Nat.lor_comm,
    LeanVM.RpmVcv.or_mul_two_pow _ (by omega)]
  ring

/-- `x >> 64` of an element's word: the element `c₁ + c₂ y` (`Limbs::shifted`'s first). -/
theorem toE_ofE_shift64 (x : E) : toE (bitsWord (ofE x) 64 64) = ⟨x.c1, x.c2, 0⟩ := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  have hw : bitsWord (ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩) 64 64 = b.toNat + 2 ^ 64 * c.toNat := by
    simp only [bitsWord, show ¬ (64 < 64) from by omega, ite_false, ofE_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [hw, ← toE_ofE ⟨⟨b⟩, ⟨c⟩, 0⟩]
  congr 1

/-- `x >> 128` of an element's word: the element `c₂` (`Limbs::shifted`'s second). -/
theorem toE_ofE_shift128 (x : E) : toE (bitsWord (ofE x) 128 64) = ⟨x.c2, 0, 0⟩ := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  have hw : bitsWord (ofE ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩) 128 64 = c.toNat := by
    simp only [bitsWord, show ¬ (64 < 64) from by omega, ite_false, ofE_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [hw, ← toE_ofE ⟨⟨c⟩, 0, 0⟩]
  congr 1

/-! ## The transcript's decoders -/

theorem beWord_toNat (l : Bytes) (h : l.length ≤ 8) : (Pi1.beWord l).toNat = beNat l := by
  have key : ∀ (acc : UInt64) (l : Bytes), acc.toNat * 256 ^ l.length < 2 ^ 64 →
      (l.foldl (fun acc b ↦ (acc <<< 8) ||| b.toUInt64) acc).toNat = acc.toNat * 256 ^ l.length + beNat l := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons b l ih =>
      intro hacc
      simp only [List.foldl_cons, List.length_cons] at hacc ⊢
      have hb := b.toNat_lt
      have hpos : 0 < 256 ^ l.length := by positivity
      have h1 : acc.toNat * 256 < 2 ^ 64 := by
        have : acc.toNat * 256 ≤ acc.toNat * 256 ^ (l.length + 1) := by
          rw [pow_succ]; nlinarith
        omega
      have hstep : ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
        rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_toUInt8 ▸ (by simp : b.toUInt64.toNat = b.toNat)]
        rw [show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        rw [show acc.toNat * 2 ^ 8 = acc.toNat * 256 from by norm_num, Nat.lor_comm,
          show acc.toNat * 256 = acc.toNat * 2 ^ 8 from by norm_num, LeanVM.RpmVcv.or_mul_two_pow _ (by omega)]
        ring
      rw [ih _ (by rw [hstep]; rw [pow_succ] at hacc; nlinarith), hstep, beNat_cons]
      ring
  have := key 0 l (by simp)
  simpa [beNat] using this

theorem toNat_lt_of_length {l : Bytes} {n : Nat} (h : l.length ≤ n) : beNat l < 256 ^ n :=
  lt_of_lt_of_le (beNat_lt l) (Nat.pow_le_pow_right (by norm_num) h)

/-- **A 24-byte scalar** reads the number its bytes make (`next_scalar`). -/
theorem scalarOfBytes_eq {l : Bytes} (h : l.length = 24) : Pi1.scalarOfBytes l = toE (beNat l) := by
  have e := beNat_split l 8
  have e2 := beNat_split (l.drop 8) 8
  rw [List.drop_drop] at e2
  have h0 : (l.take 8).length = 8 := by simp [h]
  have h1 : ((l.drop 8).take 8).length = 8 := by simp [h]
  have h2 : (l.drop 16).length = 8 := by simp [h]
  have b0 := toNat_lt_of_length h0.le
  have b1 := toNat_lt_of_length h1.le
  have b2 := toNat_lt_of_length h2.le
  simp only [List.length_drop, h] at e e2
  simp only [Pi1.scalarOfBytes, Pi1.eNew, toE]
  rw [show l.drop 16 = (l.drop 16).take 8 from (List.take_of_length_le (by simp [h])).symm] at h2 b2 ⊢
  congr 1 <;> congr 1 <;> apply UInt64.toNat_inj.mp <;>
    simp only [beWord_toNat _ (by simp [h]), toNat_toUInt64_mod, List.drop_drop] <;> norm_num at e e2 ⊢ <;> omega

/-- **A root's first 16 bytes** read as the number they make (`next_root`'s first scalar). -/
theorem rootHeadOfBytes_eq {l : Bytes} (h : l.length = 16) : Pi1.rootHeadOfBytes l = toE (beNat l) := by
  have e := beNat_split l 8
  have h0 : (l.take 8).length = 8 := by simp [h]
  have h1 : (l.drop 8).length = 8 := by simp [h]
  have b0 := toNat_lt_of_length h0.le
  have b1 := toNat_lt_of_length h1.le
  simp only [List.length_drop, h] at e
  simp only [Pi1.rootHeadOfBytes, Pi1.eNew, toE]
  rw [show l.drop 8 = (l.drop 8).take 8 from (List.take_of_length_le (by simp [h])).symm] at b1 ⊢
  congr 1 <;> congr 1 <;> apply UInt64.toNat_inj.mp <;>
    simp only [beWord_toNat _ (by simp [h]), toNat_toUInt64_mod] <;> norm_num at e ⊢ <;> omega

end Base.Evm

end
