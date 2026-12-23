module

public import Spec.Evm.Run
public import Base.Keccak.Chain
public import Common.Lanes

/-!
# Words and bytes

What the contract's 256-bit words are in the verifier's terms (`Spec.Evm.Run`, `Spec.Membership.Transcript`):

* big-endian numbers and bytes (`beNat_append`, `beNat_beBytes`, `beBytes_beNat`, `beBytes_add`);
* an element's word `ofE x` is its 24 bytes as a number (`elementBytes_eq`), its 32 bytes the chain's word
  of `x` (`wordBytes_ofE`), and 24 bytes read as a number are the word of the element they encode
  (`ofE_elementOfBytes`);
* the contract's operations on words are `E`'s: `XOR` is the sum (`toE_xor`), the shifts and masks of
  the Frobenius code are `E.frobenius` (`frobWord_ofE`), the low 192 bits of a digest's word are the element
  of its last 24 bytes (`toE_low`);
* a root's two scalars (`rootHalves`) are its first 16 bytes and its last 24 as numbers, and give the root
  back (`halvesRoot_rootHalves`).
-/

@[expose] public section

namespace Membership.Contract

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

/-- **The word of 24 bytes** is the word of the element they encode. -/
theorem ofE_elementOfBytes {l : Bytes} (h : l.length = 24) : ofE (elementOfBytes l) = beNat l := by
  have e := Base.Keccak.elementBytes_elementOfBytes h
  rw [elementBytes_eq] at e
  have := congrArg beNat e
  rwa [beNat_beBytes, Nat.mod_eq_of_lt (by have := ofE_lt (elementOfBytes l); omega)] at this

theorem toE_beNat {l : Bytes} (h : l.length = 24) : toE (beNat l) = elementOfBytes l := by
  rw [← ofE_elementOfBytes h, toE_ofE]

/-- **An element's 32-byte word** is the chain's word of it: eight zero bytes, then its 24 bytes. -/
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

/-! ## The operations -/

theorem toNat_toUInt64_mod (n : Nat) : (n % 2 ^ 64).toUInt64.toNat = n % 2 ^ 64 := by
  simp [Nat.toUInt64]

/-- A word below `2^192` is its element's. -/
theorem ofE_toE {w : Nat} (h : w < 2 ^ 192) : ofE (toE w) = w := by
  show (w % 2 ^ 64).toUInt64.toNat + 2 ^ 64 * (w / 2 ^ 64 % 2 ^ 64).toUInt64.toNat +
    2 ^ 128 * (w / 2 ^ 128 % 2 ^ 64).toUInt64.toNat = w
  rw [toNat_toUInt64_mod, toNat_toUInt64_mod, toNat_toUInt64_mod]
  omega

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

end Membership.Contract

end
