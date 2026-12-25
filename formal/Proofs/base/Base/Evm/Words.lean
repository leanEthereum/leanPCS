module

public import LeanPcs.Protocol.KeccakHash
public import Spec.Evm.Run
public import Spec.Pi1.Transcript
public import Spec.Membership.Transcript
public import Base.Keccak.Bytes
public import LeanPcs.Protocol.Rpm.Lanes

/-!
# Words and bytes

What a contract's 256-bit words are in the verifiers' terms (`Spec.Evm.Run`):

* big-endian numbers and bytes (`beNat_append`, `beNat_beBytes`, `beBytes_beNat`, `beBytes_add`);
* an element's word `ofE x` is its 24 bytes as a number (`elementBytes_eq`), its 32 bytes eight zeros then them
  (`wordBytes_ofE`); 24 bytes read as a number are the word of the element they encode (`ofE_elementOfBytes`);
* the contract's operations on words are `E`'s: `XOR` is the sum (`toE_xor`), the Frobenius code is
  `E.frobenius` (`frobWord_ofE`), the limb shifts are `Limbs::shifted` (`toE_ofE_shift64`, `toE_ofE_shift128`), the
  low 192 bits of a digest's word are the element of its last 24 bytes (`toE_low`);
* Keccak-256's digest is its sponge's first 32 rate bytes (`digestBytes_keccak256`), SHAKE256-320's its first 40
  (`digestBytes_shake256_320`), whose last 32 are a SHAKE256-320 node's word (`toWord_shake`); a claim's packed root
  tail (`wordBytes_tail`), calldata reads (`bytesAt_eq`, `toE_calldata8`);
* membership's root halves (`Spec.Membership.rootHalves`) are a root's first 16 bytes and its last 24 as numbers, and
  give the root back (`ofE_rootHalves_fst`, `toE_calldata16`, `halvesRoot_rootHalves`);
* π1's and π2's transcript decoders read the number their bytes make (`scalarOfBytes_eq`, `challengeOf_eq`).
-/

@[expose] public section

namespace Base.Evm

open Spec Spec.Evm Spec.Field LeanPcs.Protocol
open Spec.Membership (rootHalves halvesRoot)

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

/-- Bytes `l` read big-endian are below `256 ^ l.length`. -/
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

/-- `beBytes w n` has `w` bytes. -/
@[simp] theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by simp [beBytes]

theorem toNat_toUInt8_mod (n : Nat) : (n % 256).toUInt8.toNat = n % 256 := by
  simp [Nat.toUInt8]

/-- Writing `n` on `w` bytes and reading them back gives `n % 256 ^ w`. -/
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

/-- Writing the number of `w` bytes on `w` bytes gives the bytes back. -/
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
theorem wordBytes_reverse (w : UInt64) : (Keccak.wordBytes w).reverse = beBytes 8 w.toNat := by
  rw [Keccak.wordBytes, ← List.map_reverse, beBytes]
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
  simp only [elementBytes, Spec.LeanPcs.elementBytes, E.toBytes, K.toBytes, E.limb, List.reverse_append,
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

/-- An element's word is `0` exactly when the element is `0`. -/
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
  rw [Nat.or_assoc, Nat.or_comm (c.toNat * 2 ^ 64), LeanPcs.Protocol.Rpm.or_mul_two_pow _ ha, Nat.or_comm,
    LeanPcs.Protocol.Rpm.or_mul_two_pow _ (by omega)]
  ring

/-! ## Calldata, digests and roots -/

/-- A read within the data is `drop o` then `take len`. -/
theorem bytesAt_eq {d : Bytes} {o len : Nat} (h : o + len ≤ d.length) : bytesAt d o len = (d.drop o).take len := by
  simp only [bytesAt, show len - (d.length - o) = 0 by omega, List.replicate_zero, List.append_nil]

/-- The word of 32 bytes read as a number has those bytes. -/
theorem wordBytes_beNat {b : Bytes} (h : b.length = 32) : wordBytes (beNat b) = b := beBytes_beNat h

/-- Bytes read as `0` exactly when they are all zero. -/
theorem beNat_eq_zero_iff (l : Bytes) : beNat l = 0 ↔ l.all (· == 0) = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [beNat_cons, List.all_cons, Bool.and_eq_true, ← ih, beq_iff_eq]
    have hp : 0 < 256 ^ l.length := by positivity
    constructor
    · intro h
      have h1 : b.toNat * 256 ^ l.length = 0 := by omega
      refine ⟨?_, by omega⟩
      rcases Nat.mul_eq_zero.mp h1 with h1 | h1
      · exact UInt8.toNat_inj.mp h1
      · omega
    · rintro ⟨rfl, h⟩
      simp [h]

/-- A Keccak state has 136 rate bytes. -/
@[simp] theorem length_rateBytes (s : Spec.Keccak.KeccakState) : (rateBytes s).length = 136 := by
  simp [rateBytes, List.length_flatMap, Keccak.wordBytes]

/-- **Keccak-256's digest** is its state's rate's first 32 bytes. -/
theorem digestBytes_keccak256 (data : Bytes) :
    Keccak.digestBytes (Id.run (Keccak.keccak256With keccakPerm data)) =
      (rateBytes (Id.run (keccakStateWith keccakPerm data))).take 32 := by
  suffices h : ∀ S : Spec.Keccak.KeccakState,
      Keccak.digestBytes #v[Spec.Keccak.F1600.lane S 0, Spec.Keccak.F1600.lane S 1,
        Spec.Keccak.F1600.lane S 2, Spec.Keccak.F1600.lane S 3] = (rateBytes S).take 32 from
    h (Id.run (Keccak.absorbWith keccakPerm (data.length / Keccak.rate) (Vector.replicate 25 0) data))
  intro S
  simp [rateBytes, Keccak.digestBytes, List.range_succ, Keccak.wordBytes]

/-- **SHAKE256-320's digest** is its state's rate's first 40 bytes. -/
theorem digestBytes_shake256_320 (data : Bytes) :
    Spec.LeanPcs.digestBytes (Id.run (Spec.LeanPcs.shake256_320With keccakPerm data)) =
      (rateBytes (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm data))).take 40 := by
  suffices h : ∀ S : Spec.Keccak.KeccakState,
      Spec.LeanPcs.digestBytes #v[Spec.Keccak.F1600.lane S 0, Spec.Keccak.F1600.lane S 1,
        Spec.Keccak.F1600.lane S 2, Spec.Keccak.F1600.lane S 3, Spec.Keccak.F1600.lane S 4] =
        (rateBytes S).take 40 from h _
  intro S
  simp [rateBytes, Spec.LeanPcs.digestBytes, List.range_succ, Keccak.wordBytes]

/-- A SHAKE256-320 hash's 40 bytes, its digest's (`Value.state`). -/
theorem state_shake (S : Spec.Keccak.KeccakState) : (Value.shake S).state = (rateBytes S).take 40 := rfl

/-- **A SHAKE256-320 hash's word** is its 40 bytes' last 32. -/
theorem toWord_shake (S : Spec.Keccak.KeccakState) :
    (Value.shake S).toWord = beNat ((Value.shake S).state.drop 8) := by
  simp only [Value.toWord, Value.state, List.drop_take]

/-- A 32-byte word: its first 8 bytes, then its last 24. -/
theorem beNat_split32 {b : Bytes} (h : b.length = 32) : beNat b = beNat (b.take 8) * 2 ^ 192 + beNat (b.drop 8) := by
  have hl : (b.drop 8).length = 24 := by simp [h]
  conv_lhs => rw [← List.take_append_drop 8 b]
  rw [beNat_append, hl]
  norm_num

theorem beNat_drop_lt {b : Bytes} (h : b.length = 32) : beNat (b.drop 8) < 2 ^ 192 := by
  have := beNat_lt (b.drop 8)
  rw [List.length_drop, h] at this
  norm_num at this ⊢
  omega

/-- The low 192 bits of a 32-byte word are its last 24 bytes' element. -/
theorem toE_low {b : Bytes} (h : b.length = 32) : toE (beNat b &&& (2 ^ 192 - 1)) = elementOfBytes (b.drop 8) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, beNat_split32 h, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (beNat_drop_lt h),
    toE_beNat (by simp [h])]

/-- **A claim's packed root tail**: the word of a 32-byte word's top 8 bytes `OR` an element's word. -/
theorem wordBytes_tail {b : Bytes} (h : b.length = 32) (x : E) :
    wordBytes ((beNat b >>> 192 <<< 192) ||| ofE x) = b.take 8 ++ elementBytes x := by
  have hx := ofE_lt x
  have hs : beNat b >>> 192 = beNat (b.take 8) := by
    rw [Nat.shiftRight_eq_div_pow, beNat_split32 h]
    have := beNat_drop_lt h
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]
  have h8 : beNat (b.take 8) < 256 ^ 8 := by
    have := beNat_lt (b.take 8)
    rwa [List.length_take, h, show min 8 32 = 8 from rfl] at this
  rw [hs, Nat.shiftLeft_eq, Nat.or_comm, LeanPcs.Protocol.Rpm.or_mul_two_pow _ hx, wordBytes,
    show (32 : Nat) = 8 + 24 from rfl, beBytes_add, elementBytes_eq, ← beBytes_mod 24,
    show (256 : Nat) ^ 24 = 2 ^ 192 by norm_num, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add,
    beBytes_beNat (by simp [h])]

/-- `root_halves`' first scalar is the root's first 16 bytes as a number. -/
theorem ofE_rootHalves_fst {r : Bytes} (h : 16 ≤ r.length) : ofE (rootHalves r).1 = beNat (r.take 16) := by
  have h1 := beNat_lt ((r.drop 8).take 8)
  have h2 := beNat_lt (r.take 8)
  rw [List.length_take, List.length_drop, show min 8 (r.length - 8) = 8 by omega] at h1
  rw [List.length_take, show min 8 r.length = 8 by omega] at h2
  have e : r.take 16 = r.take 8 ++ (r.drop 8).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add]
  rw [e, beNat_append, List.length_take, List.length_drop, show min 8 (r.length - 8) = 8 by omega]
  simp only [rootHalves, ofE, K.ofBits]
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show beNat ((r.drop 8).take 8) < 2 ^ 64 by norm_num at h1 ⊢; omega),
    Nat.mod_eq_of_lt (show beNat (r.take 8) < 2 ^ 64 by norm_num at h2 ⊢; omega)]
  show _ + _ + 2 ^ 128 * (0 : UInt64).toNat = _
  simp only [UInt64.toNat_zero]
  omega

/-- Eight bytes read as a number fit a lane of `K`: `K.ofBits` keeps the number. -/
theorem lane_ofBits {b : Bytes} (h : b.length = 8) : (K.ofBits (beNat b)).lane.toNat = beNat b := by
  have := beNat_lt b
  rw [h] at this
  simp only [K.ofBits, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by norm_num at this ⊢; omega)

/-- **`halves_root` inverts `root_halves`.** -/
theorem halvesRoot_rootHalves {r : Bytes} (h : r.length = 40) : halvesRoot (rootHalves r) = some r := by
  have h1 : ((r.drop 8).take 8).length = 8 := by simp [h]
  have h2 : (r.take 8).length = 8 := by simp [h]
  have h3 : ((r.drop 16).take 24).length = 24 := by simp [h]
  simp only [halvesRoot, rootHalves, ↓reduceIte, lane_ofBits h1, lane_ofBits h2, beBytes_beNat h1,
    beBytes_beNat h2, Base.Keccak.elementBytes_elementOfBytes h3]
  congr 1
  conv_rhs => rw [← List.take_append_drop 8 r, ← List.take_append_drop 8 (r.drop 8)]
  rw [List.drop_drop, List.take_of_length_le (l := r.drop (8 + 8)) (by simp [h]), List.append_assoc]

/-- A 40-byte root's digest gives it back. -/
theorem digestBytes_digestOfBytes {r : Bytes} (h : r.length = 40) :
    Spec.LeanPcs.digestBytes (Spec.LeanPcs.digestOfBytes r) = r := by
  have := LeanPcs.Protocol.Rpm.lanesBytes_ofFn_leLane r 5 (by rw [h])
  rw [Spec.LeanPcs.digestBytes, Spec.LeanPcs.digestOfBytes, Vector.toList_ofFn]
  exact this

/-- **Calldata of 8 bytes** read as a word is a statement word. -/
theorem toE_calldata8 {b : Bytes} (h : b.length = 8) : toE (beNat b % wordModulus) = ofK (wordOfBytes b) := by
  have hb := beNat_lt b
  rw [h] at hb
  have h64 : beNat b < 2 ^ 64 := by norm_num at hb ⊢; omega
  simp only [toE, wordModulus, Nat.mod_eq_of_lt (show beNat b < 2 ^ 256 by omega), Nat.mod_eq_of_lt h64,
    Nat.div_eq_of_lt h64, Nat.div_eq_of_lt (show beNat b < 2 ^ 128 by omega), Nat.zero_mod, wordOfBytes, ofK,
    K.ofBits]
  rfl

/-- **Calldata of 24 bytes** read as a word is the element they encode. -/
theorem toE_calldata24 {b : Bytes} (h : b.length = 24) : toE (beNat b % wordModulus) = elementOfBytes b := by
  have hb := beNat_lt b
  rw [h] at hb
  rw [wordModulus, Nat.mod_eq_of_lt (by norm_num at hb ⊢; omega), toE_beNat h]

/-- **Calldata of 16 bytes** read as a word is the first scalar of the root they start. -/
theorem toE_calldata16 {r : Bytes} (h : r.length = 40) :
    toE (beNat (r.take 16) % wordModulus) = (rootHalves r).1 := by
  rw [← ofE_rootHalves_fst (by omega), wordModulus, Nat.mod_eq_of_lt (by have := ofE_lt (rootHalves r).1; omega),
    toE_ofE]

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

theorem beWord_step (acc : UInt64) (b : UInt8) (h : acc.toNat < 2 ^ 56) :
    ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
  have hb := b.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  rw [show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.or_comm, LeanPcs.Protocol.Rpm.or_mul_two_pow _ (by omega)]
  ring

theorem beWord_foldl (l : Bytes) : ∀ (acc : UInt64) (k : Nat), acc.toNat < 256 ^ k → k + l.length ≤ 8 →
    (l.foldl (fun (acc : UInt64) (b : UInt8) ↦ (acc <<< 8) ||| b.toUInt64) acc).toNat =
      acc.toNat * 256 ^ l.length + beNat l := by
  induction l with
  | nil => intro acc _ _ _; simp
  | cons b l ih =>
    intro acc k hacc hk
    have hb := b.toNat_lt
    simp only [List.length_cons] at hk
    have hk7 : 256 ^ k ≤ 2 ^ 56 := by
      calc 256 ^ k ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ 56 := by norm_num
    have h1 : acc.toNat < 2 ^ 56 := by omega
    have hstep := beWord_step acc b h1
    rw [List.foldl_cons, ih _ (k + 1) (by rw [hstep, pow_succ]; nlinarith) (by omega), hstep, beNat_cons,
      List.length_cons, pow_succ]
    ring

theorem beWord_toNat (l : Bytes) (h : l.length ≤ 8) : (Pi1.beWord l).toNat = beNat l := by
  have := beWord_foldl l 0 0 (by simp) (by omega)
  simpa [Pi1.beWord] using this

theorem beNat_three {l : Bytes} (h : l.length = 24) :
    beNat l = beNat (l.take 8) * 2 ^ 128 + beNat ((l.drop 8).take 8) * 2 ^ 64 + beNat (l.drop 16) := by
  have e1 : l.take 8 ++ ((l.drop 8).take 8 ++ l.drop 16) = l := by
    conv_rhs => rw [← List.take_append_drop 8 l, ← List.take_append_drop 8 (l.drop 8)]
    rw [List.drop_drop]
  have l1 : ((l.drop 8).take 8 ++ l.drop 16).length = 16 := by simp [h]
  have l2 : (l.drop 16).length = 8 := by simp [h]
  conv_lhs => rw [← e1]
  rw [beNat_append, l1, beNat_append, l2]
  ring

/-- Eight bytes read as a number are below `2^64`. -/
theorem beNat_lt8 {l : Bytes} (h : l.length = 8) : beNat l < 2 ^ 64 := by
  have := beNat_lt l
  rw [h] at this
  norm_num at this ⊢
  omega

/-- **A 24-byte scalar** reads the number its bytes make (`next_scalar`). -/
theorem scalarOfBytes_eq {l : Bytes} (h : l.length = 24) : Pi1.scalarOfBytes l = toE (beNat l) := by
  have ha : (l.take 8).length = 8 := by simp [h]
  have hb : ((l.drop 8).take 8).length = 8 := by simp [h]
  have hc : (l.drop 16).length = 8 := by simp [h]
  have hc' : (l.drop 16).take 8 = l.drop 16 := List.take_of_length_le (by omega)
  have e := beNat_three h
  have ba := beNat_lt8 ha
  have bb := beNat_lt8 hb
  have bc := beNat_lt8 hc
  unfold Pi1.scalarOfBytes Pi1.eNew toE
  rw [hc', e]
  congr 1 <;> congr 1 <;> apply UInt64.toNat_inj.mp
  · rw [beWord_toNat _ (by omega), toNat_toUInt64_mod]; omega
  · rw [beWord_toNat _ (by omega), toNat_toUInt64_mod]; omega
  · rw [beWord_toNat _ (by omega), toNat_toUInt64_mod]; omega

/-- **A 24-byte scalar** is the element its bytes encode. -/
theorem scalarOfBytes_eq_elementOfBytes {l : Bytes} (h : l.length = 24) :
    Pi1.scalarOfBytes l = elementOfBytes l := by
  rw [scalarOfBytes_eq h, toE_beNat h]

/-- **A challenge** (`challenge_of`) is the low 192 bits of the word of its 40-byte state's bytes `8 .. 40`. -/
theorem challengeOf_eq {b : Bytes} (h : b.length = 40) :
    Pi1.challengeOf b = toE (beNat (b.drop 8) &&& (2 ^ 192 - 1)) := by
  rw [toE_low (by simp [h]), Pi1.challengeOf, show Pi1.stateBytes - 24 = 16 from rfl, List.drop_drop,
    List.take_of_length_le (by simp [h]), scalarOfBytes_eq_elementOfBytes (by simp [h])]

end Base.Evm

end
