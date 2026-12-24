module

public import Spec.Pi1.Record
public import Common.Lanes

/-!
# π1's bytes

Big-endian numbers and words read back (`beBytes_beNat`, `wordBe_beWord`), a scalar's and a root's bytes
(`scalarBytes_scalarOfBytes`, `rootBytes_of_bytes`, `length_scalarBytes`), leanPCS's element bytes the transcript's
(`elementBytes_eq_scalarBytes`), the stream's reads at consecutive offsets joined (`bytesAt_add`), a digest's bytes
read back (`digestBytes_digestOfBytes`), and Keccak-256's digest as the rate's first 32 bytes (`rateBytes_take`,
`challengeOf_take`).
-/

@[expose] public section

namespace Pi1.Bytes

open Spec Spec.Pi1 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.RpmVcv

/-! ## Big-endian numbers -/

theorem beNat_append_singleton (b : Bytes) (x : UInt8) : beNat (b ++ [x]) = beNat b * 256 + x.toNat := by
  simp only [beNat, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem beBytes_zero (n : Nat) : beBytes n 0 = List.replicate n 0 := by
  unfold beBytes
  rw [List.eq_replicate_iff]
  simp

theorem beBytes_succ (n v : Nat) (x : UInt8) :
    beBytes (n + 1) (v * 256 + x.toNat) = beBytes n v ++ [x] := by
  have hx := x.toNat_lt
  unfold beBytes
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse, List.map_reverse,
    List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp, Nat.pow_succ]
    congr 2
    rw [Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  · simp only [List.map_cons, List.map_nil, Nat.pow_zero, Nat.div_one, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega

/-- **Big-endian bytes read back**: `n` bytes of a number of at most `n` bytes, zeros first. -/
theorem beBytes_beNat (b : Bytes) : ∀ n, b.length ≤ n → beBytes n (beNat b) = List.replicate (n - b.length) 0 ++ b := by
  induction b using List.reverseRecOn with
  | nil => intro n _; simp [beNat, beBytes_zero]
  | append_singleton b x ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [beNat_append_singleton, beBytes_succ, ih m (by simp at hn; omega)]
    simp

/-- `beNat b < 256 ^ b.length`. -/
theorem beNat_lt (b : Bytes) : beNat b < 256 ^ b.length := by
  induction b using List.reverseRecOn with
  | nil => simp [beNat]
  | append_singleton b x ih =>
    rw [beNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
    have := x.toNat_lt
    calc beNat b * 256 + x.toNat < beNat b * 256 + 256 := by omega
      _ = (beNat b + 1) * 256 := by ring
      _ ≤ 256 ^ b.length * 256 := Nat.mul_le_mul_right _ ih

/-! ## Big-endian words -/

theorem toNat_beStep (acc : UInt64) (x : UInt8) :
    (acc <<< 8 ||| x.toUInt64).toNat = (acc.toNat * 256 + x.toNat) % 2 ^ 64 := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [h8, Nat.shiftLeft_eq, Nat.or_comm]
  have hm : acc.toNat * 2 ^ 8 % 2 ^ 64 = (acc.toNat % 2 ^ 56) * 2 ^ 8 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 56 * 2 ^ 8 by norm_num, Nat.mul_mod_mul_right]
  rw [hm, or_mul_two_pow _ (by omega)]
  omega

theorem foldl_mod (l : Bytes) : ∀ v : Nat,
    l.foldl (fun a b ↦ a * 256 + b.toNat) (v % 2 ^ 64) % 2 ^ 64 =
      l.foldl (fun a b ↦ a * 256 + b.toNat) v % 2 ^ 64 := by
  induction l with
  | nil => intro v; simp only [List.foldl_nil]; exact Nat.mod_mod _ _
  | cons x l ih =>
    intro v
    simp only [List.foldl_cons]
    rw [← ih (v % 2 ^ 64 * 256 + x.toNat), ← ih (v * 256 + x.toNat)]
    have e : (v % 2 ^ 64 * 256 + x.toNat) % 2 ^ 64 = (v * 256 + x.toNat) % 2 ^ 64 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [e]

theorem toNat_foldl_beWord (l : Bytes) : ∀ acc : UInt64,
    (l.foldl (fun (acc : UInt64) (b : UInt8) ↦ (acc <<< 8) ||| b.toUInt64) acc).toNat =
      l.foldl (fun a b ↦ a * 256 + b.toNat) acc.toNat % 2 ^ 64 := by
  induction l with
  | nil => intro acc; simp only [List.foldl_nil]; exact (Nat.mod_eq_of_lt acc.toNat_lt).symm
  | cons x l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, toNat_beStep, foldl_mod]

/-- `beWord b` is the big-endian value of `b` modulo `2^64`. -/
theorem toNat_beWord (b : Bytes) : (beWord b).toNat = beNat b % 2 ^ 64 := by
  unfold beWord
  rw [toNat_foldl_beWord]
  rfl

/-- `wordBe w` is the `8`-byte big-endian encoding of `w`. -/
theorem wordBe_eq (w : UInt64) : wordBe w = beBytes 8 w.toNat := by
  unfold wordBe beBytes
  refine List.map_congr_left fun k hk ↦ ?_
  have hk8 : k < 8 := by simpa using hk
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq,
    UInt8.toNat_ofNat']
  have h : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 8 * k < 64) (by norm_num))]
    omega
  rw [h, pow_mul, Nat.mod_mod]
  rfl

/-- **A big-endian word read back** from its eight bytes. -/
theorem wordBe_beWord {b : Bytes} (hb : b.length = 8) : wordBe (beWord b) = b := by
  have hlt := beNat_lt b
  rw [hb] at hlt
  rw [wordBe_eq, toNat_beWord, Nat.mod_eq_of_lt (by simpa using hlt), beBytes_beNat b 8 (by omega), hb]
  rfl

/-! ## Scalars and roots -/

theorem take_drop_eq {b : Bytes} {n : Nat} (hb : b.length = n + 8) : (b.drop n).take 8 = b.drop n := by
  rw [List.take_of_length_le (by simp; omega)]

/-- **A scalar's 24 bytes read back.** -/
theorem scalarBytes_scalarOfBytes {b : Bytes} (hb : b.length = 24) : scalarBytes (scalarOfBytes b) = b := by
  unfold scalarBytes scalarOfBytes eNew
  dsimp only
  rw [wordBe_beWord (by simp; omega), wordBe_beWord (by simp; omega), wordBe_beWord (by simp; omega)]
  have e1 : (b.drop 16).take 8 = b.drop 16 := List.take_of_length_le (by simp; omega)
  have e2 : b.drop 16 = (b.drop 8).drop 8 := by simp [List.drop_drop]
  rw [e1, e2, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- **A root's 40 bytes read back** from its head (16 bytes) and tail (24). -/
theorem rootBytes_of_bytes {h t : Bytes} (hh : h.length = 16) (ht : t.length = 24) :
    rootBytes (rootHeadOfBytes h) (scalarOfBytes t) = h ++ t := by
  unfold rootBytes rootHeadOfBytes eNew
  dsimp only
  rw [scalarBytes_scalarOfBytes ht, wordBe_beWord (by simp; omega), wordBe_beWord (by simp; omega),
    take_drop_eq (by omega), List.take_append_drop]

theorem wordBe_eq_reverse (w : UInt64) : wordBe w = (wordBytes w).reverse := by
  unfold wordBe wordBytes
  rw [List.map_reverse]

/-- leanPCS's 24 bytes of an element are the transcript's. -/
theorem elementBytes_eq_scalarBytes (x : E) : LeanPcs.elementBytes x = scalarBytes x := by
  unfold LeanPcs.elementBytes E.toBytes scalarBytes K.toBytes
  simp only [E.limb, List.reverse_append, wordBe_eq_reverse, List.append_assoc]
  rfl

/-! ## The stream's bytes -/

/-- `bytesAt d o l` has length `l`. -/
theorem length_bytesAt (d : Bytes) (o l : Nat) : (bytesAt d o l).length = l := by
  unfold bytesAt
  simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

/-- **Reads at consecutive offsets join.** -/
theorem bytesAt_add (d : Bytes) (o a b : Nat) : bytesAt d o (a + b) = bytesAt d o a ++ bytesAt d (o + a) b := by
  unfold bytesAt
  rw [List.take_add, List.drop_drop, List.append_assoc, List.append_assoc]
  by_cases h : a ≤ d.length - o
  · have h1 : a - (d.length - o) = 0 := by omega
    rw [h1, List.replicate_zero, List.nil_append, show a + b - (d.length - o) = b - (d.length - (o + a)) by omega]
  · have h2 : (List.drop (o + a) d) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h2, List.take_nil, List.nil_append, List.nil_append, ← List.replicate_add]
    congr 2
    omega

/-- The first `k ≤ l` bytes of `bytesAt d o l` are `bytesAt d o k`. -/
theorem take_bytesAt (d : Bytes) (o : Nat) {k l : Nat} (h : k ≤ l) : (bytesAt d o l).take k = bytesAt d o k := by
  rw [show l = k + (l - k) by omega, bytesAt_add, List.take_left' (length_bytesAt d o k)]

/-! ## Digests -/

/-- `digestBytes` undoes `digestOfBytes` on `40` bytes. -/
theorem digestBytes_digestOfBytes {b : Bytes} (hb : b.length = 40) :
    LeanPcs.digestBytes (LeanPcs.digestOfBytes b) = b := by
  unfold LeanPcs.digestBytes LeanPcs.digestOfBytes
  rw [Vector.toList_ofFn]
  exact lanesBytes_ofFn_leLane b 5 hb

/-- A digest is `40` bytes. -/
theorem length_digestBytes (d : LeanPcs.Digest320) : (LeanPcs.digestBytes d).length = 40 := by
  unfold LeanPcs.digestBytes
  rw [List.length_flatMap]
  simp [wordBytes_len]

/-- A scalar of `E` is `24` bytes. -/
theorem length_scalarBytes (x : E) : (scalarBytes x).length = 24 := by
  simp [scalarBytes, wordBe]

/-! ## Keccak-256: the digest is the rate's first 32 bytes -/

theorem length_wordBytes (w : UInt64) : (KeccakHash.wordBytes w).length = 8 := by
  simp [KeccakHash.wordBytes]

/-- The first `32` rate bytes are the digest of the state's first four lanes. -/
theorem rateBytes_take (s : KeccakState) :
    (rateBytes s).take 32 =
      KeccakHash.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] := by
  have h17 : List.range 17 = [0, 1, 2, 3] ++ List.range' 4 13 := by decide
  unfold rateBytes KeccakHash.digestBytes
  rw [h17, List.flatMap_append]
  apply List.take_left'
  simp [length_wordBytes]

/-- The challenge of the first `32` bytes of `out` is the challenge of `out` at `0`. -/
theorem challengeOf_take (out : Bytes) : challengeOf (out.take 32) = challengeAt out 0 := by
  unfold challengeOf challengeAt
  rw [List.drop_take, List.take_take]
  rfl

end Pi1.Bytes

end
