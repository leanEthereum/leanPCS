-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Bytes.lean` (which exports them):
-- the chain's byte lemmas, for every PIOP's transcript.
module

public import Spec.Chain
public import Spec.LeanPcs.Verifier
import Base.Evm.Words
import LeanPcs.Protocol.Rpm.Lanes

/-!
# The chain's bytes

`Spec.Chain`'s big-endian words and scalars read back: big-endian numbers (`beBytes_beNat`), words
(`wordBe_beWord`), a scalar's 24 bytes (`scalarBytes_scalarOfBytes`, so `scalarOfBytes` is injective on 24 bytes,
`scalarOfBytes_inj`), and leanPCS's element bytes the chain's (`elementBytes_eq_scalarBytes`).
-/

@[expose] public section

namespace PcsUse.ChainBytes

open Spec Spec.Chain LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm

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

/-! ## Big-endian words -/

theorem toNat_beStep (acc : UInt64) (x : UInt8) :
    (acc <<< 8 ||| x.toUInt64).toNat = (acc.toNat * 256 + x.toNat) % 2 ^ 64 := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [h8, Nat.shiftLeft_eq, Nat.or_comm]
  have hm : acc.toNat * 2 ^ 8 % 2 ^ 64 = (acc.toNat % 2 ^ 56) * 2 ^ 8 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 56 * 2 ^ 8 by norm_num, Nat.mul_mod_mul_right]
  rw [hm, LeanVM.RpmVcv.or_mul_two_pow _ (by omega)]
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
  have hlt := Base.Evm.beNat_lt b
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

/-- `scalarOfBytes` reads 24 bytes injectively. -/
theorem scalarOfBytes_inj {b b' : Bytes} (hb : b.length = 24) (hb' : b'.length = 24)
    (h : scalarOfBytes b = scalarOfBytes b') : b = b' := by
  rw [← scalarBytes_scalarOfBytes hb, ← scalarBytes_scalarOfBytes hb', h]

theorem wordBe_eq_reverse (w : UInt64) : wordBe w = (wordBytes w).reverse := by
  unfold wordBe wordBytes
  rw [List.map_reverse]

/-- leanPCS's 24 bytes of an element are the transcript's. -/
theorem elementBytes_eq_scalarBytes (x : E) : Spec.LeanPcs.elementBytes x = scalarBytes x := by
  unfold Spec.LeanPcs.elementBytes E.toBytes scalarBytes K.toBytes
  simp only [E.limb, List.reverse_append, wordBe_eq_reverse, List.append_assoc]
  rfl

end PcsUse.ChainBytes

end
