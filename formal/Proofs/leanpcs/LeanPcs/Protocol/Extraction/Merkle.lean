module

public import LeanPcs.Protocol.Extraction.Defs
import Mathlib.Data.List.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Reading words and digests back from their bytes (proofs)

* `bytesWord_wordBytes_append`: `bytesWord` reads back the word of `wordBytes w`, whatever follows;
  the proof goes through the base-256 digits of a natural number (`digits`).
* `bytesLanes_flatMap_append`: `bytesLanes` reads back the words of `flatMap wordBytes`.
* `bytesDigest_digestBytes_append`: `Tree.bytesDigest` reads back the digest of
  `Merkle.digestBytes d`, whatever follows.
-/

namespace LeanPcs.Extraction.MerkleProofs

open Spec.Field LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Protocol.Compile
open LeanPcs.Extraction

public section

/-! ## Base-256 digits -/

/-- The `L` little-endian base-256 digits of `N`. -/
@[expose] def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | L + 1, N => N % 256 :: digits L (N / 256)

/-- Reading `L` digits back gives `N mod 256^L`. -/
theorem foldr_digits (L N : ℕ) :
    (digits L N).foldr (fun x acc ↦ x + 256 * acc) 0 = N % 256 ^ L := by
  induction L generalizing N with
  | zero => simp [digits, Nat.mod_one]
  | succ L ih =>
    rw [digits, List.foldr_cons, ih, pow_succ', Nat.mod_mul]

/-- Byte `k` of a word is digit `k` of its value. -/
theorem toNat_wordByte (w : UInt64) {k : ℕ} (hk : k < 8) :
    ((w >>> (8 * k).toUInt64).toUInt8).toNat = w.toNat / 256 ^ k % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h8 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [h8, pow_mul]
  norm_num

/-- The bytes of a word are its eight base-256 digits. -/
theorem map_toNat_wordBytes (w : UInt64) : (wordBytes w).map UInt8.toNat = digits 8 w.toNat := by
  simp only [wordBytes, List.map_map]
  apply List.ext_getElem (by simp [digits])
  intro k hk _
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [toNat_wordByte w hk]
  interval_cases k <;> simp [digits, Nat.div_div_eq_div_mul]

theorem length_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

/-- **`bytesWord` reads back a word**, whatever follows its bytes. -/
theorem bytesWord_wordBytes_append (w : UInt64) (rest : Bytes) :
    bytesWord (wordBytes w ++ rest) = w := by
  rw [bytesWord, List.take_left' (length_wordBytes w),
    ← List.foldr_map (f := UInt8.toNat) (g := fun x acc ↦ x + 256 * acc), map_toNat_wordBytes,
    foldr_digits, Nat.mod_eq_of_lt (by simpa using w.toNat_lt)]
  exact UInt64.ofNat_toNat

/-! ## Lanes and digests -/

theorem length_flatMap_wordBytes (ws : List UInt64) :
    (ws.flatMap wordBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih, length_wordBytes]; simp; ring

theorem length_bytesLanes (L : ℕ) (b : Bytes) : (bytesLanes L b).length = L := by
  induction L generalizing b with
  | zero => rfl
  | succ L ih => simp [bytesLanes, ih]

/-- `bytesLanes` reads back the words of `flatMap wordBytes`. -/
theorem bytesLanes_flatMap_append (ws : List UInt64) (rest : Bytes) :
    bytesLanes ws.length (ws.flatMap wordBytes ++ rest) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, bytesLanes, List.flatMap_cons, List.append_assoc,
      bytesWord_wordBytes_append, List.drop_left' (length_wordBytes w), ih]

theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rw [digestBytes, length_flatMap_wordBytes, Vector.length_toList]

variable {dw : ℕ}

theorem toList_bytesDigest (b : Bytes) : (Tree.bytesDigest (dw := dw) b).toList = bytesLanes dw b := by
  rw [Tree.bytesDigest, Vector.toList_ofFn]
  apply List.ext_getElem (by simp [length_bytesLanes])
  intro i h1 h2
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **`Tree.bytesDigest` reads back a digest**, whatever follows its bytes. -/
theorem bytesDigest_digestBytes_append (d : Digest dw) (rest : Bytes) :
    Tree.bytesDigest (Merkle.digestBytes d ++ rest) = d := by
  apply Vector.toList_inj.mp
  have key := bytesLanes_flatMap_append d.toList rest
  rw [Vector.length_toList] at key
  rw [toList_bytesDigest, Merkle.digestBytes, key]

end
end LeanPcs.Extraction.MerkleProofs
