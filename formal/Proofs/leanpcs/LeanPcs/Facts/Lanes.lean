/-
  LeanPcs.Facts.Lanes

  A 64-bit lane and its eight little-endian bytes (`littleEndianLane`, `wordBytes`), read through
  `LeanPcs.Common.Lanes`.
-/

module

import LeanPcs.Protocol.Rpm.Lanes
public import LeanPCS.Spec.Keccak
public import Mathlib.Tactic.ToAdditive

/-!
# A lane and its bytes

Lane `i` of bytes is lane `0` of the bytes from `8 i` (`littleEndianLane_eq_drop`), and the lane
of a word's bytes is the word (`littleEndianLane_wordBytes_append`).
-/

open LeanPCS


open Spec.Keccak

namespace LeanPcs.Facts

public section

open LeanPcs.Protocol.Rpm

theorem littleEndianLane_eq_drop (bs : List UInt8) (i : ℕ) :
    littleEndianLane bs i = littleEndianLane (bs.drop (8 * i)) 0 := by
  rw [leLane_eq_bytesLane, leLane_eq_bytesLane, Nat.mul_zero, List.drop_zero]

theorem littleEndianLane_wordBytes_append (w : UInt64) (rest : List UInt8) :
    littleEndianLane (wordBytes w ++ rest) 0 = w := by
  rw [leLane_eq_bytesLane, Nat.mul_zero, List.drop_zero, bytesLane_wordBytes_append]

end

end LeanPcs.Facts
