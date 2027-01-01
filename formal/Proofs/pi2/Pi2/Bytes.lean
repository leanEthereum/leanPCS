module

public import PcsUse.ChainBytes
import Base.Evm.Words

/-!
# A scalar's bytes

A big-endian word's eight bytes read back (`beWord_wordBe`), and a scalar of `E` as its `24` bytes
(`length_scalarBytes`) read back (`scalarOfBytes_scalarBytes`).
-/

@[expose] public section

namespace Pi2.Bytes

open Spec Spec.Chain LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A big-endian word's eight bytes read back. -/
theorem beWord_wordBe (w : UInt64) : beWord (wordBe w) = w := by
  apply UInt64.toNat_inj.mp
  rw [PcsUse.ChainBytes.toNat_beWord, PcsUse.ChainBytes.wordBe_eq, Base.Evm.beNat_beBytes,
    show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_mod, Nat.mod_eq_of_lt (UInt64.toNat_lt w)]

theorem length_wordBe (w : UInt64) : (wordBe w).length = 8 := by simp [wordBe]

/-- A scalar of `E` is `24` bytes. -/
theorem length_scalarBytes (x : E) : (scalarBytes x).length = 24 := by
  simp [scalarBytes, wordBe]

/-- **A scalar read back** from its 24 bytes. -/
theorem scalarOfBytes_scalarBytes (x : E) : scalarOfBytes (scalarBytes x) = x := by
  unfold scalarOfBytes scalarBytes eNew
  simp only [List.drop_append, List.take_append, length_wordBe, List.length_append, List.drop_of_length_le
    (show (wordBe x.c2.lane).length ≤ 16 by rw [length_wordBe]; omega)]
  simp [List.take_of_length_le, List.drop_eq_nil_of_le, length_wordBe, beWord_wordBe]

end Pi2.Bytes

end
