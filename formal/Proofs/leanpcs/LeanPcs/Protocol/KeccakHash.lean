/-
  LeanPcs.Protocol.KeccakHash

  Lemmas about the byte encodings and the digest encoding of `Spec.Keccak`.
-/

module

import LeanPcs.Semantics.Lemmas
public import LeanPCS.Spec.Field
import LeanPcs.Field
import Mathlib.Tactic.NormNum

/-!
# Lemmas about the digest encoding

The hash and the digest encoding are defined in `Spec.Keccak` and `Spec.Field`. This module
proves the round trip of a digest through its two field elements
(`digestOfScalars_digestScalars`; `digestFromHalves`, the inverse of `digestHalves`) and the
lengths and injectivity of the byte encodings (`wordBytes_injective`, `digestBytes_injective`).
-/

open LeanPCS

namespace LeanPcs.Protocol

open Spec.Field Spec.Keccak LeanPcs.Semantics LeanPcs.Field

@[expose] public section

namespace KeccakHash

/-- The digest two field elements encode in their low limbs, the inverse of `digestHalves`. -/
def digestFromHalves (halves : E × E) : Digest256 :=
  #v[(halves.1.limb 0).lane, (halves.1.limb 1).lane, (halves.2.limb 0).lane,
    (halves.2.limb 1).lane]

/-! ## Bytes -/

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- A word is read back from its eight bytes. -/
theorem wordBytes_injective : Function.Injective wordBytes := by
  intro a b h
  simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  apply UInt64.toNat_inj.mp
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  replace h0 := congrArg UInt8.toNat h0
  replace h1 := congrArg UInt8.toNat h1
  replace h2 := congrArg UInt8.toNat h2
  replace h3 := congrArg UInt8.toNat h3
  replace h4 := congrArg UInt8.toNat h4
  replace h5 := congrArg UInt8.toNat h5
  replace h6 := congrArg UInt8.toNat h6
  replace h7 := congrArg UInt8.toNat h7
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mul_zero, Nat.mul_one] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ha hb
  omega

theorem digestBytes_length (d : Digest256) : (digestBytes d).length = 32 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem kBytes_length (a : K) : (K.toBytes a).length = 8 := rfl

/-- Digests are read back from their bytes. -/
theorem digestBytes_injective : Function.Injective digestBytes := by
  rintro ⟨⟨l⟩, hl⟩ ⟨⟨l'⟩, hl'⟩ h
  match l, hl, l', hl' with
  | [a0, a1, a2, a3], _, [b0, b1, b2, b3], _ =>
    simp only [digestBytes, Vector.toList_mk, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h
    obtain ⟨e0, h⟩ := List.append_inj h (by rfl)
    obtain ⟨e1, h⟩ := List.append_inj h (by rfl)
    obtain ⟨e2, e3⟩ := List.append_inj h (by rfl)
    rw [wordBytes_injective e0, wordBytes_injective e1, wordBytes_injective e2,
      wordBytes_injective e3]

/-! ## The digest encoding -/

/-- Decoding the encoding of a digest gives the digest back. -/
theorem digestOfScalars_digestScalars (d : Digest256) : digestFromHalves (digestHalves d) = d := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _], _ => simp [digestFromHalves, digestHalves, limb_ofLimbs]

end KeccakHash

end
end LeanPcs.Protocol
