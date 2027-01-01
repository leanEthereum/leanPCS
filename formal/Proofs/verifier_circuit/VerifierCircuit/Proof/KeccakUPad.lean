module

public import VerifierCircuit.Proof.KeccakSliceTerminal
public import VerifierCircuit.Proof.WalkMask

/-! # The stock Keccak reduction on points padded by zeros

The circuit of a range runs the step coordinates at the largest KECCAK height `k + d`. The `d` coordinates past the
height `k` of the class are zero: in the middle of a claim point (before the segment coordinate) and at the end of the
step part of the instance and of the opening point. The stock functions of the reduction give the same values on the
padded points. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (KeccakClaim keccakSlotRow keccakFirstClaim eqKernel eqEval)

/-- `p` with `d` zeros before position `cut`. -/
def insertZeros (cut d : Nat) (p : List E) : List E := p.take cut ++ List.replicate d 0 ++ p.drop cut

/-- `p` without the `d` coordinates from position `cut`. -/
def removeZeros (cut d : Nat) (p : List E) : List E := p.take cut ++ p.drop (cut + d)

/-- The `d` coordinates of `p` from position `cut` are zero. -/
def ZerosAt (cut d : Nat) (p : List E) : Prop := cut + d ≤ p.length ∧ (p.drop cut).take d = List.replicate d 0

/-- A claim whose point has `d` zeros before position `cut`. -/
def padClaim (cut d : Nat) (q : KeccakClaim) : KeccakClaim := { q with point := insertZeros cut d q.point }

/-- A claim whose point loses the `d` coordinates from position `cut`. -/
def unpadClaim (cut d : Nat) (q : KeccakClaim) : KeccakClaim := { q with point := removeZeros cut d q.point }

theorem insertZeros_length (cut d : Nat) (p : List E) (fit : cut ≤ p.length) :
    (insertZeros cut d p).length = p.length + d := by
  simp only [insertZeros, List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

theorem insertZeros_zerosAt (cut d : Nat) (p : List E) (fit : cut ≤ p.length) : ZerosAt cut d
    (insertZeros cut d p) := by
  refine ⟨by rw [insertZeros_length _ _ _ fit]; omega, ?_⟩
  have len : (p.take cut).length = cut := by simp [fit]
  rw [insertZeros, List.append_assoc, List.drop_left' len, List.take_left' (by simp)]

theorem removeZeros_insertZeros (cut d : Nat) (p : List E) (fit : cut ≤ p.length) :
    removeZeros cut d (insertZeros cut d p) = p := by
  have len : (p.take cut ++ List.replicate d (0 : E)).length = cut + d := by simp [fit]
  rw [removeZeros, insertZeros, List.drop_left' len, List.append_assoc, List.take_left' (by simp [fit]),
    List.take_append_drop]

theorem insertZeros_removeZeros (cut d : Nat) (p : List E) (zeros : ZerosAt cut d p) :
    insertZeros cut d (removeZeros cut d p) = p := by
  have len : (p.take cut).length = cut := by simp; have := zeros.1; omega
  rw [insertZeros, removeZeros, List.take_left' len, List.drop_left' len, ← zeros.2, List.append_assoc,
    ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The coordinates past the inserted zeros. -/
theorem insertZeros_drop (cut d : Nat) (p : List E) (fit : cut ≤ p.length) :
    (insertZeros cut d p).drop (cut + d) = p.drop cut := by
  have len : (p.take cut ++ List.replicate d (0 : E)).length = cut + d := by simp [fit]
  rw [insertZeros, List.drop_left' len]

/-- The coordinates up to the end of the inserted zeros. -/
theorem insertZeros_take (cut d : Nat) (p : List E) (fit : cut ≤ p.length) :
    (insertZeros cut d p).take (cut + d) = p.take cut ++ List.replicate d 0 := by
  have len : (p.take cut ++ List.replicate d (0 : E)).length = cut + d := by simp [fit]
  rw [insertZeros, List.take_left' len]

theorem unpadClaim_padClaim (cut d : Nat) (q : KeccakClaim) (fit : cut ≤ q.point.length) :
    unpadClaim cut d (padClaim cut d q) = q := by
  simp only [unpadClaim, padClaim, removeZeros_insertZeros _ _ _ fit]

theorem padClaim_unpadClaim (cut d : Nat) (q : KeccakClaim) (zeros : ZerosAt cut d q.point) :
    padClaim cut d (unpadClaim cut d q) = q := by
  simp only [unpadClaim, padClaim, insertZeros_removeZeros _ _ _ zeros]

/-- The check of a layer reads the claim point only past the pack coordinates. -/
theorem headValue_pad (k d step : Nat) (q : KeccakClaim) (prod : List E) (four : 4 ≤ k)
    (fit : k - 4 ≤ q.point.length) : headValue (k + d) step (padClaim (k - 4) d q) prod = headValue k step q prod := by
  have cut : k + d - 4 = k - 4 + d := by omega
  simp only [headValue, padClaim, cut, insertZeros_drop _ _ _ fit]

/-- The slice row of a claim reads its point only past the pack coordinates. -/
theorem keccakSlotRow_pad (k d : Nat) (q : KeccakClaim) (first count : Nat) (slots : List E) (four : 4 ≤ k)
    (fit : k - 4 ≤ q.point.length) :
    keccakSlotRow (k + d) (padClaim (k - 4) d q) first count slots = keccakSlotRow k q first count slots := by
  have cut : k + d - 4 = k - 4 + d := by omega
  simp only [keccakSlotRow, padClaim, cut, insertZeros_drop _ _ _ fit]

/-- The first claim at an instance with `d` trailing zeros has `d` zeros before its segment coordinate. -/
theorem keccakFirstClaim_pad (k d : Nat) (inst segment : List E) (out : List E × E) (committed : E) (four : 4 ≤ k)
    (len : inst.length = k) :
    keccakFirstClaim (inst ++ List.replicate d 0) segment out committed =
      padClaim (k - 4) d (keccakFirstClaim inst segment out committed) := by
  have dlen : (inst.drop 4).length = k - 4 := by simp [len]
  have take4 : (inst ++ List.replicate d (0 : E)).take 4 = inst.take 4 := List.take_append_of_le_length (by omega)
  have drop4 : (inst ++ List.replicate d (0 : E)).drop 4 = inst.drop 4 ++ List.replicate d 0 :=
    List.drop_append_of_le_length (by omega)
  simp only [keccakFirstClaim, padClaim, insertZeros, take4, drop4, List.take_left' dlen, List.drop_left' dlen,
    List.append_assoc]

/-- The terminal of the reduction at the largest height on the padded points is the terminal at the height of the
class. -/
theorem stockSliceTerminal_pad (k d : Nat) (c first : KeccakClaim) (inst ins : List E) (g : E) (pt slices : List E)
    (four : 4 ≤ k) (ni : inst.length = k) (nc : k - 4 ≤ c.point.length) (nf : k - 4 ≤ first.point.length)
    (np : k ≤ pt.length) :
    stockSliceTerminal (k + d) (padClaim (k - 4) d c) (padClaim (k - 4) d first) (inst ++ List.replicate d 0) ins g
        (insertZeros k d pt) slices = stockSliceTerminal k c first inst ins g pt slices := by
  have cut : k + d - 4 = k - 4 + d := by omega
  have step := insertZeros_take k d pt np
  have slot := insertZeros_drop k d pt np
  have tlen : (pt.take k).length = k := by simp [np]
  have head : (pt.take k ++ List.replicate d (0 : E)).take 4 = (pt.take k).take 4 :=
    List.take_append_of_le_length (by omega)
  have tail : (pt.take k ++ List.replicate d (0 : E)).drop 4 = (pt.take k).drop 4 ++ List.replicate d 0 :=
    List.drop_append_of_le_length (by omega)
  have onInputs : eqEval ((insertZeros (k - 4) d c.point).take (k - 4 + d)) ((pt.take k).drop 4 ++ List.replicate d 0)
      = eqEval (c.point.take (k - 4)) ((pt.take k).drop 4) := by
    rw [insertZeros_take _ _ _ nc]
    simpa using eqEval_zeros (c.point.take (k - 4)) ((pt.take k).drop 4) [] [] d (by simp; omega)
  have onInstance : eqEval (inst ++ List.replicate d 0) (pt.take k ++ List.replicate d 0) =
    eqEval inst (pt.take k) := by
    simpa using eqEval_zeros inst (pt.take k) [] [] d (by rw [ni, tlen])
  simp only [stockSliceTerminal, keccakSlotRow_pad k d c _ _ _ four nc, keccakSlotRow_pad k d first _ _ _ four nf]
  simp only [padClaim, cut, step, slot, head, tail, onInputs, onInstance]

end VerifierCircuit.Proof
