module

public import Spec.Bytes
public import LeanVM.Pcs.Sound.Seedings
public import LeanVM.Facts.Lanes
public import LeanVM.Pcs.Sound.PartialPoint

/-!
# An element's 24 bytes

The membership transcript (`crates/membership/quotient/src/transcript.rs`, `Chain`) absorbs a scalar `x : E` as its
24 bytes (`pcs_claim::element_bytes`) and reads a challenge from 24 bytes (`pcs_claim::element_of`): an element and
its 24 bytes determine each other (`elementOfBytes_elementBytes`, `elementBytes_elementOfBytes`).
-/

@[expose] public section

namespace Base.Keccak

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- An element of `E` has 24 bytes. -/
@[simp] theorem length_elementBytes (x : E) : (Spec.elementBytes x).length = 24 :=
  LeanPcs.length_elementBytes x

/-- **An element is the element of its 24 bytes.** -/
@[simp] theorem elementOfBytes_elementBytes (x : E) : Spec.elementOfBytes (Spec.elementBytes x) = x := by
  obtain ⟨a0, a1, a2⟩ := x
  have hrev : (Spec.elementBytes ⟨a0, a1, a2⟩).reverse =
      wordBytes a0.lane ++ (wordBytes a1.lane ++ wordBytes a2.lane) := by
    simp only [Spec.elementBytes, LeanPcs.elementBytes, List.reverse_reverse, E.toBytes, K.toBytes,
      E.limb, List.append_assoc]
    rfl
  have hw : ∀ w : UInt64, (wordBytes w).length = 8 := fun w ↦ by
    simpa only [K.toBytes] using kBytes_length (K.ofLane w)
  have l0 := littleEndianLane_wordBytes_append a0.lane (wordBytes a1.lane ++ wordBytes a2.lane)
  have l1 : littleEndianLane (wordBytes a0.lane ++ (wordBytes a1.lane ++ wordBytes a2.lane)) 1 =
      a1.lane := by
    rw [littleEndianLane_eq_drop, Nat.mul_one, List.drop_left' (hw _),
      littleEndianLane_wordBytes_append]
  have l2 : littleEndianLane (wordBytes a0.lane ++ (wordBytes a1.lane ++ wordBytes a2.lane)) 2 =
      a2.lane := by
    rw [littleEndianLane_eq_drop, show 8 * 2 = 8 + 8 by rfl, ← List.drop_drop,
      List.drop_left' (hw _), List.drop_left' (hw _), ← List.append_nil (wordBytes a2.lane),
      littleEndianLane_wordBytes_append]
  simp only [Spec.elementOfBytes, LeanPcs.elementOfBytes, hrev, l0, l1, l2]

/-- **24 bytes are the bytes of their element.** -/
theorem elementBytes_elementOfBytes {B : Spec.Bytes} (hB : B.length = 24) :
    Spec.elementBytes (Spec.elementOfBytes B) = B :=
  LeanPcs.eq_of_elementOfBytes (length_elementBytes _) hB
    (elementOfBytes_elementBytes (Spec.elementOfBytes B))

end Base.Keccak

/-- info: 'Base.Keccak.elementOfBytes_elementBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Base.Keccak.elementOfBytes_elementBytes
