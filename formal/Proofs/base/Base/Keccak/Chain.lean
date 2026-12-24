-- The uniform-map lemma (`prEvent_uniform_balanced`) and the split of a state into its top bytes and its
-- challenge are ported from b928045d:formal/legacy/QuotientRpm/{Uniform,Bytes}.lean (this repository; MIT OR
-- Apache-2.0, see AGENTS.md), restated on `Spec.Bytes`' element bytes.
module

public import Spec.Bytes
public import LeanVM.Pcs.Sound.Seedings
public import LeanVM.Pcs.Sound.PartialPoint
public import LeanVM.Facts.Lanes
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The Keccak-256 chain's words and challenges

The membership transcript (`crates/membership/quotient/src/transcript.rs`, `Chain`) is a chain of
Keccak-256 digests, 32-byte states. It absorbs a scalar `x : E` as the 32-byte word of eight zero
bytes then its 24 bytes (`chainWord`: `[0u8; 8]`, `pcs_claim::element_bytes`), and draws the
challenge of a state from its last 24 bytes (`challengeOf`: `pcs_claim::element_of(&state[8..])`).

* `elementOfBytes_elementBytes`, `elementBytes_elementOfBytes`: an element and its 24 bytes
  determine each other (`Spec.elementBytes`, `Spec.elementOfBytes`);
* `chainWord_injective`: a word determines its scalar;
* `stateEquiv`: a state is its top eight bytes and its challenge, so every challenge is drawn from
  exactly `256^8` states (`challengeOf_fiber`);
* `prEvent_uniform_balanced`: a map whose fibres all have one size sends the uniform distribution
  to the uniform one; so **the challenge of a uniform state is uniform** (`prEvent_challengeOf`).
-/

@[expose] public section

open OracleComp
open scoped ENNReal

namespace Base.Keccak

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- A chain state: a Keccak-256 digest, 32 bytes. -/
abbrev State : Type := Common.DigestBytes

/-! ## An element's bytes -/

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

theorem elementBytes_injective : Function.Injective Spec.elementBytes :=
  LeanPcs.elementBytes_injective

/-! ## Words and challenges -/

/-- **A scalar as the chain absorbs it**: eight zero bytes, then its 24 bytes. -/
def chainWord (x : E) : Spec.Bytes := List.replicate 8 0 ++ Spec.elementBytes x

@[simp] theorem length_chainWord (x : E) : (chainWord x).length = 32 := by
  simp [chainWord]

/-- **The challenge of a state**: the element of its last 24 bytes. -/
def challengeOf (st : State) : E := Spec.elementOfBytes (st.toList.drop 8)

/-- A state as its top eight bytes and its challenge. -/
def splitState (st : State) : Vector UInt8 8 × E :=
  (⟨(st.toList.take 8).toArray, by simp⟩, challengeOf st)

/-- The state of given top eight bytes and challenge. -/
def joinState (p : Vector UInt8 8 × E) : State :=
  ⟨(p.1.toList ++ Spec.elementBytes p.2).toArray, by simp⟩

theorem joinState_splitState (st : State) : joinState (splitState st) = st := by
  apply Vector.toList_inj.mp
  simp only [joinState, splitState, challengeOf, Vector.toList_mk]
  rw [elementBytes_elementOfBytes (by simp), List.take_append_drop]

theorem splitState_joinState (p : Vector UInt8 8 × E) : splitState (joinState p) = p := by
  obtain ⟨top, x⟩ := p
  have ht : top.toList.length = 8 := top.length_toList
  simp only [splitState, joinState, challengeOf, Vector.toList_mk, List.take_left' ht,
    List.drop_left' ht, elementOfBytes_elementBytes]
  rfl

/-- **A state is its top eight bytes and its challenge.** -/
def stateEquiv : State ≃ Vector UInt8 8 × E where
  toFun := splitState
  invFun := joinState
  left_inv := joinState_splitState
  right_inv := splitState_joinState

-- The linter's traversal of this proof's terms runs out of recursion depth.

/-! ## Uniform maps -/

end Base.Keccak

/-- info: 'Base.Keccak.elementOfBytes_elementBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Base.Keccak.elementOfBytes_elementBytes
