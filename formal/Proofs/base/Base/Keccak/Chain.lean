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

/-- **A word determines its scalar.** -/
theorem chainWord_injective : Function.Injective chainWord := fun _ _ h ↦
  elementBytes_injective (List.append_cancel_left h)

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

theorem stateEquiv_snd (st : State) : (stateEquiv st).2 = challengeOf st := rfl

-- The linter's traversal of this proof's terms runs out of recursion depth.
set_option linter.constructorNameAsVariable false in
/-- **Every challenge is drawn from as many states as there are top bytes** (`256^8`). -/
theorem challengeOf_fiber (x : E) :
    (Finset.univ.filter fun st : State ↦ challengeOf st = x).card =
      (Finset.univ : Finset (Vector UInt8 8)).card := by
  refine Finset.card_bij (fun st _ ↦ (stateEquiv st).1) ?_ ?_ ?_
  · intro a _
    simp
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply stateEquiv.injective
    refine Prod.ext hab ?_
    rw [stateEquiv_snd, stateEquiv_snd, ha, hb]
  · intro top _
    refine ⟨stateEquiv.symm (top, x), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := congrArg Prod.snd (stateEquiv.apply_symm_apply (top, x))
      rwa [stateEquiv_snd] at h
    · rw [stateEquiv.apply_symm_apply]

/-! ## Uniform maps -/

/-- **A map whose fibres all have one size sends the uniform distribution to the uniform one.** -/
theorem prEvent_uniform_balanced {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [DecidableEq Y]
    [SampleableType X] [SampleableType Y] (φ : X → Y) (k : ℕ)
    (hk : ∀ y, (Finset.univ.filter fun x ↦ φ x = y).card = k) (p : Y → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ X}[p (φ x)] = Pr{let y ← $ᵗ Y}[p y] := by
  rw [SampleableType.prEvent_uniformSample (fun x ↦ p (φ x)),
    SampleableType.prEvent_uniformSample p]
  have hX : Fintype.card X = k * Fintype.card Y := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    simp [hk, Finset.sum_const, Finset.card_univ, mul_comm]
  have hP : (Finset.univ.filter fun x ↦ p (φ x)).card = k * (Finset.univ.filter p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ.filter p)
      (fun x hx ↦ by simpa using hx)]
    rw [Finset.sum_congr rfl (g := fun _ ↦ k), Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy
    rw [← hk y, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩
  have hk0 : k ≠ 0 := by
    intro h0
    have := Fintype.card_pos (α := X)
    rw [hX, h0, zero_mul] at this
    exact lt_irrefl 0 this
  rw [hX, hP, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk0) (ENNReal.natCast_ne_top k)

/-- **The challenge of a uniform state is uniform.** -/
theorem prEvent_challengeOf (p : E → Prop) :
    Pr{let st ← $ᵗ State}[p (challengeOf st)] = Pr{let x ← $ᵗ E}[p x] := by
  classical
  exact prEvent_uniform_balanced challengeOf _ challengeOf_fiber p

end Base.Keccak

/-- info: 'Base.Keccak.elementOfBytes_elementBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Base.Keccak.elementOfBytes_elementBytes

/-- info: 'Base.Keccak.chainWord_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Base.Keccak.chainWord_injective

/-- info: 'Base.Keccak.prEvent_challengeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Keccak.prEvent_challengeOf
