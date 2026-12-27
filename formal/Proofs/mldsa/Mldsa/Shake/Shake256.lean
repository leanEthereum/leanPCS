-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Shake.KeccakF
public import Mldsa.Shake.Sponge

@[expose] public section

/-!
# The ML-DSA circuit's SHAKE256 computes SHAKE256

`Gb.shake256 message outBits` (`Gates::shake`) on the bits of an `L`-byte string `M val` (message source `p`
computing bit `p` of `M val`, byte order, low bit first; `message.size = 8 L`, any `L`):

- the padded message's source `j` computes SHAKE256's padded bit `j` (`padSrc_computes`);
- absorbing block `blk ≤ L / 136` XORs that block's bits into the rate lanes (`spec_absorb`), Keccak-f follows
  (`spec_block`, `Mldsa.Shake.spec_keccakF_lanes`), so after `k` blocks the state's sources compute the lanes of
  `stateAfter (M val) k` (`spec_blocks`), after the `L / 136 + 1` blocks those of SHAKE256's state
  (`Mldsa.Shake.shakeState_eq`);
- **`spec_shake256_bits`**: output source `k < outBits ≤ 1088` computes bit `k` of SHAKE256's final state, and
  **`spec_shake256`**: for `outBits = 8 n`, bit `k` of `shake256 (M val) n`, SHAKE256 of `M val` read to `n` bytes.

`bitOf_h40`: the frame's message `h40 tag x` (SHAKE256-320) is read off SHAKE256's final state of `tag32 tag ‖ x`.
The circuit's three calls are `Mldsa.Run.Hash.Shake`'s.
-/

namespace Mldsa.Shake

open Membership.F0.ChiCircuit
open Membership.F0.ChiCircuit.Builder (State)
open Base.Keccak Spec.Keccak

variable {R : Type} [CommRing R] [CharP R 2]

/-- **A fold of gadgets over `List.range n`**, an invariant `I k` after `k` steps. -/
theorem Spec.foldlM_range {α : Type} (f : α → Nat → BuildM α) (I : Nat → α → Builder → Prop) :
    ∀ (n : Nat) (a : α) (b : Builder), I 0 a b → (∀ k < n, ∀ a b, I k a b → Spec (f a k) b (I (k + 1))) →
      Spec ((List.range n).foldlM f a) b (I n) := by
  intro n
  induction n with
  | zero => intro a b h _; exact Spec.pure h
  | succ n ih =>
    intro a b h hf
    rw [List.range_succ, List.foldlM_append]
    refine Spec.bind (ih a b h fun k hk => hf k (by omega)) fun a' b' _ h' => ?_
    rw [List.foldlM_cons]
    exact Spec.bind (hf n (by omega) a' b' h') fun a'' b'' _ h'' => Spec.pure h''

/-- The rate is `1088` bits. -/
theorem rateBits_eq : Gb.rateBits = 1088 := rfl

/-- An in-range entry of a list's array. -/
theorem toArray_getD_of_lt' {α : Type} {l : List α} {k : Nat} {d : α} (h : k < l.length) :
    l.toArray.getD k d = l[k] := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- Entry `k` of a state is lane `k / 64`'s bit `k % 64`. -/
theorem state_getD {st : State} {k : Nat} : st.getD k .zero = st.get (k / 64) (k % 64) := by
  simp only [Builder.State.get]
  congr 1
  omega

/-- The message's bits: source `p < 8 L` computes bit `p` of `M val`, an `L`-byte string. -/
def MsgComputes (b : Builder) (message : Array Src) (M : (Src → R) → Spec.Bytes) (L : Nat) : Prop :=
  message.size = 8 * L ∧ (∀ val, (M val).length = L) ∧
    ∀ p < 8 * L, Computes b (message.getD p .zero) fun val => bitOf (M val) p

omit [CharP R 2] in
/-- `MsgComputes` survives an extension of the rows. -/
theorem MsgComputes.of_rowsExt {b b' : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat}
    (h : RowsExt b b') (hm : MsgComputes b message M L) : MsgComputes b' message M L :=
  ⟨hm.1, hm.2.1, fun p hp => (hm.2.2 p hp).of_rowsExt h⟩

omit [CharP R 2] in
/-- **The padded message's source `j` computes SHAKE256's padded bit `j`.** -/
theorem padSrc_computes {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat}
    (hm : MsgComputes b message M L) (j : Nat) :
    Computes b (Gb.padSrc message j) fun val => padBit (M val) j := by
  obtain ⟨hsize, hlen, hbits⟩ := hm
  have hd : 8 * L / 1088 = L / 136 := by omega
  have hp : ∀ val, padBit (M val) j = if j < 8 * L then bitOf (M val) j else if j < 8 * L + 5 then true
      else if j = 1088 * (L / 136 + 1) - 1 then true else false := fun val => by
    unfold padBit; rw [hlen val]
  have hs : Gb.padSrc message j = if j < 8 * L then message.getD j .zero else if j < 8 * L + 5 then .one
      else if j = 1088 * (L / 136 + 1) - 1 then .one else .zero := by
    simp only [Gb.padSrc, hsize, Gb.blocks, rateBits_eq, hd]
  rw [hs]
  by_cases h1 : j < 8 * L
  · rw [ite_eq_left h1]
    exact (hbits j h1).congr fun val _ => by rw [hp val, ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : j < 8 * L + 5
  · rw [ite_eq_left h2]
    exact (computes_one b).congr fun val _ => by rw [hp val, ite_eq_right h1, ite_eq_left h2]
  rw [ite_eq_right h2]
  by_cases h3 : j = 1088 * (L / 136 + 1) - 1
  · rw [ite_eq_left h3]
    exact (computes_one b).congr fun val _ => by rw [hp val, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · rw [ite_eq_right h3]
    exact (computes_zero b).congr fun val _ => by rw [hp val, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- **Absorbing block `blk`** XORs its bits into the rate lanes. -/
theorem spec_absorb {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat} {st : State}
    {S : (Src → R) → KeccakState} {blk : Nat} (hm : MsgComputes b message M L) (hblk : blk ≤ L / 136)
    (hs : StateComputes b st fun val => laneBits (S val)) :
    Spec (Gb.absorb message st blk) b fun st' b' =>
      StateComputes b' st' fun val => laneBits (absorbInput (S val) (blockOf (M val) blk)) := by
  unfold Gb.absorb
  have ha := Spec.mapM_range (fun k => Gb.xor (st.getD k .zero) (Gb.padSrc message (Gb.rateBits * blk + k)))
    Gb.rateBits b (fun k a b' => Computes b' a fun val =>
      laneBits (S val) (k / 64) (k % 64) ^^ padBit (M val) (1088 * blk + k)) (fun _ => computes_mono _)
    (fun k hk b' he => by
      rw [state_getD, rateBits_eq]
      rw [rateBits_eq] at hk
      exact computes_xor ((hs (k / 64) (by omega) (k % 64) (mod64_lt k)).of_rowsExt he)
        (padSrc_computes (hm.of_rowsExt he) _))
  refine Spec.bind ha fun rate b1 he1 ⟨hlen1, hr⟩ => Spec.pure fun i hi z hz => ?_
  simp only [Builder.State.get]
  rw [getD_map_range_toArray _ _ _ _ (by omega), rateBits_eq]
  rw [rateBits_eq] at hlen1
  by_cases h17 : 64 * i + z < 1088
  · rw [ite_eq_left h17, toArray_getD_of_lt' (by omega)]
    refine (hr _ (by omega)).congr fun val _ => ?_
    rw [laneBits_absorbInput _ _ hi hz, decide_eq_true (show i < 17 by omega), Bool.true_and,
      bitOf_blockOf _ (by rw [hm.2.1 val]; exact hblk) (by omega), div64 hz, mod64 hz]
  · rw [ite_eq_right h17]
    refine ((hs i hi z hz).of_rowsExt he1).congr fun val _ => ?_
    rw [laneBits_absorbInput _ _ hi hz, decide_eq_false (show ¬ i < 17 by omega), Bool.false_and,
      Bool.xor_false]

/-- **One block**: absorbed, then Keccak-f. -/
theorem spec_block {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat} {st : State}
    {blk : Nat} (hm : MsgComputes b message M L) (hblk : blk ≤ L / 136)
    (hs : StateComputes b st fun val => laneBits (stateAfter (M val) blk)) :
    Spec (Gb.block message st blk) b fun st' b' =>
      StateComputes b' st' fun val => laneBits (stateAfter (M val) (blk + 1)) := by
  unfold Gb.block
  exact Spec.bind (spec_absorb hm hblk hs) fun a b1 _ ha => spec_keccakF_lanes ha

omit [CharP R 2] in
/-- The zero state computes the zero state's bits. -/
theorem zeroState_computes {M : (Src → R) → Spec.Bytes} (b : Builder) :
    StateComputes b Gb.zeroState fun val => laneBits (stateAfter (M val) 0) := by
  intro i hi z hz
  have e : Builder.State.get Gb.zeroState i z = .zero := by
    simp [Builder.State.get, Gb.zeroState, Array.getD_eq_getD_getElem?, show 64 * i + z < 1600 by omega]
  rw [e]
  exact (computes_zero b).congr fun val _ => (laneBits_zero i z).symm

/-- **The blocks**: after `k ≤ L / 136 + 1` of them, the state's sources compute the lanes of `stateAfter`. -/
theorem spec_blocks {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat}
    (hm : MsgComputes b message M L) :
    Spec ((List.range (Gb.blocks message.size)).foldlM (Gb.block message) Gb.zeroState) b fun st' b' =>
      StateComputes b' st' fun val => laneBits (stateAfter (M val) (L / 136 + 1)) := by
  have hn : Gb.blocks message.size = L / 136 + 1 := by
    simp only [Gb.blocks, hm.1, rateBits_eq]; omega
  rw [hn]
  refine Spec.foldlM_range (Gb.block message)
    (fun k st b' => RowsExt b b' ∧ StateComputes b' st fun val => laneBits (stateAfter (M val) k))
    (L / 136 + 1) Gb.zeroState b ⟨RowsExt.refl b, zeroState_computes b⟩ (fun k hk st b' ⟨he, hs⟩ => ?_)
    |>.mono fun _ _ _ h => h.2
  exact (spec_block (hm.of_rowsExt he) (by omega) hs).mono fun _ _ he' h => ⟨he.trans he', h⟩

/-- **The circuit's SHAKE256, bit by bit**: output source `k < outBits ≤ 1088` computes bit `k` of SHAKE256's final
state of `M val`. -/
theorem spec_shake256_bits {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat}
    (outBits : Nat) (hout : outBits ≤ 1088) (hm : MsgComputes b message M L) :
    Spec (Gb.shake256 message outBits) b fun out b' => out.size = outBits ∧
      ∀ k < outBits, Computes b' (out.getD k .zero) fun val => laneBits (shakeState (M val)) (k / 64) (k % 64) := by
  unfold Gb.shake256
  refine Spec.bind (spec_blocks hm) fun st b1 _ hs => Spec.pure ⟨by simp, fun k hk => ?_⟩
  rw [getD_map_range_toArray _ _ _ _ hk, state_getD]
  refine (hs _ (by omega) _ (mod64_lt k)).congr fun val _ => ?_
  rw [shakeState_eq, hm.2.1 val]

/-- **The circuit's SHAKE256 computes SHAKE256**: for `outBits = 8 n ≤ 1088`, output source `k` computes bit `k` of
`shake256 (M val) n`, SHAKE256 of the message's bytes read to `n` bytes. -/
theorem spec_shake256 {b : Builder} {message : Array Src} {M : (Src → R) → Spec.Bytes} {L : Nat}
    (n : Nat) (hn : n ≤ 136) (hm : MsgComputes b message M L) :
    Spec (Gb.shake256 message (8 * n)) b fun out b' => out.size = 8 * n ∧
      ∀ k < 8 * n, Computes b' (out.getD k .zero) fun val => bitOf (shake256 (M val) n) k :=
  (spec_shake256_bits (8 * n) (by omega) hm).mono fun _ _ _ ⟨hsize, h⟩ =>
    ⟨hsize, fun k hk => (h k hk).congr fun val _ => (bitOf_shake256 _ hn hk).symm⟩

/-- `h40 tag x`'s bit `k < 320` is bit `k` of SHAKE256's final state of `tag32 tag ‖ x`. -/
theorem bitOf_h40 (tag x : Spec.Bytes) {k : Nat} (hk : k < 320) :
    bitOf (Spec.Frame.h40 tag x) k = laneBits (shakeState (Spec.Frame.tag32 tag ++ x)) (k / 64) (k % 64) :=
  bitOf_digestBytes _ hk

end Mldsa.Shake

end
