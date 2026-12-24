-- New here: a Merkle node's hash is one call, on a block of its children's bytes, never the bus draw's.
module

public import Pi1.Complete.Bad.Bus.Unique.Root
public import LeanVM.Pcs.Zk.Lanes320

/-!
# A node's call

leanPCS hashes a Merkle node's two children (`pairMsg`, `80` bytes) by SHAKE256-320 in one call of the permutation
(**`pairCall`**): its input's rate holds the children's bytes, then the suffix byte `0x1F`, zeros and `0x80`; its
digest is the digest part of the call's output. So the input's windows at `0` and `40` (`windowAt`) are the children's
bytes (**`windowAt_pair`**), and it is never the bus draw's block, a Keccak-256 block of a `120`-byte message, whose
byte `120` is the padding's `0x01` (**`pairCall_ne_blockOf`**). A digest's bytes are its digest part's
(**`digestBytes_symm`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Sound.Rate

/-- **A digest's bytes** are its digest part's. -/
theorem digestBytes_symm (v : Common.DigestBytes320) : digestBytes (pcsKit.digest.symm v) = v.toList := by
  have h := LeanPcs.Zk.toList_digest320 (digest320Equiv.symm v)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  rfl

/-- The padded bytes of a node's message: the message, `0x1F`, zeros, `0x80`. -/
def pairPad (m : Spec.Bytes) : Spec.Bytes := m ++ [0x1F] ++ List.replicate 54 0 ++ [0x80]

theorem length_pairPad {m : Spec.Bytes} (hm : m.length = 80) : (pairPad m).length = 136 := by
  simp [pairPad, hm]

/-- The bytes of a block made from `136` bytes. -/
theorem toBytes_ofBytes {P : List UInt8} (hP : P.length = 136) : (KBlock.ofBytes P).toBytes = P := by
  unfold KBlock.toBytes KBlock.ofBytes
  rw [Vector.toList_ofFn, Vector.toList_ofFn]
  refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn, hP]) fun i h1 h2 ↦ ?_
  rw [List.getElem_append]
  split_ifs with hi
  · rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
  · rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn] at hi ⊢; omega)]
    congr 1
    simp only [List.length_ofFn] at hi ⊢
    omega

/-- **The blocks of a node's message**: one, its padded bytes. -/
theorem shakeBlocks_pair {m : Spec.Bytes} (hm : m.length = 80) :
    shakeBlocks m = [Common.regroup (KBlock.ofBytes (pairPad m))] := by
  have ht : tagPadBytes (m ++ [shakeTag]) = pairPad m := by
    rw [tagPadBytes, tagSplit_concat (by decide)]
    unfold padBytesWith
    simp only [hm]
    rfl
  rw [shakeBlocks, pcsKit_pad, Common.padding320_pad, ht]
  obtain ⟨b, bs, hb⟩ : ∃ b bs, pairPad m = b :: bs := by
    rcases h : pairPad m with _ | ⟨b, bs⟩
    · have := length_pairPad hm; rw [h] at this; simp at this
    · exact ⟨b, bs, rfl⟩
  have hl : (b :: bs).length = 136 := by rw [← hb]; exact length_pairPad hm
  rw [hb, toBlocks, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), toBlocks]
  rfl

/-- The zero state's rate XOR a block is the block. -/
theorem rxor_zero (B : Common.KBlock320) : Common.rxor pcsKit.iv.1 B = B := by
  refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
  · show (Vector.replicate 40 0 ^^^ B.1)[i] = B.1[i]
    rw [getElem_xor_vector _ _ _ hi]
    simp
  · show (Vector.replicate 96 0 ^^^ B.2)[i] = B.2[i]
    rw [getElem_xor_vector _ _ _ hi]
    simp

/-- **A node's hash is one call**: its input's rate is the message's padded bytes, its digest the call's output's
digest part. -/
theorem pairCall (g : KeccakState → KeccakState) {m : Spec.Bytes} (hm : m.length = 80) :
    ∃ c, shakeCalls g m = [c] ∧ Spec.rateBytes c = pairPad m ∧
      Id.run (shake256_320With (pureP g) m) = pcsKit.digest.symm (digestPart (g c)) := by
  refine ⟨pcsKit.state.symm (Common.absorb pcsKit.iv (Common.regroup (KBlock.ofBytes (pairPad m)))), ?_, ?_, ?_⟩
  · rw [shakeCalls, shakeBlocks_pair hm, spongeInputs_cons]
    rfl
  · rw [rateBytes_state_symm]
    show rateOf (Common.rxor pcsKit.iv.1 _) = _
    rw [rxor_zero, rateOf]
    have h := toList_regroup_symm (Common.regroup (KBlock.ofBytes (pairPad m)))
    rw [Equiv.symm_apply_apply] at h
    rw [← h]
    exact toBytes_ofBytes (length_pairPad hm)
  · rw [shake_eq, shakeBlocks_pair hm, spongeEnd_cons, spongeEnd_nil, kitAt_eq]
    rfl

/-- **The windows of a node's call** are its two children's bytes. -/
theorem windowAt_pair {c : KeccakState} {m : Spec.Bytes} (hm : m.length = 80) (hc : Spec.rateBytes c = pairPad m) :
    windowAt c 0 = m.take 40 ∧ windowAt c 40 = (m.drop 40).take 40 := by
  unfold windowAt
  rw [hc, pairPad]
  refine ⟨?_, ?_⟩
  · simp [List.take_append, hm]
  · simp [List.drop_append, hm]

/-- **The rate of a one-block Keccak-256 input** is its message's padded block. -/
theorem rateBytes_blockOf {data : Spec.Bytes} (h : data.length < rate) :
    Spec.rateBytes (blockOf data) = padBlock data := by
  have hlen : (padBlock data).length = 8 * 17 := by
    unfold padBlock
    simp only [List.length_modify, List.length_append, List.length_replicate]
    have hr : rate = 136 := rfl
    omega
  have h1 : (List.range 17).map (Keccak.lane (blockOf data)) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (padBlock data) i := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact lane_blockOf data i (by simpa using h1)
  have h2 : Spec.rateBytes (blockOf data) =
      LeanVM.RpmVcv.lanesBytes ((List.range 17).map (Keccak.lane (blockOf data))) := by
    unfold Spec.rateBytes LeanVM.RpmVcv.lanesBytes
    rw [List.flatMap_map]
  rw [h2, h1, LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ _ hlen]

/-- Byte `120` of a one-block Keccak-256 input of a `120`-byte message is the padding's `0x01`. -/
theorem getD_blockOf_120 {msg : Spec.Bytes} (hl : msg.length = 120) :
    (Spec.rateBytes (blockOf msg)).getD 120 0 = 1 := by
  rw [rateBytes_blockOf (by rw [hl]; decide)]
  unfold padBlock
  have hr : rate = 136 := rfl
  simp only [hl, hr, List.getD_eq_getElem?_getD, List.getElem?_modify]
  simp [hl, padFirst]

/-- Byte `120` of a node's padded message is zero. -/
theorem getD_pairPad_120 {m : Spec.Bytes} (hm : m.length = 80) : (pairPad m).getD 120 0 = 0 := by
  simp [pairPad, List.getD_eq_getElem?_getD, hm]

/-- **A node's call is never the bus draw's block**: byte `120` differs. -/
theorem pairCall_ne_blockOf {c : KeccakState} {m msg : Spec.Bytes} (hm : m.length = 80) (hl : msg.length = 120)
    (hc : Spec.rateBytes c = pairPad m) : c ≠ blockOf msg := by
  intro h
  have h1 := getD_blockOf_120 hl
  rw [← h, hc, getD_pairPad_120 hm] at h1
  exact absurd h1 (by decide)

end Pi1.Complete.Bad

end
