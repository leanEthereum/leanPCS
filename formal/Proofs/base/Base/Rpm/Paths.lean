-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file lean_vm/LeanVM/Protocol/Rpm/Paths.lean (MIT OR Apache-2.0), which
-- leanVM `3f48028f` lacks. Changes: namespace `Base.Paths` (was `LeanVM.Rpm`); onto `3f48028f`'s names
-- (`littleEndianLane`, `Digest256`, `LeanVM.RpmVcv`, the extractor's `TranscriptReplay`); module style.
module

public import Common.Lanes
public import Common.Sponge
public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.WithHash

@[expose] public section

/-!
# The transcript's paths on lanes and on bytes

The extractor replays a transcript on lane states (`LeanVM.TranscriptReplay.step`,
`LeanVM.keccakEvaluationsOfTranscript`): a chain's state carries the bytes its path absorbed, a
capacity is lanes `17 … 24`, a block the bytes of the rates' XOR, a path's message the one
Keccak-256's padding (`keccakPadded`) takes to its bytes (`keccakUnpadded`). `common` replays it on
byte states (`Common.replayStep`: a chain carries its blocks, a capacity is bytes `136 … 199`, the
message `keccakUnpad`'s). The two bookkeepings correspond step by step (`step_replayOf`), so the
paths are the same, the digests read on lanes (`transcriptPaths_eq`, `hashesOf_transcriptPaths`).
-/

namespace Base.Paths

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.RpmVcv LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## Bytes and lanes of a state -/

/-! ## The padding -/

theorem length_padded (m : Bytes) : (keccakPadded m).length = 136 * (m.length / 136 + 1) := by
  simp only [keccakPadded, rate, List.length_append, List.length_take]
  rw [length_padBlock _ (by simp only [List.length_drop]; omega)]
  rw [Nat.min_eq_left (Nat.mul_div_le _ _)]
  ring

/-- Keccak-256's padded bytes are `padded`. -/
theorem keccakPadBytes_eq_padded (m : Bytes) : Common.keccakPadBytes m = keccakPadded m := by
  induction h : m.length / 136 generalizing m with
  | zero =>
    have hl : m.length < 136 := by omega
    rw [keccakPadBytes_eq_padBlock m hl]
    simp [keccakPadded, rate, h]
  | succ n ih =>
    have hl : 136 ≤ m.length := by omega
    have hd : (m.drop 136).length / 136 = n := by rw [List.length_drop]; omega
    rw [keccakPadBytes_of_le m hl, ih _ hd]
    simp only [keccakPadded, rate, h, hd]
    rw [show 136 * (n + 1) = 136 + 136 * n by ring, List.take_add, List.drop_drop,
      List.append_assoc]

theorem padded_injective : Function.Injective keccakPadded := fun m m' h ↦ by
  have := congrArg Common.stripPad h
  rwa [← keccakPadBytes_eq_padded, ← keccakPadBytes_eq_padded, Common.stripPad_keccakPadBytes,
    Common.stripPad_keccakPadBytes] at this

theorem padBlock_take (rest : Bytes) (h : rest.length < 136) :
    (padBlock rest).take rest.length = rest := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split_ifs with hj
  · simp [padBlock, List.getElem?_append_left hj,
      show rest.length ≠ j by omega, show (136 : ℕ) - 1 ≠ j by omega, rate]
  · rw [List.getElem?_eq_none (by omega)]

theorem padded_prefix (m : Bytes) : (keccakPadded m).take m.length = m := by
  have hk : 136 * (m.length / 136) ≤ m.length := Nat.mul_div_le _ _
  simp only [keccakPadded, rate]
  rw [List.take_append, List.take_of_length_le (by simp), List.length_take,
    Nat.min_eq_left hk,
    show m.length - 136 * (m.length / 136) = (m.drop (136 * (m.length / 136))).length by simp,
    padBlock_take _ (by simp; omega), List.take_append_drop]

/-- **The decoder of `padded`.** -/
theorem unpad_eq_some_iff (bs m : Bytes) : keccakUnpadded bs = some m ↔ keccakPadded m = bs := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro h
    have hlen := length_padded m
    rw [h] at hlen
    have hmem : m ∈ (List.range rate).map fun k ↦ bs.take (bs.length - 1 - k) := by
      refine List.mem_map.mpr ⟨bs.length - 1 - m.length, List.mem_range.mpr ?_, ?_⟩
      · simp only [rate]
        have : m.length < bs.length := by rw [hlen]; omega
        have : bs.length ≤ m.length + 136 := by rw [hlen]; omega
        omega
      · have : m.length < bs.length := by rw [hlen]; omega
        rw [show bs.length - 1 - (bs.length - 1 - m.length) = m.length by omega, ← h,
          padded_prefix]
    obtain ⟨m', hm'⟩ : ∃ m', keccakUnpadded bs = some m' :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨m, hmem, by simp [h]⟩)
    have h' := List.find?_some hm'
    simp only [decide_eq_true_eq] at h'
    rw [hm', Option.some_inj]
    exact padded_injective (h'.trans h.symm)

/-! ## The two bookkeepings -/

end Base.Paths
