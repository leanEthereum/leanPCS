-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Mldsa.Fips204.Shake
public import Spec.LeanPcs.Verifier
public import Mldsa.Shake.Sponge
public import Base.Keccak.Sponge

/-!
# The circuit's SHAKE256 is FIPS 204's `H`

`Mldsa.Shake.shake256 data n` (the circuit's SHAKE256, `n ≤ 136` bytes: the rate after the last block of leanPCS's
`shakeStateWith` at Keccak-f[1600]) is `Spec.Mldsa.Fips204.shake256 data n`, FIPS 204's `H(data, n)` (FIPS 202's
sponge at rate 136): the two states are one (`spongeState_rate256`), and FIPS's first output block is the rate's
136 bytes, lanes little-endian (`outputBlock_eq_rateBytes`).
-/

@[expose] public section

namespace Mldsa.Fips

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open Spec.Mldsa.Fips204 (absorb rate256 spongeState)

/-- Absorbing at rate 136 is leanPCS's SHAKE256 absorption. -/
theorem absorb_rate256 : ∀ (n : Nat) (state : KeccakState) (data : Spec.Bytes),
    absorb rate256 n state data = Id.run (Spec.LeanPcs.shakeAbsorbWith Spec.keccakPerm n state data)
  | 0, _, _ => rfl
  | n + 1, state, data => by
    rw [absorb, absorb_rate256 n]
    rfl

/-- **ML-DSA's SHAKE256 state is leanPCS's**. -/
theorem spongeState_rate256 (data : Spec.Bytes) :
    spongeState rate256 data = Id.run (Spec.LeanPcs.shakeStateWith Spec.keccakPerm data) :=
  absorb_rate256 _ _ _

/-- FIPS's first output block of a state is its rate's bytes (`Spec.rateBytes`). -/
theorem outputBlock_eq_rateBytes (s : KeccakState) :
    Spec.Mldsa.Fips204.outputBlock 136 s = Spec.rateBytes s := by
  have hlen : (Spec.rateBytes s).length = 136 := by
    simp [Spec.rateBytes, List.length_flatMap, wordBytes]
  apply List.ext_getElem
  · rw [hlen]
    simp [Spec.Mldsa.Fips204.outputBlock]
  · intro i h1 h2
    have hi : i < 136 := by rw [hlen] at h2; exact h2
    have e := Base.Keccak.flatMap_chunk_getD (fun j ↦ wordBytes (LeanVM.Semantics.Keccak.lane s j))
      (fun _ ↦ by simp [wordBytes]) 17 i (by omega)
    simp only [List.getD_eq_getElem?_getD] at e
    rw [← Spec.rateBytes, List.getElem?_eq_getElem h2, Option.getD_some] at e
    rw [e]
    simp only [Spec.Mldsa.Fips204.outputBlock, List.getElem_map, List.getElem_range, wordBytes,
      List.getElem?_map, List.getElem?_range (show i % 8 < 8 by omega), Option.map_some, Option.getD_some]

/-- **The circuit's SHAKE256 is FIPS 204's `H`**: `Mldsa.Shake.shake256 data n = H(data, n)`, `n ≤ 136`. -/
theorem shake256_eq_fips (data : Spec.Bytes) {n : Nat} (hn : n ≤ 136) :
    Mldsa.Shake.shake256 data n = Spec.Mldsa.Fips204.shake256 data n := by
  unfold Mldsa.Shake.shake256 Mldsa.Shake.shakeState Spec.Mldsa.Fips204.shake256 Spec.Mldsa.Fips204.xof
  rw [← spongeState_rate256]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rfl
  · have hb : (n + Spec.Mldsa.Fips204.rate256 - 1) / Spec.Mldsa.Fips204.rate256 = 1 := by
      simp only [Spec.Mldsa.Fips204.rate256]
      omega
    rw [hb, Spec.Mldsa.Fips204.squeezeBlocks, Spec.Mldsa.Fips204.squeezeBlocks, List.append_nil]
    exact congrArg (List.take n) (outputBlock_eq_rateBytes _).symm

end Mldsa.Fips

end
