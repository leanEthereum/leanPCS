/-
  LeanPcs.Protocol.Compile.Rom.Encoding

  The Merkle node inputs of the compiled verifier at any digest width are injective, and the
  capacity of a uniform Keccak state takes a given value with a small probability.
-/

module

public import Common.FieldLaws
public import LeanPcs.Protocol.Compile.Prog
public import LeanPcs.Protocol.HashKit
import LeanVM.Protocol.KeccakHash
public import LeanPcs.Field
import LeanVM.Protocol.FieldOracle
import LeanVM.Semantics.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanVM.Protocol.Compile.Rom.Encoding
public import LeanVM.Protocol.OpenPruned

/-!
# Encodings and uniformity for the random-oracle theorem

The random-oracle theorem of the compiled verifier (`LeanPcs.Protocol.Compile.Rom.SoundG`) reads
the oracles' log back into the verifier's operations, and averages over one fresh answer at a
time. Both rest on facts about the encodings of `LeanVM.Protocol.Compile.run`. Most of them are
upstream's, in `LeanVM.Protocol.Compile.Rom`, such as the bytes of the words, the permutation
inputs (`LeanVM.Protocol.Compile.Rom.duplexOf`) and the uniformity of the challenge and of the
proof of work. This module adds the facts below, at any digest width `w`.

* A Merkle node's input is its two children (`pairInput_inj`). `chunkAt w o x` is the `8 w` bytes
  at offset `o` of an input, and the children of a Merkle node sit at offsets `0` and `8 w`.
* The seed's input carries the IV in its first lanes (`laneDigest`).
* The capacity of a uniform state takes a given value with probability at most `2^-n`, `n ≤ 576`
  (`sum_capOf_div_le_pow`).
-/

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile.Rom
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanPcs.Field
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

@[expose] public section

/-! ## Lengths and injectivity of the byte encodings -/

section Digests

variable {w : ℕ}

/-- Digests are read back from their bytes. -/
theorem Merkle.digestBytes_injective : Function.Injective (Merkle.digestBytes (w := w)) :=
  fun a b h ↦ Vector.toList_inj.mp
    (flatMap_inj_of_length wordBytes_length wordBytes_injective (by simp) h)

/-- The bytes of a Merkle node's two children, left then right: what its hash reads. -/
abbrev nodeBytes (a b : Digest w) : Bytes := Merkle.digestBytes a ++ Merkle.digestBytes b

/-- The input of a Merkle node: two digests. -/
theorem pairInput_inj {a b a' b' : Digest w}
    (h : Merkle.digestBytes a ++ Merkle.digestBytes b =
      Merkle.digestBytes a' ++ Merkle.digestBytes b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := List.append_inj h
    (by rw [Merkle.digestBytes_length, Merkle.digestBytes_length])
  exact ⟨Merkle.digestBytes_injective h1, Merkle.digestBytes_injective h2⟩

/-- The `8 w` bytes at offset `o` of an input. -/
def chunkAt (w o : ℕ) (x : Bytes) : Bytes := (x.drop o).take (8 * w)

theorem chunkAt_zero_append (c : Digest w) (b : Bytes) :
    chunkAt w 0 (Merkle.digestBytes c ++ b) = Merkle.digestBytes c := by
  simp [chunkAt, Merkle.digestBytes_length]

theorem chunkAt_width_append (c c' : Digest w) (b : Bytes) :
    chunkAt w (8 * w) (Merkle.digestBytes c ++ (Merkle.digestBytes c' ++ b)) =
      Merkle.digestBytes c' := by
  simp [chunkAt, Merkle.digestBytes_length]

/-- A Merkle node's input, whatever follows it, holds its left child at `0`. -/
theorem chunkAt_zero_node (c c' : Digest w) (b : Bytes) :
    chunkAt w 0 (nodeBytes c c' ++ b) = Merkle.digestBytes c := by
  rw [nodeBytes, List.append_assoc]
  exact chunkAt_zero_append c _

/-- A Merkle node's input, whatever follows it, holds its right child at `8 w`. -/
theorem chunkAt_width_node (c c' : Digest w) (b : Bytes) :
    chunkAt w (8 * w) (nodeBytes c c' ++ b) = Merkle.digestBytes c' := by
  rw [nodeBytes, List.append_assoc]
  exact chunkAt_width_append c c' b

end Digests

/-! ## Permutation inputs -/

/-- The first `w` lanes of a state, as a digest (the IV of the seed's input). -/
def laneDigest {w : ℕ} (t : KeccakState) : Digest w := Vector.ofFn fun i ↦ LeanVM.Semantics.Keccak.lane t i

/-! ## Cardinalities -/

/-- A digest of `w` words takes `2^(64 w)` values. -/
theorem card_digest (w : ℕ) : Fintype.card (Digest w) = 2 ^ (64 * w) := card_vec w _

/-! ## Averages through an equivalence -/

/-- **The capacity of a uniform state takes a given value with probability at most `2^-n`**, for
`n ≤ 576` (exactly `2^-576`). -/
theorem sum_capOf_div_le_pow (c : Fin 9 → UInt64) {n : ℕ} (hn : n ≤ 576) :
    (∑ u : KeccakState, Rom.ind (Rom.capOf u = c)) / Fintype.card KeccakState ≤ 2⁻¹ ^ n := by
  have h := sum_snd_div capEquiv fun c' ↦ Rom.ind (c' = c)
  simp only [capEquiv_snd] at h
  rw [h]
  have h1 : ∑ c' : Fin 9 → UInt64, Rom.ind (c' = c) ≤ 1 :=
    sum_ind_le_one fun u u' hu hu' ↦ hu.trans hu'.symm
  have hcard : (Fintype.card (Fin 9 → UInt64) : ℝ≥0∞) = 2 ^ 576 := by
    rw [Fintype.card_fun, Fintype.card_fin, card_uint64, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (∑ c' : Fin 9 → UInt64, Rom.ind (c' = c)) / Fintype.card (Fin 9 → UInt64)
      ≤ 1 / 2 ^ 576 := by rw [hcard]; gcongr
    _ ≤ 2⁻¹ ^ n := by
      rw [one_div, ← ENNReal.inv_pow]
      exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hn)

end

end LeanPcs.Protocol.Compile.Rom
