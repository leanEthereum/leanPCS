-- New here: Keccak-256's single-block inputs, counted.
module

public import Pi1.Complete.Bad.Sets.Count
public import Spec.Bytes

/-!
# Single-block inputs

Keccak-256 of fewer than `136` bytes is one call of the permutation, on the padded block with zero capacity
(`blockOf`; `keccakStateWith_single`). The inputs of the blocks of `n` bytes are at most `2^(8n)`
(`cardLe_blockInput`): the bus draw hashes `120` bytes, the point draw `96`.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Spec

/-- **The permutation's input on a single block** (`absorbBlockWith` from the zero state). -/
def blockOf (data : Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
    else Keccak.lane (Vector.replicate 25 0) i

/-- **A single-block input of `n` bytes.** -/
def BlockInput (n : Nat) (x : KeccakState) : Prop := ∃ data : Bytes, data.length = n ∧ x = blockOf data

/-- **Keccak-256's state on fewer than `136` bytes** is one call of the permutation on the block. -/
theorem keccakStateWith_single {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) {data : Bytes}
    (h : data.length < 136) : keccakStateWith π data = π (blockOf data) := by
  unfold keccakStateWith
  rw [Nat.div_eq_of_lt (show data.length < KeccakHash.rate from h)]
  rfl

/-- A byte list of length `n` as `n` values below `256`. -/
theorem mem_bytesOfLength {n : Nat} {data : Bytes} (h : data.length = n) :
    data ∈ (Finset.univ : Finset (Fin n → Fin 256)).image fun f ↦ List.ofFn fun i ↦ (f i).val.toUInt8 := by
  rw [Finset.mem_image]
  refine ⟨fun i ↦ ⟨(data[i.val]'(h ▸ i.isLt)).toNat, (data[i.val]'(h ▸ i.isLt)).toNat_lt⟩,
    Finset.mem_univ _, ?_⟩
  subst h
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

/-- **At most `2^(8n)` single-block inputs of `n` bytes.** -/
theorem cardLe_blockInput (n : Nat) : CardLe (BlockInput n) (2 ^ (8 * n)) := by
  intro s hs
  classical
  have hsub : s ⊆ ((Finset.univ : Finset (Fin n → Fin 256)).image
      fun f ↦ List.ofFn fun i ↦ (f i).val.toUInt8).image blockOf := by
    intro x hx
    obtain ⟨data, hlen, rfl⟩ := hs x hx
    exact Finset.mem_image_of_mem _ (mem_bytesOfLength hlen)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_image_le.trans ?_))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
  norm_num

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.cardLe_blockInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.cardLe_blockInput

/-- info: 'Pi1.Complete.Bad.keccakStateWith_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.keccakStateWith_single
