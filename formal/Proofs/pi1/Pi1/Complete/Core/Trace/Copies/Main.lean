-- New here: the honest trace's `SHA3` copies.
module

public import Pi1.Complete.Core.Trace.Copies.Names
public import Pi1.Complete.Core.Trace.Copies.Qflock
public import Pi1.Complete.Core.Trace.Facts

/-!
# `SHA3`'s copies

Every lane column of every placed `SHA3` row is `q_flock`'s port word of its block plus its constant (`Copies`):

* an input lane `in_l` is its block's input port word `4l + 2` (`blockWords_in`), the block's input being the row's
  input lanes with `END_BIT` on lane 16 (`rowInput_eq`), which `keccakSlotOffset` adds back: true of every trace
  (`copy_in`);
* an output lane `out_l` is its block's output port word `4l`, Keccak-f[1600] of the block's input
  (`blockWords_out`), which is `sha3Step` of the row's input lanes: true where the output lanes step the sponge
  (`OutOk`, `copy_out`), as they do on the honest trace (`outOk_of`): an executed row by `SHA3`'s check
  (`traceRun_sha3`), a padding row by its padding (`paddingValue_in`, `paddingValue_out`).

**`copies_of`**: the honest trace has its copies; **`traceFacts_of'`**: its `TraceFacts`, given the bus alone.
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockBlock Pi1.Complete.Core
  Pi1.Complete.Core.Trace
open LeanVM.Semantics (KeccakState keccakF1600)

/-- A placed `SHA3` row's read state: its input lanes. -/
def cellsVec (trace : Trace) (i : ℕ) : KeccakState :=
  Vector.ofFn fun l ↦ (trace.cell opSha3 (9 + l.val) i).lane

/-- A row's block input, lane by lane. -/
theorem rowInput_getD (trace : Trace) (i l : ℕ) (hl : l < 25) :
    (rowInput trace i)[l]?.getD 0 =
      if l = 16 then (trace.cell opSha3 (9 + l) i).lane ^^^ endBit else (trace.cell opSha3 (9 + l) i).lane := by
  have hl' : l < Spec.Pi1.Keccak.lanes := hl
  simp only [rowInput, Array.getElem?_ofFn, hl', dite_true, Option.getD_some, colIndex_in l hl, endLane,
    Trace.cell]

theorem size_rowInput (trace : Trace) (i : ℕ) : (rowInput trace i).size = 25 := by
  simp [rowInput, Spec.Pi1.Keccak.lanes]

/-- **A row's block input** is its read state with `END_BIT` on lane 16 (`Trace::keccak_flock`). -/
theorem rowInput_eq (trace : Trace) (i : ℕ) :
    (⟨rowInput trace i, size_rowInput trace i⟩ : KeccakState) =
      (cellsVec trace i).setIfInBounds endLane (LeanVM.Semantics.Keccak.lane (cellsVec trace i) endLane ^^^ endBit) := by
  apply Vector.ext
  intro l hl
  have h1 := rowInput_getD trace i l hl
  rw [Array.getElem?_eq_getElem (by rw [size_rowInput]; exact hl), Option.getD_some] at h1
  simp only [Vector.getElem_mk]
  rw [h1]
  by_cases h16 : l = 16
  · subst h16
    simp [cellsVec, endLane, LeanVM.Semantics.Keccak.lane]
  · simp [cellsVec, endLane, h16, Ne.symm h16]

/-- `K`'s sum is the lanes' XOR. -/
theorem ofLane_add (a b : UInt64) : K.ofLane a + K.ofLane b = K.ofLane (a ^^^ b) := rfl

/-- **An input copy**, on every trace. -/
theorem copy_in (trace : Trace) (i : ℕ) (hi : i < 2 ^ trace.shape.heights.getD opSha3 0) (l : ℕ) (hl : l < 25) :
    trace.cell opSha3 (9 + l) i =
      (qflockOf trace).getD ((i <<< qflockRowBits) ||| (4 * l + 2)) 0 +
        K.ofLane (if 9 + l = 25 then endBit else 0) := by
  rw [qflockOf_getD trace i hi _ (by omega), blockWords_in _ l hl, bang_eq, rowInput_getD trace i l hl, ofLane_add]
  by_cases h16 : l = 16
  · subst h16
    simp only [↓reduceIte, show (9 + 16 = 25) from rfl, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  · have : ¬ (9 + l = 25) := by omega
    simp only [h16, this, ↓reduceIte, UInt64.xor_zero]

/-- **The output lanes step the sponge**: every placed `SHA3` row's output lanes are `sha3Step` of its input lanes. -/
def OutOk (trace : Trace) : Prop :=
  ∀ i < 2 ^ trace.shape.heights.getD opSha3 0, ∀ l < 25,
    trace.cell opSha3 (34 + l) i = K.ofLane ((sha3Step (cellsVec trace i)).toArray.getD l 0)

/-- **An output copy**, where the output lanes step the sponge. -/
theorem copy_out (trace : Trace) (hout : OutOk trace) (i : ℕ) (hi : i < 2 ^ trace.shape.heights.getD opSha3 0)
    (l : ℕ) (hl : l < 25) :
    trace.cell opSha3 (34 + l) i = (qflockOf trace).getD ((i <<< qflockRowBits) ||| (4 * l)) 0 + K.ofLane 0 := by
  have hb := blockWords_out ⟨rowInput trace i, size_rowInput trace i⟩ l hl
  simp only at hb
  rw [qflockOf_getD trace i hi _ (by omega), hb, rowInput_eq, hout i hi l hl, ofLane_add, UInt64.xor_zero, bang_eq]
  unfold sha3Step
  rw [Array.getD_eq_getD_getElem?]

/-- **`Copies` from the output lanes**: every lane column is its port word plus its constant. -/
theorem copies_of_out (trace : Trace) (hout : OutOk trace) : _root_.Pi1.Complete.Core.Trace.Copies trace := by
  intro i hi c hc slot hslot
  rw [length_sha3Columns] at hc
  rw [keccakSlot_sha3 c hc] at hslot
  rw [keccakSlotOffset_sha3 c hc]
  by_cases h1 : 9 ≤ c ∧ c < 34
  · simp only [h1, and_self, ↓reduceIte, Option.some.injEq] at hslot
    subst hslot
    obtain ⟨l, rfl⟩ : ∃ l, c = 9 + l := ⟨c - 9, by omega⟩
    rw [show 9 + l - 9 = l by omega]
    exact copy_in trace i hi l (by omega)
  · by_cases h2 : 34 ≤ c ∧ c < 59
    · simp only [h1, h2, and_self, ↓reduceIte, Option.some.injEq] at hslot
      subst hslot
      obtain ⟨l, rfl⟩ : ∃ l, c = 34 + l := ⟨c - 34, by omega⟩
      have h25 : ¬ (34 + l = 25) := by omega
      rw [show 34 + l - 34 = l by omega]
      simp only [h25, ↓reduceIte]
      exact copy_out trace hout i hi l (by omega)
    · simp [h1, h2] at hslot

end Pi1.Complete.Core.Trace.Copies

end
