-- New here: the rows read `A₀ z`, `B₀ z` on every block of `q_flock`, hence the lincheck's first sum.
module

public import Pi1.Complete.Core.Flock.Rows.Block
public import Pi1.Complete.Core.Flock.Lin.Holds
public import Pi1.Complete.Core.Flock.Witness.Main

/-!
# The rows on `q_flock`, and `LinInitHolds`

On every block of `q_flock`'s lanes (`FlockWitness.lanesOf`: block `o` is `blockWords (rowInput trace o)`,
`lanesOf_block`), row `s`'s `A₀` (`B₀`) columns' bits sum to bit `s` of the block of `abWords`' first (second) array
(`abFold_get`), by the prover's rows being the block's (`rows_perm`), a sum of bits being their parity's bit
(`KeccakFlock.sum_ofBool`) and one block's rows (`rowBits`); the constant column is one (`blockWords_y`): `RowsAt`
(**`rowsAt_qflock`**), hence **`linInitHolds : LinInitHolds`** (`linInitHolds_of_rows`), and Flock's completeness from
the zerocheck's first sum alone (`flockComplete_of_zcInit`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockBlock
  Pi1.Complete.Core.Trace.Copies

/-- A bit of a word, in `E`, is its `ofBool`. -/
theorem bitE_ofBool (x : UInt64) {b : ℕ} (hb : b < 64) :
    bitE x b = Lv42.Protocol.ProductCircuit.ofBool E (x.toBitVec.getLsbD b) := by
  unfold bitE Lv42.Protocol.ProductCircuit.ofBool
  by_cases h : x.toBitVec.getLsbD b = true
  · rw [ite_eq_left ((shift_and_one_iff x b hb).mpr h), h]; rfl
  · rw [ite_eq_right (fun h' ↦ h ((shift_and_one_iff x b hb).mp h')), Bool.eq_false_of_ne_true h]; rfl

theorem zBit_eq (trace : Trace) {o c : ℕ} (ho : o < FlockWitness.blockCount trace) (hc : c < 2 ^ 17) :
    zBit (FlockWitness.lanesOf trace) o c =
      bitE ((blockWords (rowInput trace o))[c / 64]?.getD 0) (c % 64) := by
  unfold zBit
  rw [bang_eq, FlockWitness.lanesOf_get trace ho (show c / 64 < 2048 by omega)]

theorem abBit_fst (trace : Trace) {o s : ℕ} (ho : o < FlockWitness.blockCount trace) (hs : s < 2 ^ 17) :
    zBit (abWords (FlockWitness.lanesOf trace)).1 o s =
      bitE ((blockAB (blockWords (rowInput trace o))).1[s / 64]?.getD 0) (s % 64) := by
  unfold zBit
  have hm : o < (FlockWitness.lanesOf trace).size / 2048 := by
    rw [FlockWitness.lanesOf_size]; omega
  rw [bang_eq, FlockWitness.abWords_eq,
    (FlockWitness.abFold_get _ _ o hm (s / 64) (by omega)).1, FlockWitness.lanesOf_block trace ho,
    FlockWitness.blockAB_eq]

theorem abBit_snd (trace : Trace) {o s : ℕ} (ho : o < FlockWitness.blockCount trace) (hs : s < 2 ^ 17) :
    zBit (abWords (FlockWitness.lanesOf trace)).2 o s =
      bitE ((blockAB (blockWords (rowInput trace o))).2[s / 64]?.getD 0) (s % 64) := by
  unfold zBit
  have hm : o < (FlockWitness.lanesOf trace).size / 2048 := by
    rw [FlockWitness.lanesOf_size]; omega
  rw [bang_eq, FlockWitness.abWords_eq,
    (FlockWitness.abFold_get _ _ o hm (s / 64) (by omega)).2, FlockWitness.lanesOf_block trace ho,
    FlockWitness.blockAB_eq]

/-- A row's list summed against a block's bits is the bit of its parity. -/
theorem sum_row (trace : Trace) {o : ℕ} (ho : o < FlockWitness.blockCount trace) (L : List KeccakFlock.Pos) :
    ((L.map Fin.val).map (zBit (FlockWitness.lanesOf trace) o)).sum =
      Lv42.Protocol.ProductCircuit.ofBool E (KeccakFlock.parity (betaOf (blockWords (rowInput trace o))) L) := by
  rw [← KeccakFlock.sum_ofBool, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  have hp : p.val < 2 ^ 17 := p.isLt
  simp only [Function.comp_apply]
  rw [zBit_eq trace ho hp, bitE_ofBool _ (Nat.mod_lt _ (by norm_num))]
  rfl

/-- **The rows read `A₀ z` and `B₀ z` on every block of `q_flock`.** -/
theorem rowsAt_qflock (trace : Trace) :
    RowsAt ((qflockOf trace).map (·.lane)) (abWords ((qflockOf trace).map (·.lane))).1
      (abWords ((qflockOf trace).map (·.lane))).2 (sha3H trace) := by
  intro o ho
  have ho' : o < FlockWitness.blockCount trace := ho
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
  · have hperm := ((rows_perm s hs).1.map (zBit (FlockWitness.lanesOf trace) o)).sum_eq
    change ((rowA s).map (zBit (FlockWitness.lanesOf trace) o)).sum =
      zBit (abWords (FlockWitness.lanesOf trace)).1 o s
    rw [hperm, sum_row trace ho', abBit_fst trace ho' hs, bitE_ofBool _ (Nat.mod_lt _ (by norm_num)),
      (rowBits _ (s / 64) (s % 64) (Nat.mod_lt _ (by norm_num))).1]
    rfl
  · have hperm := ((rows_perm s hs).2.map (zBit (FlockWitness.lanesOf trace) o)).sum_eq
    change ((rowB s).map (zBit (FlockWitness.lanesOf trace) o)).sum =
      zBit (abWords (FlockWitness.lanesOf trace)).2 o s
    rw [hperm, sum_row trace ho', abBit_snd trace ho' hs, bitE_ofBool _ (Nat.mod_lt _ (by norm_num)),
      (rowBits _ (s / 64) (s % 64) (Nat.mod_lt _ (by norm_num))).2]
    rfl
  · change zBit (FlockWitness.lanesOf trace) o 64 = 1
    rw [zBit_eq trace ho' (by norm_num), show (64 : ℕ) / 64 = 4 * 0 + 1 from rfl,
      blockWords_y _ 0 (by norm_num), bitE_ofBool _ (by norm_num)]
    rfl

/-- **`LinInitHolds`**: the lincheck's first sum on every trace's `q_flock`. -/
theorem linInitHolds : LinInitHolds := linInitHolds_of_rows fun trace _ ↦ rowsAt_qflock trace

/-- **Flock's completeness in the glue's form**, given the zerocheck's first sum (`ZcInitHolds`). -/
theorem flockComplete_of_zcInit (hZ : ZcInitHolds) : Glue.FlockComplete :=
  flockComplete_of qflockSize hZ linInitHolds

end Pi1.Complete.FlockCore.RowsProof

end

/-- info: 'Pi1.Complete.FlockCore.RowsProof.rowsAt_qflock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.rowsAt_qflock

/-- info: 'Pi1.Complete.FlockCore.RowsProof.linInitHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.linInitHolds

/-- info: 'Pi1.Complete.FlockCore.RowsProof.flockComplete_of_zcInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.flockComplete_of_zcInit
