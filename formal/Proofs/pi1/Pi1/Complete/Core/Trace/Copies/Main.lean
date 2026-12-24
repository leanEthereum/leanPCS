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
  rw [Pi1.Ids.sha3Columns_length] at hc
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

section Honest

variable {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}

/-- The trace's indices are the machine's address search, and the machine's run reaches the final state. -/
theorem env_facts (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true) :
    MemIndexed (envOf shape program witness) shape.logMemory ∧ CodeIndexed (envOf shape program witness) ∧
      run (envOf shape program witness).program shape.logMemory (envOf shape program witness).memory witness.steps
        State.initial = some (State.final program) := by
  have hfit' := hfit
  simp only [Fits, Bool.and_eq_true, beq_iff_eq] at hfit'
  obtain ⟨⟨⟨hlb, hlm⟩, -⟩, -⟩ := hfit'
  obtain ⟨⟨-, hlb32⟩, ⟨-, hlm32, -, -, -⟩, hrun⟩ := hv
  have hext : ∀ x, x ≤ max shape.logMemory shape.logBytecode →
      (gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0 (2 ^ x) = gPowers (2 ^ x) :=
    fun x hx ↦ gPowers_extract (Nat.pow_le_pow_right (n := 2) (by norm_num) hx)
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, ?_⟩
  · show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
      (2 ^ shape.logMemory)))[a.lane]? = _
    rw [hext _ (le_max_left _ _)]
    exact powerIndex_gPowers (show shape.logMemory ≤ 32 by rw [← hlm]; exact hlm32) a
  · show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
      (2 ^ shape.logBytecode)))[a.lane]? = gLog? program.logSize a
    rw [hext _ (le_max_right _ _), hlb]
    exact powerIndex_gPowers (show shape.logBytecode ≤ 32 by rw [← hlb]; exact hlb32) a
  · rw [← hlm]; exact hrun

/-- **The honest trace's output lanes step the sponge**: an executed row by `SHA3`'s check, a padding row by its
padding. -/
theorem outOk_of (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    {trace : Trace} (htr : traceOf shape program publicInput witness = some trace) : OutOk trace := by
  obtain ⟨sf, hsf, hof, hc, hshape⟩ := traceOf_some hv hfit (Pi1.Complete.Core.Trace.length_of_traceOf htr)
  rw [hof, Option.some.injEq] at htr
  subst htr
  obtain ⟨hmi, hci, hrun⟩ := env_facts hv hfit
  have hinv : Sha3Inv sf := traceRun_sha3 hmi hci _ _ _ _ _ hrun rfl rfl hsf (fun r hr ↦ by
    simp [startOf, Array.getD_eq_getD_getElem?, opSha3, nTables] at hr)
  have hp : PowOk (envOf shape program witness) := powOk_of (N := 2 ^ max shape.logMemory shape.logBytecode) rfl
  have hok : StateOk shape.logMemory shape.logBytecode sf :=
    traceRun_ok hp _ _ _ ⟨by simp [startOf], by simp [startOf], by simp [startOf],
      fun t r hr ↦ by simp [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hr; split at hr <;>
        simp at hr⟩ hsf
  obtain ⟨hn, -, -, -⟩ := hok
  have hheights : (traceOfState shape program publicInput witness sf).shape.heights = shape.heights := by
    rw [hshape, ← heights_of_fits hfit]; rfl
  have hsizeT : shape.heights.getD opSha3 0 = log2Ceil (sf.rows.getD opSha3 #[]).size := by
    have ht' : opSha3 < sf.rows.size := by rw [hn]; decide
    rw [← heights_of_fits hfit, ← hc, List.map_map, List.getD_eq_getElem _ _ (by simpa using ht')]
    simp [Array.getD, ht']
  have hrowsle : (sf.rows.getD opSha3 #[]).size ≤ 2 ^ shape.heights.getD opSha3 0 := by
    rw [hsizeT]; exact le_two_pow_log2Ceil _
  have hcell : ∀ c < 86, ∀ i < 2 ^ shape.heights.getD opSha3 0,
      (traceOfState shape program publicInput witness sf).cell opSha3 c i =
        match (rowAt (sf.rows.getD opSha3 #[]).size (shape.heights.getD opSha3 0)).getD i none with
        | some k => ((sf.rows.getD opSha3 #[]).getD k #[]).getD c 0
        | none => paddingValue opSha3 c := by
    intro c hc i hi
    have hcw : c < (tables.getD opSha3 default).width := by rw [sha3_table.2.1]; exact hc
    unfold Trace.cell
    rw [show (traceOfState shape program publicInput witness sf).tables.getD opSha3 #[] =
        placeTable opSha3 (shape.heights.getD opSha3 0) (sf.rows.getD opSha3 #[]) by
      simp [traceOfState, Array.getD, opSha3, nTables], cell_placeTable _ hcw hi]
    rfl
  intro i hi l hl
  rw [hheights] at hi
  have hvec : ∀ v : KeccakState, (∀ m < 25,
      (traceOfState shape program publicInput witness sf).cell opSha3 (9 + m) i = K.ofLane (v.toArray.getD m 0)) →
      cellsVec (traceOfState shape program publicInput witness sf) i = v := by
    intro v hv
    apply Vector.ext
    intro m hm
    simp only [cellsVec, Vector.getElem_ofFn, hv m hm]
    simp [Array.getD_eq_getD_getElem?, hm]
  rw [hcell (34 + l) (by omega) i hi]
  split
  · next k hk =>
    have hk' : k < (sf.rows.getD opSha3 #[]).size := rowAt_lt hrowsle hk
    have hrow : Sha3RowOk ((sf.rows.getD opSha3 #[]).getD k #[]).toList := by
      apply hinv
      simp only [Array.getD, hk', dite_true]
      exact Array.getElem_mem_toList hk'
    have hin : cellsVec (traceOfState shape program publicInput witness sf) i =
        inLanesOf ((sf.rows.getD opSha3 #[]).getD k #[]).toList := by
      apply hvec
      intro m hm
      rw [hcell (9 + m) (by omega) i hi, hk]
      simp [inLanesOf, Array.getD_eq_getD_getElem?, hm]
    rw [hin, arr_getD_eq, hrow l hl]
  · next hk =>
    have hin : cellsVec (traceOfState shape program publicInput witness sf) i = Vector.replicate 25 0 := by
      apply hvec
      intro m hm
      rw [hcell (9 + m) (by omega) i hi, hk, paddingValue_in m hm]
      simp [Array.getD_eq_getD_getElem?, hm]
      rfl
    rw [hin, paddingValue_out l hl]
    rfl

/-- **`SHA3`'s copies on the honest trace**. -/
theorem copies_of (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    {trace : Trace} (htr : traceOf shape program publicInput witness = some trace) :
    _root_.Pi1.Complete.Core.Trace.Copies trace :=
  copies_of_out trace (outOk_of hv hfit htr)

/-- **The honest trace's facts, given the bus alone**: for a valid execution fitting a valid shape, `traceOf`'s
trace satisfies `TraceFacts` once its bus balances. -/
theorem traceFacts_of' (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (hval : shape.validate = true) {trace : Trace} (htr : traceOf shape program publicInput witness = some trace)
    (hbus : BusBalanced trace program) : TraceFacts trace program publicInput :=
  traceFacts_of hv hfit hval htr (copies_of hv hfit htr) hbus

end Honest

end Pi1.Complete.Core.Trace.Copies

end

/-- info: 'Pi1.Complete.Core.Trace.Copies.copies_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.copies_of

/-- info: 'Pi1.Complete.Core.Trace.Copies.traceFacts_of'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Copies.traceFacts_of'
