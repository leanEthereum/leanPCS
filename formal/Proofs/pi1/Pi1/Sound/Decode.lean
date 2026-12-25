-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Stack
public import Pi1.Sound.End
import KeccakVmProofs.KeccakArith.ASound
public import KeccakVmProofs.KeccakArith.WitnessOf

/-!
# The witness decoded from `C1`'s words, and the first link

**`decode`**: the Keccak VM's witness `C1`'s words name at a deployment. Its memory is read off `C1`'s memory
columns (word `i` the limbs `MEM_LO, MEM_HI, MEM_TOP` at `ω_i`, each column in basis `B`: the memory image
`KeccakArith.kvSoundness`'s trace has), at the shape's `2^logMemory` words; its number of steps is the number of
steps after which the deployment's program, run on that memory from `(1, 1)`, halts at `(finalPc, 1)` (unique: the
machine stops at `finalPc`; it needs the program, which the extractor is given), `0` if it never does. The row counts
are not needed: the memory columns do not depend on them.

**`kvHolds_decode`** (the first link): at a deployment in scope, round `0`'s relation `RelK` on `C1`'s words gives a
valid execution: `Spec.KeccakVm.KvHolds program publicInput (decode deployment bytes words)`, through
`KeccakArith.kvSoundness` (the Keccak VM's relation has a valid execution whose memory is the stack's) and `Bridge`'s
conversions, given the sizes admissible (`KeccakArith.Admissible`).
-/

@[expose] public section

namespace Pi1.Sound

open Spec LeanVM.Parameters Security.Pi1
open KeccakVm.KeccakIsa (Col kappa memCol blocks stackOrder)

/-- The memory's log-size a shape gives the Keccak VM (at least one: two cells). -/
def logMemoryOf (shape : Spec.Pi1.Shape) : ℕ := max shape.logMemory 1

/-- **Memory word `i`** read off a `C1` stack: the limbs `MEM_LO, MEM_HI, MEM_TOP` at `ω_i`, each column's basis-`B`
coefficients its block of `C1`. -/
def memoryWord (shape : Spec.Pi1.Shape) (stack : ℕ → K) (i : ℕ) : E :=
  let limb := fun k ↦ Pi1.Stack.basisValue (Pi1.Stack.c1Block (Pi1.Stack.c1Layout shape) stack (.memory k))
    (logMemoryOf shape) i
  E.ofLimbs (limb 0) (limb 1) (limb 2)

/-- **The memory** `C1`'s words name: `2^logMemory` words. -/
def decodeMemory (shape : Spec.Pi1.Shape) (stack : ℕ → K) : Array E :=
  Array.ofFn (n := 2 ^ logMemoryOf shape) fun i ↦ memoryWord shape stack i.val

open Classical in
/-- **The halting step count** of a program on a memory: the steps after which it halts at `(finalPc, 1)`, `0` if it
never does. -/
noncomputable def haltingSteps (program : Spec.KeccakVm.Program) (logMemory : ℕ) (memory : Array E) : ℕ :=
  if h : ∃ n, Spec.KeccakVm.run program logMemory memory n Spec.KeccakVm.State.initial =
      some (Spec.KeccakVm.State.final program) then Nat.find h else 0

/-- **The witness decoded from `C1`'s words** at a deployment: the memory `C1`'s memory columns hold, the shape's
log-size, the halting step count. -/
noncomputable def decode : Decode := fun deployment _ words ↦
  let memory := decodeMemory deployment.shape (Pi1.Stack.stackOf words)
  ⟨logMemoryOf deployment.shape, memory, haltingSteps deployment.program (logMemoryOf deployment.shape) memory⟩

/-! ## The first link -/

section Link

variable {deployment : Deployment} {publicInput : Bytes} {counts : List ℕ}

/-- The trace's memory is `C1`'s: the Keccak VM's stack read off `C1` has `decodeMemory` as its memory image. -/
theorem imageOf_kvStack (hp : deployment.program.Valid) (w : Vector K (2 ^ (c1Shape deployment.shape).n))
    (hκ : logMemoryOf deployment.shape ≤ Lv42.Parameters.maxLogMem) :
    let prog := KeccakVmProofs.progOf deployment.program hp
    let s := sizesAt deployment counts
    let q := Pi1.Stack.kvStack prog s deployment.shape (Pi1.Stack.stackOf w)
    (Lv42.Arithmetization.imageOf (KeccakArith.witnessOf prog s q).data).1 = logMemoryOf deployment.shape ∧
      ∀ i (_ : i < 2 ^ logMemoryOf deployment.shape) (h' : i < 2 ^ (Lv42.Arithmetization.imageOf
        (KeccakArith.witnessOf prog s q).data).1),
        (Lv42.Arithmetization.imageOf (KeccakArith.witnessOf prog s q).data).2 ⟨i, h'⟩ =
          memoryWord deployment.shape (Pi1.Stack.stackOf w) i := by
  intro prog s q
  have hrows :
      Lv42.Arithmetization.memRows (KeccakArith.witnessOf prog s q).data = KeccakArith.imageRows prog s q := by
    simp [KeccakArith.witnessOf, Lv42.Arithmetization.memRows, KeccakArith.dataOf]
  have hsz : (KeccakArith.imageRows prog s q).size = 2 ^ logMemoryOf deployment.shape := by
    simp [KeccakArith.imageRows, s, sizesAt, Pi1.Stack.sizesOf, logMemoryOf]
  have h1 : (Lv42.Arithmetization.imageOf (KeccakArith.witnessOf prog s q).data).1 = logMemoryOf deployment.shape := by
    simp only [Lv42.Arithmetization.imageOf, hrows, hsz, Nat.log_pow (by norm_num : 1 < 2)]
    exact min_eq_left hκ
  refine ⟨h1, fun i hi h' ↦ ?_⟩
  simp only [Lv42.Arithmetization.imageOf, hrows]
  have hi' : i < (KeccakArith.imageRows prog s q).size := by rw [hsz]; exact hi
  rw [Array.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  have hc : ∀ k : Fin 4, KeccakArith.cell prog s q (memCol k) ⟨i, hi⟩ =
      Pi1.Stack.basisValue (Pi1.Stack.c1Block (Pi1.Stack.c1Layout deployment.shape) (Pi1.Stack.stackOf w)
        (.memory k.val)) (logMemoryOf deployment.shape) i := fun k ↦ by
    refine (Pi1.Stack.column_kvStack prog s deployment.shape _ (memCol k) _).trans ?_
    simp only [memCol, Pi1.Stack.kvColumn, Vector.getElem_ofFn]
    rfl
  simp only [KeccakArith.imageRows, Array.getElem_ofFn]
  show E.ofLimbs (KeccakArith.cell prog s q (memCol 0) ⟨i, hi⟩) (KeccakArith.cell prog s q (memCol 1) ⟨i, hi⟩)
    (KeccakArith.cell prog s q (memCol 2) ⟨i, hi⟩) = _
  rw [hc 0, hc 1, hc 2]
  rfl

/-- **The first link**: at a deployment whose program is in scope, round `0`'s relation on `C1`'s words, at sizes
the Keccak VM admits, gives a valid execution of the program on the public input: the decoded witness. -/
theorem kvHolds_decode_of_admissible (hval : deployment.Valid) (bytes : Bytes)
    (w : Vector K (2 ^ (c1Shape deployment.shape).n)) (h : RelK deployment publicInput counts ⟨_, w⟩)
    (hadm : ∀ hp : deployment.program.Valid,
      KeccakArith.Admissible (KeccakVmProofs.progOf deployment.program hp) (sizesAt deployment counts)) :
    Spec.KeccakVm.KvHolds deployment.program publicInput (decode deployment bytes w) := by
  obtain ⟨-, hp, hkv⟩ := h
  set prog := KeccakVmProofs.progOf deployment.program hp
  set s := sizesAt deployment counts
  set q := Pi1.Stack.kvStack prog s deployment.shape (Pi1.Stack.stackOf w)
  have hadm' := hadm hp
  have hsafe : KeccakVm.SentinelSafe prog := (KeccakVmProofs.sentinelSafe_iff _ hp).mp hval.2.1
  obtain ⟨t, hrep, hvalid⟩ := KeccakArith.kvSoundness prog s q KeccakVmProofs.flock hadm' hsafe hkv
  have hW := KeccakVmProofs.kvHolds_of_validExecution deployment.program hp publicInput hvalid
  have hκ : logMemoryOf deployment.shape ≤ Lv42.Parameters.maxLogMem := hadm'.2.1
  obtain ⟨h1, h2⟩ := imageOf_kvStack (counts := counts) hp w hκ
  -- The decoded memory is the trace's.
  have hlog : (KeccakVmProofs.witnessOf t).logMemory = logMemoryOf deployment.shape := by
    show t.κ = _
    rw [← hrep.κ_eq]
    exact h1
  have hmem : (KeccakVmProofs.witnessOf t).memory = decodeMemory deployment.shape (Pi1.Stack.stackOf w) := by
    have hκt : t.κ = logMemoryOf deployment.shape := hlog
    show Array.ofFn t.image = _
    unfold decodeMemory
    apply Array.ext
    · simp only [Array.size_ofFn, hκt]
    · intro i hi1 hi2
      simp only [Array.getElem_ofFn]
      have hit : i < 2 ^ t.κ := by simpa using hi1
      rw [← hrep.image_eq i hit]
      exact h2 i (by simpa using hi2) _
  -- The decoded witness is the trace's but for its steps, the halting count.
  obtain ⟨hp', hv⟩ := hW
  show Spec.KeccakVm.KvHolds _ _ ⟨logMemoryOf deployment.shape, decodeMemory deployment.shape (Pi1.Stack.stackOf w),
    haltingSteps deployment.program (logMemoryOf deployment.shape)
      (decodeMemory deployment.shape (Pi1.Stack.stackOf w))⟩
  rw [← hmem, ← hlog]
  have hex : ∃ n, Spec.KeccakVm.run deployment.program (KeccakVmProofs.witnessOf t).logMemory
      (KeccakVmProofs.witnessOf t).memory n Spec.KeccakVm.State.initial =
        some (Spec.KeccakVm.State.final deployment.program) := ⟨_, hv.2⟩
  refine ⟨hp', hv.1, ?_⟩
  show Spec.KeccakVm.run _ _ _ (haltingSteps _ _ _) _ = _
  unfold haltingSteps
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-! ## The sizes are admissible -/

open KeccakVm.KeccakIsa (columns height) in
/-- **The Keccak VM's blocks fill at most their bounds**: its stack's total height is at most the columns' heights
bounded column by column. -/
theorem total_le (prog : KeccakVm.Program) (s : Lv42.Protocol.LeanIsa.Sizes) (H : Fin 9 → ℕ)
    (hH : ∀ j, height prog s j ≤ H j) : (blocks prog s).total ≤ (columns.map fun c ↦ 2 ^ H c.1).sum := by
  rw [Lv42.Protocol.Blocks.total_eq_sum]
  have e : ∑ b : Fin (blocks prog s).n, 2 ^ (blocks prog s).size b =
      ((stackOrder prog s).map fun c ↦ 2 ^ kappa prog s c).sum := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [e]
  show ((columns.mergeSort _).map fun c ↦ 2 ^ kappa prog s c).sum ≤ _
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  exact List.sum_le_sum fun c _ ↦ Nat.pow_le_pow_right (by norm_num) (hH c.1)

/-- The heights the Keccak VM's tables take at most at a shape: the memory's, the bytecode's, `QFLOCK`'s `11 + h_SHA3`,
then the tables' heights. -/
def heightBound (shape : Spec.Pi1.Shape) : Fin 9 → ℕ
  | ⟨0, _⟩ => logMemoryOf shape
  | ⟨1, _⟩ => shape.logBytecode
  | ⟨2, _⟩ => 11 + shape.heights.getD 5 0
  | ⟨j + 3, _⟩ => shape.heights.getD j 0

open KeccakVm.KeccakIsa (columns height) in
/-- At the reference shapes the bounded columns fill at most `2^28` words. -/
theorem columns_le : ∀ shape ∈ shapes, (columns.map fun c ↦ 2 ^ heightBound shape c.1).sum ≤ 2 ^ 28 := by
  intro shape hs
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide +kernel

open KeccakVm.KeccakIsa (height) in
/-- **The sizes are admissible** at a reference shape, for a program in scope and row counts that fit the shape. -/
theorem admissible_of_fit (hd : deployment.shape ∈ shapes) (hval : deployment.Valid)
    (hfit : CountsFit deployment.shape counts) (hp : deployment.program.Valid) :
    KeccakArith.Admissible (KeccakVmProofs.progOf deployment.program hp) (sizesAt deployment counts) := by
  have hh : ∀ j < 6, deployment.shape.heights.getD j 0 ≤ 16 := by
    simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h <;> rw [h] <;> decide
  have hm : 16 ≤ logMemoryOf deployment.shape ∧ logMemoryOf deployment.shape ≤ 20 := by
    simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h <;> rw [logMemoryOf, h] <;> decide
  have hτ : ∀ j : Fin 6, (sizesAt deployment counts).τ j ≤ deployment.shape.heights.getD j 0 := fun j ↦
    Nat.clog_le_of_le_pow (hfit.2 j.val j.isLt)
  refine ⟨hm.1, hm.2.trans (by decide), fun j ↦ ?_, ?_⟩
  · exact (hfit.2 j.val j.isLt).trans (Nat.pow_le_pow_right (by norm_num) ((hh j.val j.isLt).trans (by decide)))
  · refine max_le (Nat.clog_le_of_le_pow ((total_le _ _ (heightBound deployment.shape) fun j ↦ ?_).trans
      (columns_le _ hd))) (by decide)
    match j with
    | ⟨0, _⟩ => exact le_rfl
    | ⟨1, _⟩ => exact hval.2.2.le
    | ⟨2, _⟩ => exact Nat.add_le_add_left (hτ 5) 11
    | ⟨j + 3, h⟩ => exact hτ ⟨j, by omega⟩

/-- **The first link** at the reference shapes: round `0`'s relation on `C1`'s words gives a valid execution of a
program in scope on the public input, the decoded witness. -/
theorem kvHolds_decode (hd : deployment.shape ∈ shapes) (hval : deployment.Valid) (bytes : Bytes)
    (w : Vector K (2 ^ (c1Shape deployment.shape).n)) (h : RelK deployment publicInput counts ⟨_, w⟩) :
    Spec.KeccakVm.KvHolds deployment.program publicInput (decode deployment bytes w) :=
  kvHolds_decode_of_admissible hval bytes w h (admissible_of_fit hd hval h.1)

end Link

end Pi1.Sound

end

/-- info: 'Pi1.Sound.kvHolds_decode_of_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.kvHolds_decode_of_admissible

/-- info: 'Pi1.Sound.admissible_of_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.admissible_of_fit

/-- info: 'Pi1.Sound.kvHolds_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.kvHolds_decode
