-- New here: the honest writer before C2's commitment: C2's shape and the writer's calls.
module

public import Pi1.Complete.Phase.Flock
public import Pi1.Complete.Shapes
public import Pi1.Sound.Link.Shapes
-- The tables' column names are strings; the kernel evaluates their tests with core's bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

/-!
# The writer before `C2`'s commitment

* **`C2`'s shape** (`c2Of_chunks`): the quotients' chunks are the shape's (`chunks` of the counts the prover passes),
  so `C2`'s shape is the shape's (`c2Shape_of_c2Of`), `2^23` words at 8 signatures and `2^26` at 128, valid, its
  commitment and opening within `2^31` calls: **`front_c2Valid`** (`PhaseFacts.c2Valid`).
* **The calls** (`wcost_front`): the row counts, `C1`'s root and answer, the bus's draw, Flock's prover.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse (Always always_bind always_pure)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-! ## `C2`'s shape -/

/-- The coefficients the prover passes for a heap block's leaf quotient. -/
def leafCount (block : Block) : Nat :=
  match block.leaves with
  | .memory => 2 ^ block.r - 1
  | .bytecode => 2 ^ block.r - 1
  | .table t => tableLeafCount (KeccakVm.tables.getD t default) block.r
  | .unused => (default : Quot).count

/-- **The leaves' chunks the prover makes**, at a shape. -/
def proverLeafChunks (S : Shape) : List (Nat × List Nat) :=
  (S.heap.blocks.zipIdx.filter fun (b, _) ↦ b.leaves ≠ .unused).map fun (block, index) ↦
    (index, chunks (leafCount block))

/-- **`C2`'s chunks are the shape's.** -/
theorem c2Of_chunks {trace : Trace} {program : Spec.KeccakVm.Program} {z : Array K} {alphas : List E} {beta gamma : E}
    {c2 : C2Data} (h : c2Of trace program z alphas beta gamma = some c2) :
    c2.constraintChunks = chunks (constraintCount trace.shape) ∧
      c2.leafChunks = proverLeafChunks trace.shape := by
  unfold c2Of at h
  dsimp only at h
  obtain ⟨heap, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Option.pure_def, Option.some.injEq] at h
  subst h
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [sumParts]
  simp only [proverLeafChunks, List.map_map]
  refine List.map_congr_left fun bi hbi ↦ ?_
  obtain ⟨block, index⟩ := bi
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  unfold leafCount
  rcases hb : block.leaves with _ | _ | t | _ <;>
    simp [hb, memoryLeafQuotient, bytecodeLeafQuotient, tableLeafQuotient, prefixQuotient, quotientOn]

theorem heap_congr {s t : Shape} (h1 : s.logMemory = t.logMemory) (h2 : s.logBytecode = t.logBytecode)
    (h3 : s.heights = t.heights) : s.heap = t.heap := by
  unfold Shape.heap
  rw [h1, h2, h3]

theorem constraintCount_congr {s t : Shape} (h1 : s.logMemory = t.logMemory) (h3 : s.heights = t.heights) :
    constraintCount s = constraintCount t := by
  unfold constraintCount
  rw [h1, h3]

theorem proverLeafChunks_congr {s t : Shape} (h1 : s.logMemory = t.logMemory) (h2 : s.logBytecode = t.logBytecode)
    (h3 : s.heights = t.heights) : proverLeafChunks s = proverLeafChunks t := by
  unfold proverLeafChunks leafCount
  rw [heap_congr h1 h2 h3]

/-- `C2`'s variables the prover makes at a shape. -/
def proverC2Vars (S : Shape) : Nat :=
  (StackLayout.new (c2Columns S.heap.h (chunks (constraintCount S)) (proverLeafChunks S))).vars

/-- **`C2`'s shape is the shape's.** -/
theorem c2Shape_of_c2Of {shape : Shape} {publicInput : Bytes} {trace : Trace} (ht : TraceIn shape publicInput trace)
    {program : Spec.KeccakVm.Program} {z : Array K} {alphas : List E} {beta gamma : E} {c2 : C2Data}
    (h : c2Of trace program z alphas beta gamma = some c2) : c2Shape shape c2 = ⟨proverC2Vars shape, 1⟩ := by
  obtain ⟨h1, h2⟩ := c2Of_chunks h
  obtain ⟨e1, e2, e3, -⟩ := ht
  unfold c2Shape C2Data.layout proverC2Vars
  rw [h1, h2, constraintCount_congr e1 e3, proverLeafChunks_congr e1 e2 e3]
  rfl

set_option maxRecDepth 100000 in
theorem proverC2Vars_reference : proverC2Vars Data.reference = 26 := by
  unfold proverC2Vars proverLeafChunks leafCount
  rw [Pi1.Sound.Link.heap_reference, Pi1.Sound.vars_new, Pi1.Sound.Link.constraintCount_reference]
  decide +kernel

set_option maxRecDepth 100000 in
theorem proverC2Vars_bench8 : proverC2Vars Data.bench8 = 23 := by
  unfold proverC2Vars proverLeafChunks leafCount
  rw [Pi1.Sound.Link.heap_bench8, Pi1.Sound.vars_new, Pi1.Sound.Link.constraintCount_bench8]
  decide +kernel

theorem valid_26 : (⟨26, 1⟩ : LeanPcs.Shape).Valid := by decide

theorem commitCost_26 : commitCost ⟨26, 1⟩ ≤ 2 ^ 25 := by decide +kernel

theorem openCost_26 : openCost LeanVM.Prover.grindTries ⟨26, 1⟩ ≤ 2 ^ 31 := by decide +kernel

/-- **`C2`'s shape at the reference shapes**: valid, its commitment and opening within `2^31` calls. -/
theorem c2Shape_facts (shape : Shape) (hs : shape ∈ shapes) :
    (⟨proverC2Vars shape, 1⟩ : LeanPcs.Shape).Valid ∧ commitCost ⟨proverC2Vars shape, 1⟩ ≤ 2 ^ 31 ∧
      openCost LeanVM.Prover.grindTries ⟨proverC2Vars shape, 1⟩ ≤ 2 ^ 31 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [proverC2Vars_reference]
    exact ⟨valid_26, commitCost_26.trans (by norm_num), openCost_26⟩
  · rw [proverC2Vars_bench8]
    exact ⟨valid_23, commitCost_23.trans (by norm_num), openCost_23⟩

/-! ## The writer before `C2`'s commitment -/

/-- **`C2`'s data comes from `c2Of`.** -/
theorem front_c2 (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace) (z : Array K)
    (c1 : LeanPcs.Commitment) :
    WAlw (front Rpm.queryPermutation shape program trace z c1) fun o ↦ ∀ c2 alphas beta,
      o = some (c2, alphas, beta) → ∃ a b g, c2Of trace program z a b g = some c2 := by
  unfold front
  repeat' (first
    | with_reducible refine walw_bind_true fun _ ↦ ?_
    | with_reducible refine walw_pure ?_
    | split)
  all_goals first
    | (intro c2 alphas beta h
       cases h
       exact ⟨_, _, _, ‹c2Of _ _ _ _ _ _ = some _›⟩)
    | (intro c2 alphas beta h
       cases h)

/-- **`C2`'s shape** (`PhaseFacts.c2Valid`). -/
theorem front_c2Valid (shape : Shape) (hs : shape ∈ shapes) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (trace : Trace) (z : Array K) (c1 : LeanPcs.Commitment) (ch : KeccakChannel)
    (ht : TraceIn shape publicInput trace) :
    Always ((front Rpm.queryPermutation shape program trace z c1).run ch) fun r ↦ ∀ c2 alphas beta,
      r.1 = some (c2, alphas, beta) →
        (c2Shape shape c2).Valid ∧ commitCost (c2Shape shape c2) ≤ 2 ^ 31 ∧
          openCost LeanVM.Prover.grindTries (c2Shape shape c2) ≤ 2 ^ 31 :=
  PcsUse.Always.mono (fun r hr c2 alphas beta h ↦ by
    obtain ⟨a, b, g, hc⟩ := hr c2 alphas beta h
    rw [c2Shape_of_c2Of ht hc]
    exact c2Shape_facts shape hs) (front_c2 shape program trace z c1 ch)

/-- A deployed shape's `SHA3` height is at most `15`. -/
theorem heights_sha3_le (shape : Shape) (hs : shape ∈ shapes) : shape.heights.getD KeccakVm.opSha3 0 ≤ 15 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

/-- A deployed shape has `6` heights. -/
theorem heights_length (shape : Shape) (hs : shape ∈ shapes) : shape.heights.length = 6 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rfl

/-- **The writer before `C2`'s commitment**: the row counts, `C1`'s root and answer, the bus's draw, Flock. -/
theorem wcost_front (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace) (z : Array K)
    (c1 : LeanPcs.Commitment) (hrows : trace.shape.tableRows.length = 6) :
    WCost (front Rpm.queryPermutation shape program trace z c1)
      (1 + (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0 + 11))
      (24 + 64 + (48 * (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0) + 2160)) 0 := by
  unfold front
  refine WCost.mono (wcost_bind (wcost_forIn _ (S := 0) (W := 4) (C := 0) (fun a b ↦ ?row) _ _) fun _ ↦
    wcost_bind (wcost_sendRoot _ (le_of_eq (Pi1.Bytes.length_digestBytes _))) fun _ ↦
    wcost_bind (wcost_send _) fun _ ↦ wcost_bind (wcost_sampleWideW _) (fun bus ↦ ?tail)
      (S2 := keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0 + 11)
      (W2 := 48 * (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0) + 2160) (C2 := 0)) ?_ ?_ ?_
  case row => exact (wcost_bind (wcost_sendInteger a 4) fun _ ↦ wcost_pure _)
  case tail =>
    dsimp only
    refine WCost.mono (wcost_bind (wcost_flockProve _ _ _ (by unfold keccakR1csLogSize; omega)) (fun o ↦ ?_)
      (S2 := 0) (W2 := 0) (C2 := 0)) (by omega) (by omega) (by omega)
    rcases o with _ | _
    · exact wcost_pure _
    · dsimp only
      split
      · exact wcost_pure _
      · exact wcost_pure _
  all_goals omega

end Pi1.Complete

end
