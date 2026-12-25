-- New here: `RelationsAtT` from its pieces (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Fits
import Base.Facts
public import Pi1.Complete.Core.Rel.Values.Check
public import Pi1.Complete.Core.Rel.Values.Tuple

/-!
# The relations at `t`, assembled

`honestRelations` is `heapRelationsE` after `mainRelsE` (`mem_heapRelationsE`: a relation is one of `mainRelsE`'s,
the heap's value, the tree, the root, a block's, or the constraint chunks'). **`relationsAtT_of`**: `RelationsAtT`
from `Pieces`. On a trace with its facts and a non-degenerate `β`, the heap is made with its facts
(`HeapProof.heapOf_check`), so `c2Of` is `c2Data` (`c2Of_eq`, every quotient fitting); every relation then holds:

* `mainRelsE`'s but the constraint relation: `Values.mainRels_holds'`; the constraint relation: a piece;
* the heap's value and the constraint chunks' value: `Values.heapValue_rel`, `Values.constraintChunks_rel`;
* the tree (`tree_rel'`, the exact tree quotient), the root (`root_rel`), each unused block (`unused_rel`);
* each used block: a piece.
-/

@[expose] public section

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof
open Base.Novel (nov)

/-! ## The relations' list -/

/-- The relation a heap block adds (`heapBlockStepE`'s push). -/
def blockRel (h : Nat) (active w : List E) (m : MainRels) (bi : Block × Nat) : Relation E :=
  ((heapBlockStepE h active w m (#[], #[]) bi).1).getD 0 default

theorem heapBlockStepE_fst (h : Nat) (active w : List E) (m : MainRels) (rels : Array (Relation E))
    (lc : Array (Nat × List Nat)) (bi : Block × Nat) :
    (heapBlockStepE h active w m (rels, lc) bi).1 = rels.push (blockRel h active w m bi) := by
  obtain ⟨b, i⟩ := bi
  unfold blockRel heapBlockStepE
  dsimp only
  split <;> simp

theorem mem_foldl_blocks (h : Nat) (active w : List E) (m : MainRels) :
    ∀ (l : List (Block × Nat)) (acc : Array (Relation E) × Array (Nat × List Nat)) (r : Relation E),
      r ∈ (l.foldl (heapBlockStepE h active w m) acc).1 → r ∈ acc.1 ∨ ∃ bi ∈ l, r = blockRel h active w m bi
  | [], _, _, hr => Or.inl hr
  | bi :: l, (rels, lc), r, hr => by
    rw [List.foldl_cons] at hr
    have hstep : heapBlockStepE h active w m (rels, lc) bi =
        (rels.push (blockRel h active w m bi), (heapBlockStepE h active w m (rels, lc) bi).2) := by
      rw [← heapBlockStepE_fst h active w m rels lc bi]
    rw [hstep] at hr
    rcases mem_foldl_blocks h active w m l _ r hr with h1 | ⟨bj, hbj, rfl⟩
    · rcases Array.mem_push.mp h1 with h2 | rfl
      · exact Or.inl h2
      · exact Or.inr ⟨bi, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨bj, List.mem_cons_of_mem _ hbj, rfl⟩

/-- **A relation of `heapRelationsE`**: one before it, the heap's value, the tree, the root, a block's, or the
constraint chunks'. -/
theorem mem_heapRelationsE (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) (r : Relation E)
    (hr : r ∈ (heapRelationsE shape active weights beta w m rels).1) :
    r ∈ rels ∨ r = ⟨[term .heap (w.take shape.heap.h) 1], m.heapValue⟩ ∨
      r = ⟨[term .heap ((w.drop 1).take shape.heap.h) w[1]!,
        term .heap ((w.take shape.heap.h).set 0 ((w.take shape.heap.h)[0]! + 1)) (w[1]! * m.heapValue),
        term (.treeQuotient 0) (w.take shape.heap.h) w[shape.heap.h]!,
        term (.treeQuotient 1) [] (w[shape.heap.h]! * w[shape.heap.h]!)], 0⟩ ∨
      r = ⟨[term .heap ((List.range shape.heap.h).map fun l ↦ if l = 0 then (1 : E) else 0)
        (beta + weights[0]! * sepState + weights[1]! + weights[2]!)],
        beta + weights[0]! * sepState + weights[1]! * gpow (2 ^ shape.logBytecode - 1) + weights[2]!⟩ ∨
      (∃ bi ∈ shape.heap.blocks.zipIdx, r = blockRel shape.heap.h active w m bi) ∨
      r = ⟨quotientTermsE .constraintQuotient (chunks (constraintCount shape)) w 1, m.constraintValue⟩ := by
  unfold heapRelationsE at hr
  dsimp only at hr
  rcases Array.mem_push.mp hr with hr | rfl
  · rcases mem_foldl_blocks _ active w m _ _ r hr with hr | hr
    · simp only [Array.mem_push] at hr
      rcases hr with ((hr | hr) | hr) | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ## The honest values' fields -/

theorem heapValue_of (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    (mainRelsE shape publicWords alphas weights beta gamma t w vals).heapValue =
      (vals.drop (Spec.KeccakVm.tables.map tableReadsE).sum).getD 5 0 := by
  unfold mainRelsE; dsimp only

/-- The constraint value is entry `6` of the values after the tables' reads. -/
theorem constraintValue_of (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E)
    (w vals : List E) :
    (mainRelsE shape publicWords alphas weights beta gamma t w vals).constraintValue =
      (vals.drop (Spec.KeccakVm.tables.map tableReadsE).sum).getD 6 0 := by
  unfold mainRelsE; dsimp only

section Final

variable (trace : Trace) (program : Spec.KeccakVm.Program) (c beta gamma t : E) (heap : Array E)

/-- The honest `C2` from the heap. -/
abbrev c2At : C2Data := c2Data trace program (qflockOf trace) (busSquares c 4) beta gamma heap

/-- `mainRelsE` on the honest values. -/
def mOf : MainRels :=
  mainRelsE trace.shape (publicWords trace.publicInput) (busSquares c 4) (UniStatement.eqKernel (busSquares c 4)).toList
    beta gamma t (digitsAt trace.shape t)
    (valuesAt trace (c1Of trace) (setupOf trace program) (c2At trace program c beta gamma heap) (busSquares c 4) beta t)

/-- The active rows' vanishing values at `t`. -/
def activeOf : List E :=
  ((countBitsE trace.shape.heights (countsE trace.shape)).zip trace.shape.heights).map fun (bs, r) ↦
    activeVanishingFromBitsE (digitsAt trace.shape t) bs r

theorem honestRelations_eq :
    honestRelations trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta gamma t =
      (heapRelationsE trace.shape (activeOf trace t) (UniStatement.eqKernel (busSquares c 4)).toList beta
        (digitsAt trace.shape t) (mOf trace program c beta gamma t heap)
        (mOf trace program c beta gamma t heap).relations).1.toList := rfl

/-- The values after the tables' reads are the `seven` values. -/
theorem seven_eq_drop (hR : readsAgree = true) :
    ((valuesAt trace (c1Of trace) (setupOf trace program) (c2At trace program c beta gamma heap) (busSquares c 4)
      beta t).drop (Spec.KeccakVm.tables.map tableReadsE).sum) =
      seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t := by
  rw [drop_valuesAt hR, seven, digitsAt_eq]

end Final

/-! ## The pieces -/

/-- **What `RelationsAtT` still takes**: the evaluated checks (`flushesAgree`, `readsAgree`), the constraint relation
at `t` (`AtT.constraint_holds_reads`: `C1`'s reads at `t`, the chunks' value), and each used block's relation at `t`
(the exact leaf quotients with the leaf identity at `t`). -/
structure Pieces : Prop where
  flushes : flushesAgree = true
  reads : readsAgree = true
  constraint : ∀ (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (c beta gamma t : E)
    (heap : Array E), TraceFacts trace program publicInput → DeployedSizes trace →
    ¬ BadBeta trace program (busSquares c 4) beta →
    HeapFacts trace program (eqTableE (busSquares c 4)) beta heap →
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (constraintRelationE trace.shape (mOf trace program c beta gamma t heap).parts (publicWords trace.publicInput)
        gamma t (digitsAt trace.shape t)
        ((seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 6 0))
  used : ∀ (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (c beta gamma t : E)
    (heap : Array E), TraceFacts trace program publicInput → DeployedSizes trace →
    ¬ BadBeta trace program (busSquares c 4) beta →
    HeapFacts trace program (eqTableE (busSquares c 4)) beta heap →
    ∀ bi ∈ trace.shape.heap.blocks.zipIdx, bi.1.leaves ≠ .unused →
      RelationHolds (hst trace program (c2At trace program c beta gamma heap))
        (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
          (mOf trace program c beta gamma t heap) bi)

/-- `busSquares c n` has length `n`. -/
theorem length_busSquares (c : E) (n : Nat) : (busSquares c n).length = n := by simp [busSquares]

/-- A deployed shape's memory and bytecode sizes. -/
theorem deployed_sizes {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    shape.logMemory ≤ shape.logBytecode + 4 ∧ shape.logBytecode ≤ shape.logMemory + 6 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

/-- The bytecode's size is below the digits of `t` the verifier takes. -/
theorem logBytecode_le_digitCount {s : Shape} (h : s.logBytecode ≤ s.logMemory + 6) : s.logBytecode ≤ digitCount s := by
  unfold digitCount Shape.constraintVars
  have := Base.le_foldl_max s.heights s.logMemory
  omega

/-- **The root's two state prints**: the bus's weights at the state's separator are `statePrint` at `1` and at
`g^(2^lb - 1)`. -/
theorem root_prints (c beta : E) (lb : ℕ) :
    beta + (UniStatement.eqKernel (busSquares c 4)).toList[0]! * sepState +
        (UniStatement.eqKernel (busSquares c 4)).toList[1]! + (UniStatement.eqKernel (busSquares c 4)).toList[2]! =
      statePrint (eqTableE (busSquares c 4)) beta 1 ∧
    beta + (UniStatement.eqKernel (busSquares c 4)).toList[0]! * sepState +
        (UniStatement.eqKernel (busSquares c 4)).toList[1]! * gpow (2 ^ lb - 1) +
        (UniStatement.eqKernel (busSquares c 4)).toList[2]! =
      statePrint (eqTableE (busSquares c 4)) beta (gpow (2 ^ lb - 1)) := by
  have hW : (UniStatement.eqKernel (busSquares c 4)).toList = (eqTableE (busSquares c 4)).toList := by
    rw [uniEqKernel_eq]
  refine ⟨?_, ?_⟩
  · rw [hW, getElem!_toList, getElem!_toList, getElem!_toList, statePrint, mul_one]
  · rw [hW, getElem!_toList, getElem!_toList, getElem!_toList, statePrint]

/-- **An unused block's relation holds**: its one heap term, at the block's mixed point, has value one. -/
theorem unusedBlock_rel {trace : Trace} {program : Spec.KeccakVm.Program} {c beta gamma : E} {heap : Array E}
    (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) (hh : trace.shape.heap.h ≤ 32) {b : Block}
    (i : ℕ) (hbm : b ∈ trace.shape.heap.blocks) (hu : b.leaves = .unused) (hal : 2 ^ b.r ∣ b.position)
    (hr : b.r ≤ trace.shape.heap.h) (t : E)
    (hdig : ∀ l < trace.shape.heap.h, (digitsAt trace.shape t).getD l 0 = QuotientSecurity.sq^[l] t) :
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
        (mOf trace program c beta gamma t heap) (b, i)) := by
  have hrel : blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
      (mOf trace program c beta gamma t heap) (b, i) =
      ⟨[term .heap (mixedAt trace.shape.heap.h b.r b.position (digitsAt trace.shape t)) 1], 1⟩ := by
    unfold blockRel heapBlockStepE mixedAt
    simp [hu]
  rw [hrel]
  exact unused_rel trace program (qflockOf trace) (busSquares c 4) beta gamma heap hH hh hbm hu hal hr t
    fun l hl ↦ by rw [list_getElem!_eq_getD]; exact hdig l (by omega)

/-- **`RelationsAtT` from its pieces.** -/
theorem relationsAtT_of (P : Pieces) : RelationsAtT := by
  intro trace program publicInput hF hD c beta gamma t hb
  have hD' := hD
  obtain ⟨shape, hs, hsh, hslm, hslb⟩ := hD
  have hheapEq := heap_congr hslm hslb hsh
  obtain ⟨hh2, hh30, hblk⟩ := deployed_heap hs
  rw [← hheapEq] at hh2 hh30 hblk
  have hsz := deployed_sizes hs
  have hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4 := by rw [hslm, hslb]; exact hsz.1
  have hlb : trace.shape.logBytecode ≤ digitCount trace.shape :=
    logBytecode_le_digitCount (by rw [hslm, hslb]; exact hsz.2)
  obtain ⟨heap, hheap, hroot, hH⟩ := heapOf_check trace program publicInput hF (busSquares c 4) beta hb
  refine ⟨c2At trace program c beta gamma heap,
    c2Of_eq trace program _ _ beta gamma hheap hroot (fits_of hF ⟨shape, hs, hsh, hslm, hslb⟩ hH), ?_⟩
  intro r hr
  rw [honestRelations_eq] at hr
  have hlen : (digitsAt trace.shape t).length = digitCount trace.shape := by
    unfold digitsAt digitCount; rw [length_digitsE]
  have hdig : ∀ l < trace.shape.heap.h, (digitsAt trace.shape t).getD l 0 = QuotientSecurity.sq^[l] t :=
    fun l hl ↦ getD_digitsE t (by unfold digitCount at hlen; omega)
  have hheapV : (mOf trace program c beta gamma t heap).heapValue =
      (nov 0 trace.shape.heap.h (heapCoeff trace heap)).eval t := by
    unfold mOf
    rw [heapValue_of, seven_eq_drop trace program c beta gamma t heap P.reads, seven, sevenOf_getD5,
      ← c2_column]
    exact heap_read trace program _ _ beta gamma heap _ t hdig
  rcases mem_heapRelationsE _ _ _ _ _ _ _ r (Array.mem_toList_iff.mp hr) with h | h | h | h | ⟨bi, hbi, rfl⟩ | h
  · -- `mainRelsE`'s relations
    rcases mainRels_holds' trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta gamma t
      P.flushes (length_busSquares c 4) hlm (by rw [hlen]; exact hlb) r h with h' | h'
    · exact h'
    · rw [h']
      exact P.constraint trace program publicInput c beta gamma t heap hF hD' hb hH
  · -- the heap's value
    rw [h]
    have hv : (mOf trace program c beta gamma t heap).heapValue =
        (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 5 0 := by
      unfold mOf
      rw [heapValue_of, seven_eq_drop trace program c beta gamma t heap P.reads]
    rw [hv]
    exact heapValue_rel trace program _ (busSquares c 4) beta t
  · -- the tree
    rw [h]
    exact tree_rel' trace program (qflockOf trace) (busSquares c 4) beta gamma heap hH hh2 hh30 t _ hheapV
  · -- the root
    rw [h, (root_prints c beta trace.shape.logBytecode).1, (root_prints c beta trace.shape.logBytecode).2]
    exact root_rel trace program (qflockOf trace) (busSquares c 4) beta gamma heap hH (by omega) hb
  · -- a block's relation
    obtain ⟨b, i⟩ := bi
    have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
    by_cases hu : b.leaves = .unused
    · obtain ⟨hal, hr, -⟩ := hblk b hbm
      exact unusedBlock_rel hH (by omega) i hbm hu hal hr t hdig
    · exact P.used trace program publicInput c beta gamma t heap hF hD' hb hH (b, i) hbi hu
  · -- the constraint chunks
    rw [h]
    have hv : (mOf trace program c beta gamma t heap).constraintValue =
        (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 6 0 := by
      unfold mOf
      rw [constraintValue_of, seven_eq_drop trace program c beta gamma t heap P.reads]
    rw [hv]
    refine constraintChunks_rel trace program _ (busSquares c 4) beta t ?_
    simp only [c2At, c2Data, c2ConstraintChunks, c2Constraint, sumParts]

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.relationsAtT_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.relationsAtT_of

/-- info: 'Pi1.Complete.Core.Assemble.mem_heapRelationsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.mem_heapRelationsE
