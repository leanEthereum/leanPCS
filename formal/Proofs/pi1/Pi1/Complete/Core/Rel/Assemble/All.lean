-- New here: `RelationsAtT` from its pieces (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Heap

/-!
# The relations at `t`, assembled

`honestRelations` is `heapRelationsE` after `mainRelsE` (`mem_heapRelationsE`: a relation is one of `mainRelsE`'s,
the heap's value, the tree, the root, a block's, or the constraint chunks'). **`relationsAtT_of`**: `RelationsAtT`
from `Pieces`. On a trace with its facts and a non-degenerate `β`, the heap is made with its facts (R1's
`heapOf_check`), so `c2Of` is `c2Data` (`c2Of_eq`, every quotient fitting); every relation then holds:

* `mainRelsE`'s but the constraint relation: R2's `mainRels_holds'`; the constraint relation: a piece;
* the heap's value and the constraint chunks' value: R2's `heapValue_rel`, `constraintChunks_rel`;
* the tree (`tree_rel'`, R5's exact tree quotient), the root (`root_rel`), each unused block (`unused_rel`);
* each used block: a piece.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof
open Membership.Completeness.Novel (nov)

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

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.mem_heapRelationsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.mem_heapRelationsE
