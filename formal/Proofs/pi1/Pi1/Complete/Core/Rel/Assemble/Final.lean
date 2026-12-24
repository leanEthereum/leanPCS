-- New here: `RelationsAtT` from the used blocks' relations alone (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Value
public import Pi1.Complete.Core.Rel.Assemble.C1
public import Pi1.Complete.Glue.Flushes
public import Pi1.Complete.Phase.Count

/-!
# `RelationsAtT` from the used blocks

R2's evaluated checks are proved (`flushesAgree_eq`, `readsAgree_eq`); the constraint relation is R10's
`constraint_piece`, its value `Q_W(t)` (`hvalue_of`: `constraintValue_eq` with R3's coefficient identity).
**`relationsAtT_of_used`**: `RelationsAtT` from each used block's relation at `t`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof Pi1.Complete.Core.QuotHonest Pi1.Complete.Core.Assemble.C1
open Membership.Completeness.Novel (nov nov_congr)

/-- **The prover's `Q_W` value is R10's `qwAt`.** -/
theorem hvalue_of (trace : Trace) (program : Spec.KeccakVm.Program) (c beta gamma t : E) (heap : Array E)
    {publicInput : Bytes} (hF : TraceFacts trace program publicInput) (hD : DeployedSizes trace) :
    (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 6 0 =
      qwAt trace gamma t := by
  rw [constraintValue_eq trace program c beta gamma t heap hF hD, qwAt]
  obtain ⟨shape, hs, hsh, hslm, -⟩ := hD
  have hco := (constraint_exact_deployed hF hs hsh hslm gamma).2.2.2.2
  rw [← c2Constraint_eq] at hco
  rw [nov_congr 0 36 fun a _ ↦ hco a]
  rfl

/-- **`RelationsAtT` from the used blocks' relations.** -/
theorem relationsAtT_of_used
    (used : ∀ (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (c beta gamma t : E)
      (heap : Array E), TraceFacts trace program publicInput → ¬ BadBeta trace program (busSquares c 4) beta →
      HeapFacts trace program (eqTableE (busSquares c 4)) beta heap →
      ∀ bi ∈ trace.shape.heap.blocks.zipIdx, bi.1.leaves ≠ .unused →
        RelationHolds (hst trace program (c2At trace program c beta gamma heap))
          (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
            (mOf trace program c beta gamma t heap) bi)) :
    RelationsAtT :=
  relationsAtT_of
    { flushes := Pi1.Complete.Glue.flushesAgree_eq
      reads := Pi1.Complete.readsAgree_eq
      constraint := fun trace program _ c beta gamma t heap hF hD _ _ ↦
        constraint_piece Pi1.Complete.Glue.flushesAgree_eq Pi1.Complete.readsAgree_eq hF hD
          (c2At trace program c beta gamma heap) (busSquares c 4) beta gamma t
          (hvalue_of trace program c beta gamma t heap hF hD)
      used := used }

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.relationsAtT_of_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.relationsAtT_of_used
