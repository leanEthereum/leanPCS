-- New here: `RelationsAtT` from the used blocks' relations alone (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Value
public import Pi1.Complete.Core.Rel.Assemble.Used.Table
public import Pi1.Complete.Core.Rel.Assemble.C1
public import Pi1.Complete.Glue.Flushes
public import Pi1.Complete.Phase.Count

/-!
# `RelationsAtT`

R2's evaluated checks are proved (`flushesAgree_eq`, `readsAgree_eq`); the constraint relation is R10's
`constraint_piece`, its value `Q_W(t)` (`hvalue_of`: `constraintValue_eq` with R3's coefficient identity); each used
block's relation is `memory_rel`, `bytecode_rel` or `table_rel` (`used_rel`). **`relationsAtT : RelationsAtT`**.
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

/-- A used block's deployed facts. -/
theorem usedFacts_of {trace : Trace} (hD : DeployedSizes trace) {b : Block} (hb : b ∈ trace.shape.heap.blocks)
    (hu : b.leaves ≠ .unused) : UsedFacts trace b := by
  obtain ⟨shape, hs, hsh, hslm, hslb⟩ := hD
  have heq := heap_congr hsh hslm hslb
  obtain ⟨hh2, hh30, hblk⟩ := deployed_heap hs
  rw [← heq] at hh2 hh30 hblk
  obtain ⟨hal, hr, hr'⟩ := hblk b hb
  obtain ⟨hr2, hr25⟩ := hr' hu
  have hsz := deployed_sizes hs
  have hd : tDigits trace.shape = max trace.shape.heap.h (trace.shape.constraintVars + 4) + 2 := rfl
  exact ⟨by omega, hal, hr, hr2, hr25, by omega, by rw [hslm, hslb]; exact hsz.1,
    logBytecode_le_tDigits (by rw [hslm, hslb]; exact hsz.2)⟩

/-- **Every used block's relation holds** on the honest stacks. -/
theorem used_rel (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (c beta gamma t : E)
    (heap : Array E) (hF : TraceFacts trace program publicInput) (hD : DeployedSizes trace)
    (_hb : ¬ BadBeta trace program (busSquares c 4) beta)
    (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) :
    ∀ bi ∈ trace.shape.heap.blocks.zipIdx, bi.1.leaves ≠ .unused →
      RelationHolds (hst trace program (c2At trace program c beta gamma heap))
        (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
          (mOf trace program c beta gamma t heap) bi) := by
  rintro ⟨b, i⟩ hbi hu
  have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
  have U := usedFacts_of hD hbm hu
  cases hk : b.leaves with
  | memory => exact memory_rel Pi1.Complete.readsAgree_eq hF hH hbi hk U t
  | bytecode => exact bytecode_rel Pi1.Complete.readsAgree_eq hF hH hbi hk U t
  | table o => exact table_rel Pi1.Complete.Glue.flushesAgree_eq hF hH hbi hk U t
  | unused => exact absurd hk hu

/-- **`RelationsAtT`**: on a trace with its facts at a deployed shape's sizes and a non-degenerate `β`, `c2Of`
succeeds and every relation at `t` holds on the honest stacks, at every `c, γ, t`. -/
theorem relationsAtT : RelationsAtT :=
  relationsAtT_of
    { flushes := Pi1.Complete.Glue.flushesAgree_eq
      reads := Pi1.Complete.readsAgree_eq
      constraint := fun trace program _ c beta gamma t heap hF hD _ _ ↦
        constraint_piece Pi1.Complete.Glue.flushesAgree_eq Pi1.Complete.readsAgree_eq hF hD
          (c2At trace program c beta gamma heap) (busSquares c 4) beta gamma t
          (hvalue_of trace program c beta gamma t heap hF hD)
      used := used_rel }

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.relationsAtT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.relationsAtT
