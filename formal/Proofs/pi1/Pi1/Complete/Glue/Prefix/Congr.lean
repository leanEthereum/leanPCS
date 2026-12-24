-- New here: the verifier's pure relations depend on a shape only through its heights and logarithms.
module

public import Pi1.Complete.Glue.Defs

/-!
# Shapes with the same heights

The honest trace's shape has the execution's row counts, the deployment's the reference ones, with the same heights
and logarithms. Everything the verifier's pure relations read of a shape is a function of those (`SameKey`): the heap's
layout, the constraint variables and count, `constraintRelationE`, `mainRelsE`, `heapRelationsE`, the digits of `t`.
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-- Two shapes with the same heights and logarithms. -/
structure SameKey (s s' : Shape) : Prop where
  heights : s.heights = s'.heights
  logMemory : s.logMemory = s'.logMemory
  logBytecode : s.logBytecode = s'.logBytecode

variable {s s' : Shape}

theorem SameKey.heap (h : SameKey s s') : s.heap = s'.heap := by
  unfold Shape.heap; rw [h.heights, h.logMemory, h.logBytecode]

theorem SameKey.constraintVars (h : SameKey s s') : s.constraintVars = s'.constraintVars := by
  unfold Shape.constraintVars; rw [h.heights, h.logMemory]

theorem SameKey.constraintCount (h : SameKey s s') : Spec.Pi1.constraintCount s = Spec.Pi1.constraintCount s' := by
  unfold Spec.Pi1.constraintCount; rw [h.heights, h.logMemory]

theorem SameKey.constraintTableStepE (h : SameKey s s') :
    Pi1.Sound.Code.constraintTableStepE s = Pi1.Sound.Code.constraintTableStepE s' := by
  funext gamma t w acc tp
  unfold Pi1.Sound.Code.constraintTableStepE
  simp only [h.heights, h.constraintVars]

theorem SameKey.constraintRelationE (h : SameKey s s') :
    Pi1.Sound.Code.constraintRelationE s = Pi1.Sound.Code.constraintRelationE s' := by
  funext parts pw gamma t w cv
  unfold Pi1.Sound.Code.constraintRelationE
  simp only [h.constraintTableStepE, h.logMemory, h.constraintVars]

theorem SameKey.mainRelsE (h : SameKey s s') : Pi1.Sound.Code.mainRelsE s = Pi1.Sound.Code.mainRelsE s' := by
  funext pw alphas weights beta gamma t w vals
  unfold Pi1.Sound.Code.mainRelsE
  simp only [h.heights, h.logMemory, h.logBytecode, h.constraintRelationE]

theorem SameKey.heapRelationsE (h : SameKey s s') :
    Pi1.Sound.Code.heapRelationsE s = Pi1.Sound.Code.heapRelationsE s' := by
  funext active weights beta w m relations
  unfold Pi1.Sound.Code.heapRelationsE
  simp only [h.heap, h.logBytecode, h.constraintCount]

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.SameKey.heapRelationsE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.SameKey.heapRelationsE
