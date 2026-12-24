-- New here: the honest run's stages exist for every choice in scope off the degenerate challenges.
module

public import Pi1.Complete.Glue.Main
public import Pi1.Complete.Shapes
public import Pi1.Complete.Residual

/-!
# The honest run's stages exist

At a deployment in scope and a choice in scope, the honest run at `g` reaches the bus's draw (`stagesA_of`: the trace,
`C1`'s and the setup's commitments at `g`, whose shapes are valid at the reference shapes), and off a degenerate bus
draw it reaches the late draw (`stages_of`: Flock's prover, `C2`'s data and commitment, the point draw, the values at
`t`, the late draw), given the pieces.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## The shapes -/

theorem c1Shape_valid (hD : deployment.shape ∈ shapes) : (c1Shape deployment.shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [c1Shape_reference]; exact valid_27
  · rw [c1Shape_bench8]; exact valid_23

theorem setupShape_valid (hD : deployment.shape ∈ shapes) : (setupShape deployment.shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [setupShape_reference]; exact valid_23
  · rw [setupShape_bench8]; exact valid_23

theorem c2Vars_valid (hD : deployment.shape ∈ shapes) :
    (⟨c2Vars deployment.shape, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [Pi1.Sound.Link.c2Vars_reference]; decide
  · rw [Pi1.Sound.Link.c2Vars_bench8]; exact valid_23

/-- The shape's validity, at the reference shapes. -/
theorem validate_of (hD : deployment.shape ∈ shapes) : deployment.shape.validate = true := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h] <;> decide +kernel

/-- **`C2`'s layout is the verifier's**, at the deployment's shape. -/
theorem c2_layout_vars (P : CorePieces) {trace : Trace} {program : Spec.KeccakVm.Program} {z : Array K}
    {alphas : List E} {beta gamma : E} {c2 : C2Data} (hc2 : c2Of trace program z alphas beta gamma = some c2)
    (hlm : trace.shape.logMemory = deployment.shape.logMemory) (hlb : trace.shape.logBytecode = deployment.shape.logBytecode)
    (hh : trace.shape.heights = deployment.shape.heights) :
    (c2Shape deployment.shape c2) = ⟨c2Vars deployment.shape, Spec.Frame.logInvRate⟩ := by
  obtain ⟨h1, h2⟩ := P.c2Layout trace program z alphas beta gamma c2 hc2
  have hheap : trace.shape.heap = deployment.shape.heap := by
    unfold Shape.heap; rw [hlm, hlb, hh]
  have hcv : constraintCount trace.shape = constraintCount deployment.shape := by
    unfold constraintCount; rw [hh, hlm]
  have hlc : Pi1.Ids.leafChunksOf trace.shape = Pi1.Sound.Code.leafChunksOf deployment.shape := by
    rw [Pi1.Ids.leafChunksOf_code]
    unfold Pi1.Sound.Code.leafChunksOf
    rw [hheap]
  unfold c2Shape C2Data.layout c2Vars c2ColumnsOf
  rw [h1, h2, hcv, hlc]

/-! ## The stages -/

/-- **The honest run reaches the bus's draw.** -/
theorem stagesA_of (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment) :
    Nonempty (StagesA g deployment choice) := by
  obtain ⟨hkv, hfit⟩ := hV
  obtain ⟨_, -, htr0, -, -⟩ := Pi1.Complete.Core.Trace.traceOf_some hkv hfit
  obtain ⟨trace, htr⟩ : ∃ trace, traceOf deployment.shape deployment.program choice.publicInput choice.witness =
    some trace := ⟨_, htr0⟩
  have hvalid : (c1Shape trace.shape).Valid := by
    rw [c1Shape_traceOf htr]; exact c1Shape_valid hD
  obtain ⟨c1, hc1⟩ := commit_some_id hvalid g (c1Words trace (qflockOf trace))
  obtain ⟨f, hf⟩ := commit_some_id (setupShape_valid hD) g (setupWords deployment.program deployment.shape)
  exact ⟨⟨trace, htr, c1, hc1, f, hf, _, rfl, _, _, rfl⟩⟩

end Pi1.Complete.Glue

end
